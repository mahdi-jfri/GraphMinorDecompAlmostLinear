module

public import MinorDecomp.Nest.TrimAlgo
public import MinorDecomp.Drivers.AlmostLinear
public import MinorDecomp.Drivers.Contracts
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM programs for `par:crooked-fixed-banks`, `par:surface-crop`, and Lemma 10.4

This file formalizes the deterministic word-RAM programs of Section 10.3 and Section 11 of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026):

1. **`pathsOnAllowedPairs` (`par:crooked-fixed-banks`, Section 11):**
   Given a graph `G`, a nodup society vertex list `X` of length `a`, and an encoded list `matchings`
   of partial matchings on `0, …, a - 1` (all read at run time), encodes them as detail-0 edgeless
   `ConcreteRow`s (`encodeMatchingRows`), queries `RootedMinor` at `d = 0` (`queryEntry`), and on a
   hit trims the returned branch-tree witness into pairwise vertex-disjoint simple paths in `G`
   realizing one of the allowed matchings (`trimWitnessToPaths`).
2. **`cropTest` (`par:surface-crop`, Section 10):**
   Given `(G, eMask, rayEdges, delV)`, named society vertices `X`, and encoded `matchings` (all read
   at run time), builds the restricted graph `J = cropGraph G eMask rayEdges delV` and its edge
   back-map `origE` (`buildCropGraph`), runs `pathsOnAllowedPairs` on `(J, X, matchings)`, and on a
   hit remaps edge identifiers back to `G` via `origE` (`remapTxEdges`).
3. **`genCrookedMatchings` (runtime crooked boundary matching generator):**
   Given `r ≥ 4` at run time (not built into the program), enumerates all `r!` permutations of
   `0, …, r - 1` by Fisher–Yates unranking (`unrankOnePerm`), filters crooked permutations
   (`π[0] ≠ r - 1 ∧ π[r - 1] ≠ 0`), and writes `encodeMatchings (crookedBankMatchings r)`
   (`emitCrookedPerm`) in `O(r · r! + 1)` time.
4. **`lemma104Main` and `lemma104_contract` (`lem:root-crooked`, Section 10):**
   Combines `genCrookedMatchings` and `cropTest` with `RootedMinorContract` into **one
   deterministic `Module String`** serving all `r ≥ 4` with direct `2 ^ w` preconditions, a
   computable `AlmostLinear` time/space bound `O_r((s + 2)^{1 + o(1)})`, and full hit/miss
   correctness via `lemma_10_4_crop_hit` and `lemma_10_4_crop_miss`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

/-! ## 1. `AlmostLinear` monotone envelope and `Primrec Nat.factorial` -/

/-- Monotone envelope of a two-parameter cost function `T (a, d) N`: maximum of `T (a, d) k` over
all `0 ≤ k ≤ N`. Used so a subproblem of size `J.size ≤ G.size` always fits inside the budget for
`G.size` without assuming `T` is monotone. -/
def maxBudget (T : ℕ × ℕ → ℕ → ℕ) (p : ℕ × ℕ) (N : ℕ) : ℕ :=
  ((List.range (N + 1)).map (T p)).foldr max 0

theorem le_maxBudget {T : ℕ × ℕ → ℕ → ℕ} {p : ℕ × ℕ} {k N : ℕ} (hk : k ≤ N) :
    T p k ≤ maxBudget T p N := by
  have haux : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.foldr max 0 := by
    intro l x hx
    induction l with
    | nil => simp at hx
    | cons a tl ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_max_left _ _
      · exact le_trans (ih hx') (le_max_right _ _)
  apply haux
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by wr_omega), rfl⟩

theorem maxBudget_mono {T : ℕ × ℕ → ℕ → ℕ} {p : ℕ × ℕ} {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    maxBudget T p N₁ ≤ maxBudget T p N₂ := by
  have haux : ∀ (l : List ℕ) (B : ℕ), (∀ x ∈ l, x ≤ B) → l.foldr max 0 ≤ B := by
    intro l B hB
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.foldr_cons]
      exact max_le (hB a (List.mem_cons_self ..)) (ih fun x hx => hB x (List.mem_cons_of_mem _ hx))
  apply haux
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
  exact le_maxBudget (by have := List.mem_range.mp hk; wr_omega)

theorem almostLinear_maxBudget {T : ℕ × ℕ → ℕ → ℕ} (hT : AlmostLinear T) :
    AlmostLinear (maxBudget T) := by
  obtain ⟨C, hC, hbound⟩ := hT
  refine ⟨C, hC, fun p N j => ?_⟩
  have haux : ∀ (l : List ℕ) (B : ℝ), 0 ≤ B → (∀ x ∈ l, (x : ℝ) ≤ B) →
      ((l.foldr max 0 : ℕ) : ℝ) ≤ B := by
    intro l B hB0 hB
    induction l with
    | nil => simpa using hB0
    | cons a tl ih =>
      simp only [List.foldr_cons, Nat.cast_max]
      exact max_le (hB a (List.mem_cons_self ..)) (ih fun x hx => hB x (List.mem_cons_of_mem _ hx))
  apply haux
  · positivity
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    have hkN : k ≤ N := by have := List.mem_range.mp hk; wr_omega
    have h1 := hbound p k j
    have hexp : (0 : ℝ) ≤ 1 + 1 / ((j : ℝ) + 1) := by positivity
    have hbase : ((k : ℝ) + 2) ≤ ((N : ℝ) + 2) := by
      have : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hkN; wr_linarith
    calc (T p k : ℝ)
        ≤ (C p j : ℝ) * ((k : ℝ) + 2) ^ (1 + 1 / ((j : ℝ) + 1)) := h1
      _ ≤ (C p j : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((j : ℝ) + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          exact Real.rpow_le_rpow (by positivity) hbase hexp

/-- `Nat.factorial` is primitive recursive, hence computable. -/
theorem primrec_factorial : Primrec Nat.factorial := by
  have heq : Nat.factorial = Nat.rec (motive := fun _ => ℕ) 1 (fun k acc => (k + 1) * acc) := by
    funext n
    induction n with
    | zero => rfl
    | succ k ih => simp [Nat.factorial_succ, ih]
  rw [heq]
  exact Primrec.nat_rec₁ 1
    ((Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂)

theorem computable_factorial : Computable Nat.factorial := primrec_factorial.to_comp

/-! ## 2. Free-region and encoding length helpers -/

private theorem free_split (h a b : ℕ) :
    Assn.free h (a + b) = Assn.free h a * Assn.free (h + a) b := by
  rw [Assn.free, Assn.free, Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private theorem free_eq_tank_debt (h n : ℕ) :
    Assn.free h n = Assn.tank h n * $ (-(n : ℤ)) := by
  rw [Assn.tank, mul_assoc, Assn.credits_mul_credits_neg, mul_one]

private theorem getD_set_eq {l : List ℕ} {i v : ℕ} (hi : i < l.length) :
    (l.set i v).getD i 0 = v := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_set_self]

private theorem tank_le_free_gc (h n : ℕ) :
    Assn.tank h n ≤ Assn.free h n * Assn.gc := by
  unfold Assn.tank
  exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (Nat.cast_nonneg n))

private theorem block_merge2 {a n₁ a₂ n₂ : ℕ} (h : a₂ = a + n₁) :
    Assn.block a n₁ * Assn.block a₂ n₂ = Assn.block a (n₁ + n₂) := by
  subst h; exact (Assn.block_add a n₁ n₂).symm

private theorem encodeMatchingRow_length_le {a : ℕ} {pairs : List (ℕ × ℕ)}
    (hm : IsPartialMatching a pairs) :
    (matchingConcreteRow a pairs).encode.length ≤ 2 * a + 3 := by
  have hu := matchingUnused_length hm
  have h1 : ∀ l : List (ℕ × ℕ), ((l.map fun p => [p.1, p.2]).flatMap encList).length = 3 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons p tl ih =>
      simp only [List.map_cons, List.flatMap_cons, List.length_append, encList,
        List.length_cons, List.length_nil] at ih ⊢
      wr_omega
  have h2 : ∀ l : List ℕ, ((l.map fun x => [x]).flatMap encList).length = 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons x tl ih =>
      simp only [List.map_cons, List.flatMap_cons, List.length_append, encList,
        List.length_cons, List.length_nil] at ih ⊢
      wr_omega
  simp only [matchingConcreteRow, ConcreteRow.encode, Graph.encode, encPairs, encLists,
    List.flatMap_nil, List.length_append, List.length_cons, List.length_nil,
    List.flatMap_append, h1, h2]
  wr_omega

theorem encodeConcreteRows_matching_length_le {a : ℕ} {matchings : List (List (ℕ × ℕ))}
    (hms : ∀ m ∈ matchings, IsPartialMatching a m) :
    (encodeConcreteRows (matchings.map (matchingConcreteRow a))).length ≤
      1 + matchings.length * (2 * a + 3) := by
  unfold encodeConcreteRows
  simp only [List.length_cons, List.length_map]
  induction matchings with
  | nil => simp
  | cons m tl ih =>
    simp only [List.map_cons, List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := encodeMatchingRow_length_le (hms m (List.mem_cons_self ..))
    have h2 := ih (fun x hx => hms x (List.mem_cons_of_mem _ hx))
    rw [Nat.succ_mul]; wr_omega

/-! ## 3. Paths on allowed pairs (`par:crooked-fixed-banks`, Section 11) -/

/-- Logical result of `pathsOnAllowedPairs` (`par:crooked-fixed-banks`):
* `some tx` (hit): `tx.paths` realizes some allowed partial matching `pairs ∈ matchings` on `X` in `G`.
* `none` (miss): no matching in `matchings` can be realized by disjoint simple paths in `G` on `X`. -/
def AllowedPairsResult (G : Graph) (X : List ℕ) (matchings : List (List (ℕ × ℕ))) :
    Option Transaction → Prop
  | some tx => ∃ pairs ∈ matchings, RealizesMatching G X pairs tx.paths
  | none => ∀ pairs ∈ matchings, ¬ ∃ Ps : List Path, RealizesMatching G X pairs Ps

/-- Encoded words of an `AllowedPairsResult`: `tx.encode` on a hit (length `≥ 1`), `[]` on a miss. -/
def allowedPairsWords : Option Transaction → List ℕ
  | some tx => tx.encode
  | none => []

theorem allowedPairsWords_length_eq_zero_iff (res : Option Transaction) :
    (allowedPairsWords res).length = 0 ↔ res = none := by
  cases res with
  | none => simp [allowedPairsWords]
  | some tx => simp [allowedPairsWords, Transaction.encode]

/-- Word-RAM procedure for `par:crooked-fixed-banks` (Section 11):
encodes `matchings` as detail-0 edgeless concrete rows (`encP`), queries `RootedMinor` at `d = 0`
(`queryP`), and on a hit trims the returned branch-tree witness to disjoint simple paths (`trimP`).
Writes `(outPtr, outLen)` at `(hp, hp + 1)` and returns the new heap top `v`. -/
wram_def pathsOnAllowedPairs (encP queryP trimP : ℕ) (gPtr, xPtr, a, msPtr, hp) {
  n := mem[gPtr]
  m := mem[gPtr + 1]
  alPtr := hp + 2 + a
  qHp := encP(a, msPtr, hp + 2)
  qEnd := queryP(0, gPtr, xPtr, a, alPtr, qHp)
  resPtr := mem[qHp]
  resLen := mem[qHp + 1]
  if resLen == 0 {
    mem[hp] := hp + 2
    mem[hp + 1] := 0
    return qEnd
  } else {
    outPtr := qEnd + a * (6 * (n + m) + 3)
    outEnd := trimP(gPtr, xPtr, resPtr, qEnd, outPtr)
    mem[hp] := outPtr
    mem[hp + 1] := outEnd - outPtr
    return outEnd
  }
}

/-- Time and space budget of `pathsOnAllowedPairs` as a function of `T_RM`, arity `a`, matching
count `K`, encoded row-table length `rowsLen`, and graph size `N = G.size`. -/
def pairsBudget (T_RM : ℕ × ℕ → ℕ → ℕ) (a K rowsLen N : ℕ) : ℕ :=
  2 + (a + rowsLen) + encodeMatchingRowsCost a K +
  T_RM (a, 0) (N + rowsLen) +
  trimWorkSpace a N N + trimOutSpace a N + trimWitnessToPathsCost a N N + 160

/-- Word-RAM specification of `pathsOnAllowedPairs` (`par:crooked-fixed-banks`), using direct
`2 ^ w` preconditions and the standard bump-allocator calling convention. -/
def pathsOnAllowedPairsSpec (w : ℕ) (T_RM : ℕ × ℕ → ℕ → ℕ) :
    Spec (Graph × List ℕ × List (List (ℕ × ℕ)) × ℕ) where
  pre := fun (G, X, matchings, r) args =>
    ⨆ (gPtr : ℕ) (xPtr : ℕ) (msPtr : ℕ) (hp : ℕ),
      let rows := matchings.map (matchingConcreteRow X.length)
      let bud := pairsBudget T_RM X.length matchings.length (encodeConcreteRows rows).length G.size
      ⌜args = [gPtr, xPtr, X.length, msPtr, hp] ∧
        G.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
        (∀ m ∈ matchings, IsPartialMatching X.length m) ∧
        6 * (G.n + G.m) + 3 < 2 ^ w ∧
        gPtr + G.encode.length < 2 ^ w ∧
        xPtr + X.length < 2 ^ w ∧
        msPtr + (encodeMatchings matchings).length < 2 ^ w ∧
        hp + bud + r < 2 ^ w⌝ *
      Assn.list gPtr G.encode * Assn.list xPtr X *
      Assn.list msPtr (encodeMatchings matchings) *
      Assn.free hp (bud + r) * $ (bud : ℤ)
  post := fun (G, X, matchings, r) args v =>
    ⨆ (gPtr : ℕ) (xPtr : ℕ) (msPtr : ℕ) (hp : ℕ) (outPtr : ℕ) (res : Option Transaction),
      let rows := matchings.map (matchingConcreteRow X.length)
      let bud := pairsBudget T_RM X.length matchings.length (encodeConcreteRows rows).length G.size
      ⌜args = [gPtr, xPtr, X.length, msPtr, hp] ∧
        hp + 2 ≤ outPtr ∧ outPtr + (allowedPairsWords res).length ≤ v ∧
        v ≤ hp + bud ∧
        AllowedPairsResult G X matchings res⌝ *
      Assn.list gPtr G.encode * Assn.list xPtr X *
      Assn.list msPtr (encodeMatchings matchings) *
      (hp ↦ outPtr) * (hp + 1 ↦ (allowedPairsWords res).length) *
      Assn.block (hp + 2) (outPtr - (hp + 2)) *
      Assn.list outPtr (allowedPairsWords res) *
      Assn.block (outPtr + (allowedPairsWords res).length)
        (v - (outPtr + (allowedPairsWords res).length)) *
      Assn.free v r

private theorem trimWorkSpace_mono {a n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) :
    trimWorkSpace a n₁ m₁ ≤ trimWorkSpace a n₂ m₂ := by
  unfold trimWorkSpace
  exact Nat.mul_le_mul_left a (by wr_omega)

private theorem trimOutSpace_mono {a n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    trimOutSpace a n₁ ≤ trimOutSpace a n₂ := by
  unfold trimOutSpace
  have := Nat.mul_le_mul_left a (show 2 * n₁ + 3 ≤ 2 * n₂ + 3 by wr_omega)
  wr_omega

private theorem trimWitnessToPathsCost_mono {a n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) :
    trimWitnessToPathsCost a n₁ m₁ ≤ trimWitnessToPathsCost a n₂ m₂ := by
  unfold trimWitnessToPathsCost
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_left a (show 210 * n₁ + 400 * m₁ + 700 ≤ 210 * n₂ + 400 * m₂ + 700 by wr_omega)) _

private theorem pathsOnAllowedPairs_miss_merge
    {hp a rLen qHp0 outPtr qEnd : ℕ} {rowsEnc : List ℕ}
    (hrLen : rowsEnc.length = rLen) (hqHp0 : qHp0 = hp + 2 + a + rLen)
    (hge : qHp0 + 2 ≤ outPtr) (hle : outPtr ≤ qEnd) :
    Assn.block (hp + 2) a * Assn.list (hp + 2 + a) rowsEnc *
      (qHp0 ↦ outPtr) * (qHp0 + 1 ↦ 0) *
      Assn.block (qHp0 + 2) (outPtr - (qHp0 + 2)) *
      Assn.block (outPtr + 0) (qEnd - (outPtr + 0)) ≤
    Assn.block (hp + 2) (qEnd - (hp + 2)) := by
  have h1 : Assn.list (hp + 2 + a) rowsEnc ≤ Assn.block (hp + 2 + a) rLen := Assn.list_le_block hrLen
  have h2 : (qHp0 ↦ outPtr) ≤ Assn.block qHp0 1 := by
    have := Assn.list_le_block (a := qHp0) (l := [outPtr]) (n := 1) rfl
    simpa [Assn.list_cons, Assn.list_nil] using this
  have h3 : (qHp0 + 1 ↦ 0) ≤ Assn.block (qHp0 + 1) 1 := by
    have := Assn.list_le_block (a := qHp0 + 1) (l := [0]) (n := 1) rfl
    simpa [Assn.list_cons, Assn.list_nil] using this
  have hle' : Assn.block (hp + 2) a * Assn.list (hp + 2 + a) rowsEnc *
        (qHp0 ↦ outPtr) * (qHp0 + 1 ↦ 0) *
        Assn.block (qHp0 + 2) (outPtr - (qHp0 + 2)) *
        Assn.block (outPtr + 0) (qEnd - (outPtr + 0)) ≤
      Assn.block (hp + 2) a * Assn.block (hp + 2 + a) rLen *
        Assn.block qHp0 1 * Assn.block (qHp0 + 1) 1 *
        Assn.block (qHp0 + 2) (outPtr - (qHp0 + 2)) *
        Assn.block (outPtr + 0) (qEnd - (outPtr + 0)) :=
    Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl h1) h2) h3) le_rfl) le_rfl
  refine le_trans hle' (le_of_eq ?_)
  rw [block_merge2 rfl, block_merge2 (by wr_omega), block_merge2 (by wr_omega),
    block_merge2 (by wr_omega), block_merge2 (by wr_omega)]
  congr 1; wr_omega

private theorem pathsOnAllowedPairs_hit_merge
    {hp a rLen qHp0 outPtr rwLen qEnd tw : ℕ} {rowsEnc rwWords : List ℕ}
    (hrLen : rowsEnc.length = rLen) (hrwLen : rwWords.length = rwLen)
    (hqHp0 : qHp0 = hp + 2 + a + rLen) (hge : qHp0 + 2 ≤ outPtr) (hle : outPtr + rwLen ≤ qEnd) :
    Assn.block (hp + 2) a * Assn.list (hp + 2 + a) rowsEnc *
      (qHp0 ↦ outPtr) * (qHp0 + 1 ↦ rwLen) *
      Assn.block (qHp0 + 2) (outPtr - (qHp0 + 2)) *
      Assn.list outPtr rwWords *
      Assn.block (outPtr + rwLen) (qEnd - (outPtr + rwLen)) *
      Assn.block qEnd tw ≤
    Assn.block (hp + 2) (qEnd + tw - (hp + 2)) := by
  have h1 : Assn.list (hp + 2 + a) rowsEnc ≤ Assn.block (hp + 2 + a) rLen := Assn.list_le_block hrLen
  have h2 : (qHp0 ↦ outPtr) ≤ Assn.block qHp0 1 := by
    have := Assn.list_le_block (a := qHp0) (l := [outPtr]) (n := 1) rfl
    simpa [Assn.list_cons, Assn.list_nil] using this
  have h3 : (qHp0 + 1 ↦ rwLen) ≤ Assn.block (qHp0 + 1) 1 := by
    have := Assn.list_le_block (a := qHp0 + 1) (l := [rwLen]) (n := 1) rfl
    simpa [Assn.list_cons, Assn.list_nil] using this
  have h4 : Assn.list outPtr rwWords ≤ Assn.block outPtr rwLen := Assn.list_le_block hrwLen
  have hle' : Assn.block (hp + 2) a * Assn.list (hp + 2 + a) rowsEnc *
        (qHp0 ↦ outPtr) * (qHp0 + 1 ↦ rwLen) *
        Assn.block (qHp0 + 2) (outPtr - (qHp0 + 2)) *
        Assn.list outPtr rwWords *
        Assn.block (outPtr + rwLen) (qEnd - (outPtr + rwLen)) *
        Assn.block qEnd tw ≤
      Assn.block (hp + 2) a * Assn.block (hp + 2 + a) rLen *
        Assn.block qHp0 1 * Assn.block (qHp0 + 1) 1 *
        Assn.block (qHp0 + 2) (outPtr - (qHp0 + 2)) *
        Assn.block outPtr rwLen *
        Assn.block (outPtr + rwLen) (qEnd - (outPtr + rwLen)) *
        Assn.block qEnd tw :=
    Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le le_rfl h1) h2) h3) le_rfl) h4) le_rfl) le_rfl
  refine le_trans hle' (le_of_eq ?_)
  rw [block_merge2 rfl, block_merge2 (by wr_omega), block_merge2 (by wr_omega),
    block_merge2 (by wr_omega), block_merge2 (by wr_omega), block_merge2 (by wr_omega),
    block_merge2 (by wr_omega)]
  congr 1; wr_omega

/-- `pathsOnAllowedPairs` meets `pathsOnAllowedPairsSpec` with deterministic time/space budget
`pairsBudget T_RM`. -/
theorem pathsOnAllowedPairs_meets {w : ℕ} {p : Program} {f encP queryP trimP : ℕ}
    {T_RM : ℕ × ℕ → ℕ → ℕ}
    (hproc : p.procs[f]? = some (pathsOnAllowedPairs encP queryP trimP))
    (henc : Meets w p encP ((encodeMatchingRowsSpec w).withCost fun x _ =>
      encodeMatchingRowsCost x.1 x.2.1.length))
    (hquery : Meets w p queryP (rootedQuerySpec w T_RM))
    (htrim : Meets w p trimP ((trimWitnessToPathsSpec w).withCost fun x _ =>
      trimWitnessToPathsCost x.2.1.length x.1.n x.1.m)) :
    Meets w p f (pathsOnAllowedPairsSpec w T_RM) := by
  sep_enter ⟨G, X, matchings, r⟩ with
    hG hXnd hXlt hms hstepfit hgfit hxfit hmsfit hhpfit
  wr_set rows := matchings.map (matchingConcreteRow X.length)
  wr_set rLen := (encodeConcreteRows rows).length
  wr_set qBud := T_RM (X.length, 0) (G.size + rLen)
  wr_set bud := pairsBudget T_RM X.length matchings.length rLen G.size
  have hn_le : G.n ≤ G.size := by simp [Graph.size]
  have hm_le : G.m ≤ G.size := by simp [Graph.size]
  have htw_le : trimWorkSpace X.length G.n G.m ≤ trimWorkSpace X.length G.size G.size :=
    trimWorkSpace_mono hn_le hm_le
  have hto_le : trimOutSpace X.length G.n ≤ trimOutSpace X.length G.size :=
    trimOutSpace_mono hn_le
  have htc_le : trimWitnessToPathsCost X.length G.n G.m ≤ trimWitnessToPathsCost X.length G.size G.size :=
    trimWitnessToPathsCost_mono hn_le hm_le
  have hbud_eq : bud = 2 + (X.length + rLen) + encodeMatchingRowsCost X.length matchings.length +
      qBud + trimWorkSpace X.length G.size G.size + trimOutSpace X.length G.size +
      trimWitnessToPathsCost X.length G.size G.size + 160 := rfl
  have hrows_valid : ∀ R ∈ rows, R.IsValid X.length ∧ R.detail ≤ 0 := by
    intro R hR
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hR
    have hpm := hms m hm
    exact ⟨matchingConcreteRow_isValid hpm, by rw [matchingConcreteRow_detail X.length m]⟩
  -- Split `Assn.free hp (bud + r)` into header (2) + encode region (`X.length + rLen`) + rest.
  wr_set remAfterEnc := bud - 2 - (X.length + rLen)
  have hbud_split1 : bud + r = 2 + ((X.length + rLen) + (remAfterEnc + r)) := by
    dsimp only [remAfterEnc]; wr_omega
  sep_apply (congrArg (Assn.free hp) hbud_split1)
  sep_apply free_split hp 2 ((X.length + rLen) + (remAfterEnc + r))
  sep_apply free_split (hp + 2) (X.length + rLen) (remAfterEnc + r)
  have hhdr : Assn.free hp 2 = (hp ↦ 0) * (hp + 1 ↦ 0) := by
    simp [Assn.free, Assn.list_cons, Assn.list_nil]
  sep_apply hhdr
  -- Read `n, m` from `gPtr`.
  sep_apply list_encode_eq gPtr G
  sep_step -- n := mem[gPtr]
  sep_step -- m := mem[gPtr + 1]
  sep_apply (list_encode_eq gPtr G).symm
  sep_step -- alPtr := hp + 2 + a
  -- Convert `Assn.free (hp + 2) (X.length + rLen)` into `Assn.tank (hp + 2) (X.length + rLen + 0)`.
  have hfree_eq_tank : Assn.free (hp + 2) (X.length + rLen) =
      Assn.tank (hp + 2) (X.length + rLen + 0) * $ (-((X.length + rLen : ℕ) : ℤ)) := by
    rw [Nat.add_zero]; exact free_eq_tank_debt (hp + 2) (X.length + rLen)
  sep_apply hfree_eq_tank
  -- Call `qHp := encP(a, msPtr, hp + 2)` with remainder `0`.
  have hqHp_fit : hp + 2 + X.length + rLen + 0 < 2 ^ w := by wr_omega
  sep_step from (X.length, matchings, 0) -- qHp := encP(a, msPtr, hp + 2)
  subst hqHp
  -- Split `Assn.free (hp + 2 + (X.length + rLen)) (remAfterEnc + r)` for `queryP`.
  wr_set qHp0 := hp + 2 + X.length + rLen
  wr_set remAfterQ := remAfterEnc - qBud
  have hrem1_eq : remAfterEnc + r = qBud + (remAfterQ + r) := by
    dsimp only [remAfterEnc, remAfterQ]; wr_omega
  have hfree_q : Assn.free (hp + 2 + (X.length + rLen)) (remAfterEnc + r) =
      Assn.free qHp0 (qBud + (remAfterQ + r)) := by
    rw [hrem1_eq]; congr 1; dsimp only [qHp0]; wr_omega
  sep_apply hfree_q
  have hal_fit : hp + 2 + X.length + rLen < 2 ^ w := by wr_omega
  have hq_fit : qHp0 + qBud + (remAfterQ + r) < 2 ^ w := by
    dsimp only [qHp0, remAfterQ, remAfterEnc]; wr_omega
  -- Call `qEnd := queryP(0, gPtr, xPtr, a, alPtr, qHp)`.
  sep_step from (0, G, X, rows, remAfterQ + r) -- qEnd := queryP(...)
  -- `queryP` returned `qEnd` and existentials `outPtr, res` with `RootedQueryResult G X hnd rows res`.
  have hqEnd_le : qEnd ≤ qHp0 + qBud := by assumption
  have hqOut_ge : qHp0 + 2 ≤ outPtr := by assumption
  have hqOut_le : outPtr + (rootedQueryWords res).length ≤ qEnd := by assumption
  have hqRes : ∃ hnd : X.Nodup, RootedQueryResult G X hnd rows res := by assumption
  sep_step -- resPtr := mem[qHp]
  sep_step -- resLen := mem[qHp + 1]
  subst hresLen
  sep_step -- if resLen == 0
  · -- Miss branch: `(rootedQueryWords res).length = 0`, so `res = none`.
    have hres_none : res = none := (rootedQueryWords_length_eq_zero_iff res).mp hcond
    subst hres_none
    have hmiss_res : AllowedPairsResult G X matchings none := by
      obtain ⟨hnd, hnone⟩ := hqRes
      intro pairs hpairs ⟨Ps, hReal⟩
      have hRmem : matchingConcreteRow X.length pairs ∈ rows :=
        List.mem_map.mpr ⟨pairs, hpairs, rfl⟩
      have hpm := hms pairs hpairs
      have hRval : (matchingConcreteRow X.length pairs).IsValid X.length :=
        matchingConcreteRow_isValid hpm
      have hmod := realizesMatching_to_rowModel hnd hXlt hpm hReal
      exact hnone (matchingConcreteRow X.length pairs) hRmem hRval hmod
    -- Merge all blocks inside `[hp + 2, qEnd)` into `Assn.block (hp + 2) (qEnd - (hp + 2))`.
    sep_apply (show Assn.block (outPtr + (rootedQueryWords none).length)
        (qEnd - (outPtr + (rootedQueryWords none).length)) =
        Assn.block (outPtr + 0) (qEnd - (outPtr + 0)) from rfl)
    sep_apply pathsOnAllowedPairs_miss_merge (rLen := rLen) (qEnd := qEnd) rfl rfl hqOut_ge
      (by simpa [rootedQueryWords] using hqOut_le)
    -- Split `Assn.free qEnd (remAfterQ + r)` into `Assn.free qEnd r` and excess free cells.
    have hfree_miss : Assn.free qEnd (remAfterQ + r) =
        Assn.free qEnd r * Assn.free (qEnd + r) remAfterQ := by
      rw [Nat.add_comm remAfterQ r, free_split]
    sep_apply hfree_miss
    sep_step -- mem[hp] := hp + 2
    sep_step -- mem[hp + 1] := 0
    sep_step -- return qEnd
    refine le_trans ?_ (Assn.mul_le_mul_of_le
      (le_iSup_of_le gPtr (le_iSup_of_le xPtr (le_iSup_of_le msPtr (le_iSup_of_le hp
        (le_iSup_of_le (hp + 2) (le_iSup_of_le (none : Option Transaction) le_rfl)))))) le_rfl)
    simp only [allowedPairsWords, List.length_nil, Nat.add_zero, Nat.sub_self, Assn.block_zero,
      Assn.list_nil, mul_one]
    sep_entail
    · have hcred_nat : (X.length + rLen) + encodeMatchingRowsCost X.length matchings.length + qBud + 100 ≤ bud := by
        dsimp only [bud, pairsBudget]; wr_omega
      have hcast : ((X.length + rLen : ℕ) : ℤ) + (encodeMatchingRowsCost X.length matchings.length : ℤ) +
          (qBud : ℤ) + 100 ≤ (bud : ℤ) := by exact_mod_cast hcred_nat
      dsimp only [qBud, rLen, rows] at hcast ⊢
      wr_linarith
    · dsimp only [qHp0, bud, pairsBudget, qBud, rLen, rows] at hqEnd_le ⊢; wr_omega
  · -- Hit branch: `(rootedQueryWords res).length ≠ 0`, so `res = some (R, W)`.
    cases res with
    | none => simp [rootedQueryWords] at hcond
    | some rwPair =>
      rcases rwPair with ⟨R, W⟩
      obtain ⟨_, hRmem, hWval⟩ := hqRes
      obtain ⟨pairs, hpairs, hReq⟩ := List.mem_map.mp hRmem
      subst hReq
      have hpm := hms pairs hpairs
      wr_set tw := trimWorkSpace X.length G.n G.m
      wr_set to_ := trimOutSpace X.length G.n
      have hremQ_ge : tw + to_ ≤ remAfterQ := by
        dsimp only [remAfterQ, remAfterEnc, bud, pairsBudget, tw, to_]; wr_omega
      -- Split `Assn.free qEnd (remAfterQ + r)` into `tw` + `to_` + `(remAfterQ - tw - to_ + r)`.
      have hfree_hit : Assn.free qEnd (remAfterQ + r) =
          Assn.free qEnd tw * Assn.free (qEnd + tw) to_ *
          Assn.free (qEnd + tw + to_) (remAfterQ - tw - to_ + r) := by
        rw [show remAfterQ + r = tw + (to_ + (remAfterQ - tw - to_ + r)) by wr_omega,
          free_split, free_split, Nat.add_assoc, mul_assoc]
      sep_apply hfree_hit
      have hqEnd_tw_fit : qEnd + tw < 2 ^ w := by
        dsimp only [qHp0, remAfterQ, remAfterEnc] at hqEnd_le hq_fit ⊢; wr_omega
      -- unfold local space definition for the pointer addition
      have hqEnd_tw_fit' : qEnd + X.length * (6 * (G.n + G.m) + 3) < 2 ^ w := hqEnd_tw_fit
      have htw_fit : X.length * (6 * (G.n + G.m) + 3) < 2 ^ w := by
        dsimp only [tw, trimWorkSpace] at hqEnd_tw_fit; wr_omega
      sep_step -- outPtr := qEnd + a * (6 * (n + m) + 3)
      subst houtPtr_1
      have htrim_w_fit : qEnd + tw + 0 < 2 ^ w := by wr_omega
      have htrim_o_fit : qEnd + tw + to_ + 0 < 2 ^ w := by
        dsimp only [qHp0, remAfterQ, remAfterEnc] at hqEnd_le hq_fit ⊢; wr_omega
      -- unfold local space definitions for the call precondition
      have htrim_o_fit' : qEnd + X.length * (6 * (G.n + G.m) + 3) + trimOutSpace X.length G.n + 0 < 2 ^ w :=
        htrim_o_fit
      have hres_fit : outPtr + ((matchingConcreteRow X.length pairs).encode ++ W.encode).length < 2 ^ w := by
        simp only [rootedQueryWords] at hqOut_le
        dsimp only [qHp0, remAfterQ, remAfterEnc] at hqEnd_le hq_fit ⊢; wr_omega
      have hgf2 : gPtr + 1 + 1 + (G.m + G.m) < 2 ^ w := by
        rw [graph_encode_length] at hgfit; wr_omega
      -- Call `outEnd := trimP(gPtr, xPtr, resPtr, qEnd, outPtr)` with `rw = 0, ro = 0`.
      have htw_zero : Assn.free qEnd tw = Assn.tank qEnd (tw + 0) * $ (-(tw : ℤ)) := by
        rw [Nat.add_zero]; exact free_eq_tank_debt qEnd tw
      have hto_zero : Assn.free (qEnd + tw) to_ =
          Assn.tank (qEnd + X.length * (6 * (G.n + G.m) + 3)) (to_ + 0) * $ (-(to_ : ℤ)) := by
        rw [Nat.add_zero]; exact free_eq_tank_debt (qEnd + tw) to_
      sep_apply htw_zero
      sep_apply hto_zero
      sep_step from (G, X, pairs, W, 0, 0) -- outEnd := trimP(...)
      subst houtEnd
      -- `trimP` returned `Ps` with `RealizesMatching G X pairs Ps` and `(Transaction.encode ⟨Ps⟩).length ≤ to_`.
      wr_set txLen := (Transaction.encode ⟨Ps⟩).length
      have htx_le : txLen ≤ to_ := by assumption
      have hReal : RealizesMatching G X pairs Ps := by assumption
      -- Merge leftover output tank `Assn.tank (qEnd + tw + txLen) (to_ - txLen)` with
      -- `Assn.free (qEnd + tw + to_) (remAfterQ - tw - to_ + r)` to get `Assn.free (qEnd + tw + txLen) r`.
      sep_apply (show Assn.list (qEnd + X.length * (6 * (G.n + G.m) + 3)) (Transaction.encode ⟨Ps⟩) =
          Assn.list (qEnd + tw) (allowedPairsWords (some ⟨Ps⟩)) from rfl)
      sep_apply (show Assn.tank (qEnd + X.length * (6 * (G.n + G.m) + 3) + txLen) (to_ - txLen + 0) =
          Assn.tank (qEnd + tw + txLen) (to_ - txLen + 0) from rfl)
      sep_apply tank_le_free_gc (qEnd + tw + txLen) (to_ - txLen + 0)
      have hfree_merge : Assn.free (qEnd + tw + txLen) (to_ - txLen + 0) *
          Assn.free (qEnd + tw + to_) (remAfterQ - tw - to_ + r) =
          Assn.free (qEnd + tw + txLen) r *
          Assn.free (qEnd + tw + txLen + r) (to_ - txLen + (remAfterQ - tw - to_)) := by
        rw [Nat.add_zero,
          show qEnd + tw + to_ = qEnd + tw + txLen + (to_ - txLen) by wr_omega,
          ← free_split,
          show to_ - txLen + (remAfterQ - tw - to_ + r) =
            r + (to_ - txLen + (remAfterQ - tw - to_)) by wr_omega,
          free_split]
      sep_apply hfree_merge
      -- Merge all scratch blocks in `[hp + 2, qEnd + tw)` into `Assn.block (hp + 2) (qEnd + tw - (hp + 2))`.
      sep_apply pathsOnAllowedPairs_hit_merge (rLen := rLen) rfl rfl rfl hqOut_ge hqOut_le
      have hblk0 : Assn.free (qEnd + tw + txLen) r =
          Assn.block (qEnd + tw + (allowedPairsWords (some ⟨Ps⟩)).length)
            (qEnd + tw + txLen - (qEnd + tw + (allowedPairsWords (some ⟨Ps⟩)).length)) *
          Assn.free (qEnd + tw + txLen) r := by
        simp [allowedPairsWords, txLen]
      sep_apply hblk0
      have hqEnd_ge : hp + 2 ≤ qEnd := by dsimp only [qHp0] at hqOut_ge; wr_omega
      clear hqOut_ge hqOut_le hres_fit hcond hRmem hWval hpm hblk0
      sep_step -- mem[hp] := outPtr
      sep_step -- mem[hp + 1] := outEnd - outPtr
      have hsub_len : qEnd + X.length * (6 * (G.n + G.m) + 3) + (Transaction.encode ⟨Ps⟩).length -
          (qEnd + X.length * (6 * (G.n + G.m) + 3)) = (allowedPairsWords (some ⟨Ps⟩)).length := by
        simp [allowedPairsWords]
      sep_apply (congrArg (fun x => (hp + 1 ↦ x)) hsub_len)
      sep_apply (show (hp ↦ qEnd + X.length * (6 * (G.n + G.m) + 3)) = (hp ↦ qEnd + tw) from rfl)
      refine SE.ret ((EvalsTo.reg 13).congr_val (v' := qEnd + tw + txLen) rfl) (n := 2) rfl rfl ?_
      repeat rw [List.prod_cons]
      rw [List.prod_nil, mul_one]
      refine le_trans ?_ (Assn.mul_le_mul_of_le
        (le_iSup_of_le gPtr (le_iSup_of_le xPtr (le_iSup_of_le msPtr (le_iSup_of_le hp
          (le_iSup_of_le (qEnd + tw) (le_iSup_of_le (some ⟨Ps⟩) le_rfl)))))) le_rfl)
      sep_entail
      · have hcred_nat : (X.length + rLen) + encodeMatchingRowsCost X.length matchings.length +
            qBud + tw + to_ + trimWitnessToPathsCost X.length G.n G.m + 150 ≤ bud := by
          dsimp only [bud, pairsBudget, tw, to_]; wr_omega
        have hcast : ((X.length + rLen : ℕ) : ℤ) + (encodeMatchingRowsCost X.length matchings.length : ℤ) +
            (qBud : ℤ) + (tw : ℤ) + (to_ : ℤ) + (trimWitnessToPathsCost X.length G.n G.m : ℤ) + 150 ≤
            (bud : ℤ) := by exact_mod_cast hcred_nat
        dsimp only [qBud, rLen, rows, tw, to_] at hcast ⊢
        wr_linarith
      · dsimp only [qHp0, remAfterQ, remAfterEnc, bud, pairsBudget, qBud, rLen, rows, tw, to_, txLen] at hqEnd_le hremQ_ge htx_le ⊢
        wr_omega
      · exact ⟨pairs, hpairs, hReal⟩

/-! ## 4. Surface restriction test (`par:surface-crop`, Section 10) -/

/-- Logical result of `cropTest` (`par:surface-crop`) on `(G, eMask, rayEdges, delV)`,
named society vertices `X`, and allowed partial matchings `matchings`:
* `some tx` (hit): there exist `pairs ∈ matchings` and `Ps_J` realizing `pairs` on `X` in
  `J = cropGraph G eMask rayEdges delV` such that `tx.paths = Ps_J.map (liftPath (cropOrigE ...))`.
* `none` (miss): no matching in `matchings` is realized on `X` in `J`. -/
def CropTestResult (G : Graph) (eMask rayEdges delV X : List ℕ)
    (matchings : List (List (ℕ × ℕ))) : Option Transaction → Prop
  | some tx => ∃ pairs ∈ matchings, ∃ Ps_J : List Path,
      RealizesMatching (cropGraph G eMask rayEdges delV) X pairs Ps_J ∧
      tx.paths = Ps_J.map (liftPath (cropOrigE G eMask rayEdges delV))
  | none => ∀ pairs ∈ matchings,
      ¬ ∃ Ps_J : List Path, RealizesMatching (cropGraph G eMask rayEdges delV) X pairs Ps_J

/-- Word-RAM procedure for `par:surface-crop` ("Test path pairings at a cycle"):
builds the restricted graph `J` and edge back-map `origE` (`cropP`), tests `matchings` on `(J, X)`
(`pairsP`), and on a hit lifts the returned transaction's edge identifiers back to `G` (`remapP`).
Writes `(outPtr, outLen)` at `(hp, hp + 1)` and returns the new heap top `v`. -/
wram_def cropTest (cropP pairsP remapP : ℕ)
    (gPtr, eMaskPtr, rayPtr, rayLen, delPtr, xPtr, a, msPtr, hp) {
  m := mem[gPtr + 1]
  jPtr := hp + 2
  oePtr := jPtr + 2 + m + m
  pHp := oePtr + m + m
  jM := cropP(gPtr, eMaskPtr, rayPtr, rayLen, delPtr, jPtr)
  pEnd := pairsP(jPtr, xPtr, a, msPtr, pHp)
  txPtr := mem[pHp]
  txLen := mem[pHp + 1]
  if txLen == 0 {
    mem[hp] := hp + 2
    mem[hp + 1] := 0
    return pEnd
  } else {
    outEnd := remapP(txPtr, oePtr, pEnd)
    mem[hp] := pEnd
    mem[hp + 1] := outEnd - pEnd
    return outEnd
  }
}

/-- Time and space budget of `cropTest` using the monotone envelope `maxBudget T_RM` so every
restricted graph `J` (`J.size ≤ G.size`) fits within the budget for `s = G.size + rayEdges.length`.
-/
def cropTestBudget (T_RM : ℕ × ℕ → ℕ → ℕ) (a K rowsLen s : ℕ) : ℕ :=
  2 + (2 + 4 * s) + buildCropGraphCost s s +
  pairsBudget (maxBudget T_RM) a K rowsLen s +
  trimOutSpace a s + remapTxEdgesCost (trimOutSpace a s) + 160

/-- Word-RAM specification of `cropTest` (`par:surface-crop`), taking `a`, `rayEdges`, and
`matchings` at run time with direct `2 ^ w` preconditions. -/
def cropTestSpec (w : ℕ) (T_RM : ℕ × ℕ → ℕ → ℕ) :
    Spec (Graph × List ℕ × List ℕ × List ℕ × List ℕ × List (List (ℕ × ℕ)) × ℕ) where
  pre := fun (G, eMask, rayEdges, delV, X, matchings, r) args =>
    ⨆ (gPtr : ℕ) (eMaskPtr : ℕ) (rayPtr : ℕ) (delPtr : ℕ) (xPtr : ℕ) (msPtr : ℕ) (hp : ℕ),
      let rows := matchings.map (matchingConcreteRow X.length)
      let bud := cropTestBudget T_RM X.length matchings.length (encodeConcreteRows rows).length
        (G.size + rayEdges.length)
      ⌜args = [gPtr, eMaskPtr, rayPtr, rayEdges.length, delPtr, xPtr, X.length, msPtr, hp] ∧
        G.IsValid ∧ eMask.length = G.m ∧ delV.length = G.n ∧
        X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
        (∀ m ∈ matchings, IsPartialMatching X.length m) ∧
        6 * (G.n + G.m) + 3 < 2 ^ w ∧
        gPtr + G.encode.length < 2 ^ w ∧
        xPtr + X.length < 2 ^ w ∧
        msPtr + (encodeMatchings matchings).length < 2 ^ w ∧
        hp + bud + r < 2 ^ w⌝ *
      Assn.list gPtr G.encode * Assn.list eMaskPtr eMask * Assn.list rayPtr rayEdges *
      Assn.list delPtr delV * Assn.list xPtr X * Assn.list msPtr (encodeMatchings matchings) *
      Assn.free hp (bud + r) * $ (bud : ℤ)
  post := fun (G, eMask, rayEdges, delV, X, matchings, r) args v =>
    ⨆ (gPtr : ℕ) (eMaskPtr : ℕ) (rayPtr : ℕ) (delPtr : ℕ) (xPtr : ℕ) (msPtr : ℕ) (hp : ℕ)
      (outPtr : ℕ) (res : Option Transaction),
      let rows := matchings.map (matchingConcreteRow X.length)
      let bud := cropTestBudget T_RM X.length matchings.length (encodeConcreteRows rows).length
        (G.size + rayEdges.length)
      ⌜args = [gPtr, eMaskPtr, rayPtr, rayEdges.length, delPtr, xPtr, X.length, msPtr, hp] ∧
        hp + 2 ≤ outPtr ∧ outPtr + (allowedPairsWords res).length ≤ v ∧
        v ≤ hp + bud ∧
        CropTestResult G eMask rayEdges delV X matchings res⌝ *
      Assn.list gPtr G.encode * Assn.list eMaskPtr eMask * Assn.list rayPtr rayEdges *
      Assn.list delPtr delV * Assn.list xPtr X * Assn.list msPtr (encodeMatchings matchings) *
      (hp ↦ outPtr) * (hp + 1 ↦ (allowedPairsWords res).length) *
      Assn.block (hp + 2) (outPtr - (hp + 2)) *
      Assn.list outPtr (allowedPairsWords res) *
      Assn.block (outPtr + (allowedPairsWords res).length)
        (v - (outPtr + (allowedPairsWords res).length)) *
      Assn.free v r

private theorem cropGraphAssn_le_block (h m : ℕ) (J : Graph) (origE : List ℕ)
    (hJm : J.m ≤ m) (hOE : origE.length = J.m) :
    cropGraphAssn h m J origE ≤ Assn.block h (2 + 4 * m) := by
  unfold cropGraphAssn
  have h1 : Assn.list h J.encode ≤ Assn.block h (2 + 2 * J.m) :=
    Assn.list_le_block (graph_encode_length J)
  have h2 : Assn.list (h + 1 + 1 + (m + m)) origE ≤ Assn.block (h + 1 + 1 + (m + m)) origE.length :=
    Assn.list_le_block rfl
  have hcomb := Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le h1 (le_rfl : Assn.block (h + 1 + 1 + (J.m + J.m)) (m + m - (J.m + J.m)) ≤ _))
        h2)
      (le_rfl : Assn.block (h + 1 + 1 + (m + m) + origE.length) (m - origE.length) ≤ _))
    (le_rfl : Assn.block (h + 1 + 1 + (m + m) + m) m ≤ _)
  refine le_trans hcomb (le_of_eq ?_)
  rw [show h + 1 + 1 + (J.m + J.m) = h + (2 + 2 * J.m) by wr_omega, ← Assn.block_add,
    show h + 1 + 1 + (m + m) = h + (2 + 2 * J.m + (m + m - (J.m + J.m))) by wr_omega,
    ← Assn.block_add,
    show h + (2 + 2 * J.m + (m + m - (J.m + J.m))) + origE.length =
      h + (2 + 2 * J.m + (m + m - (J.m + J.m)) + origE.length) by wr_omega,
    ← Assn.block_add,
    show h + (2 + 2 * J.m + (m + m - (J.m + J.m))) + m =
      h + (2 + 2 * J.m + (m + m - (J.m + J.m)) + origE.length + (m - origE.length)) by wr_omega,
    ← Assn.block_add]
  congr 1; wr_omega

private theorem map_liftPath_tx_encode_length (origE : List ℕ) (Ps : List Path) :
    (Transaction.encode ⟨Ps.map (liftPath origE)⟩).length = (Transaction.encode ⟨Ps⟩).length := by
  simp only [Transaction.encode, List.length_cons, List.length_flatMap, List.map_map]
  congr 2
  apply List.map_congr_left
  intro P _
  exact liftPath_encode_length origE P

/-- `cropTest` meets `cropTestSpec` with budget `cropTestBudget T_RM`. -/
theorem cropTest_meets {w : ℕ} {p : Program} {f cropP pairsP remapP : ℕ}
    {T_RM : ℕ × ℕ → ℕ → ℕ}
    (hproc : p.procs[f]? = some (cropTest cropP pairsP remapP))
    (hcrop : Meets w p cropP ((buildCropGraphSpec w).withCost fun x _ =>
      buildCropGraphCost x.1.m x.2.2.1.length))
    (hpairs : Meets w p pairsP (pathsOnAllowedPairsSpec w T_RM))
    (hremap : Meets w p remapP ((remapTxEdgesSpec w).withCost fun x _ =>
      remapTxEdgesCost (Transaction.encode ⟨x.1⟩).length)) :
    Meets w p f (cropTestSpec w T_RM) := by
  sep_enter ⟨G, eMask, rayEdges, delV, X, matchings, r⟩ with
    hG heMask hdelV hXnd hXlt hms hstepfit hgfit hxfit hmsfit hhpfit
  wr_set J := cropGraph G eMask rayEdges delV
  wr_set origE := cropOrigE G eMask rayEdges delV
  wr_set rows := matchings.map (matchingConcreteRow X.length)
  wr_set rLen := (encodeConcreteRows rows).length
  wr_set s := G.size + rayEdges.length
  wr_set bud := cropTestBudget T_RM X.length matchings.length rLen s
  have hJn : J.n = G.n := rfl
  have hJm_eq : J.m = origE.length := cropGraph_m G eMask rayEdges delV
  have hJm_le : J.m ≤ G.m := by
    rw [hJm_eq]; simpa [origE, cropOrigE, cropOrigEPrefix] using List.length_filter_le _ (List.range G.m)
  have hJsize_le : J.size ≤ s := by simp only [Graph.size, s]; wr_omega
  have hJvalid : J.IsValid := cropGraph_isValid hG eMask rayEdges delV
  have hGm_le_s : G.m ≤ s := by simp [Graph.size, s]; wr_omega
  have hGn_le_s : G.n ≤ s := by simp [Graph.size, s]; wr_omega
  have hrl_le_s : rayEdges.length ≤ s := by simp [s]
  wr_set pBud := pairsBudget T_RM X.length matchings.length rLen J.size
  have hpBud_le : pBud ≤ pairsBudget (maxBudget T_RM) X.length matchings.length rLen s := by
    unfold pBud pairsBudget
    have h1 : T_RM (X.length, 0) (J.size + rLen) ≤ maxBudget T_RM (X.length, 0) (s + rLen) :=
      le_maxBudget (by wr_omega)
    have h2 := trimWorkSpace_mono (a := X.length) hJsize_le hJsize_le
    have h3 := trimOutSpace_mono (a := X.length) hJsize_le
    have h4 := trimWitnessToPathsCost_mono (a := X.length) hJsize_le hJsize_le
    wr_omega
  have hcropSpace_eq : 1 + 1 + (G.m + G.m) + G.m + G.m = 2 + 4 * G.m := by wr_omega
  have hcropCost_le : buildCropGraphCost G.m rayEdges.length ≤ buildCropGraphCost s s := by
    unfold buildCropGraphCost; wr_omega
  -- Split `Assn.free hp (bud + r)` into header (2) + restriction region (`2 + 4 * G.m`) + rest.
  wr_set rem1 := bud - 2 - (2 + 4 * G.m)
  have hbud_sp1 : bud + r = 2 + ((2 + 4 * G.m) + (rem1 + r)) := by
    dsimp only [rem1, bud, cropTestBudget]; wr_omega
  sep_apply (congrArg (Assn.free hp) hbud_sp1)
  sep_apply free_split hp 2 ((2 + 4 * G.m) + (rem1 + r))
  sep_apply free_split (hp + 2) (2 + 4 * G.m) (rem1 + r)
  have hhdr : Assn.free hp 2 = (hp ↦ 0) * (hp + 1 ↦ 0) := by
    simp [Assn.free, Assn.list_cons, Assn.list_nil]
  sep_apply hhdr
  -- Read `m := mem[gPtr + 1]` and compute `jPtr, oePtr, pHp`.
  sep_apply list_encode_eq gPtr G
  sep_step -- m := mem[gPtr + 1]
  sep_apply (list_encode_eq gPtr G).symm
  sep_step -- jPtr := hp + 2
  sep_step -- oePtr := jPtr + 2 + m + m
  subst hoePtr
  sep_step -- pHp := oePtr + m + m
  subst hpHp
  -- Call `jM := cropP(...)` with `r = 0`.
  have hfree_crop : Assn.free (hp + 2) (2 + 4 * G.m) =
      Assn.tank (hp + 2) (1 + 1 + (G.m + G.m) + G.m + G.m + 0) * $ (-((2 + 4 * G.m : ℕ) : ℤ)) := by
    rw [show 1 + 1 + (G.m + G.m) + G.m + G.m + 0 = 2 + 4 * G.m by wr_omega]
    exact free_eq_tank_debt (hp + 2) (2 + 4 * G.m)
  sep_apply hfree_crop
  have hgf2 : gPtr + 1 + 1 < 2 ^ w := by rw [graph_encode_length] at hgfit; wr_omega
  have hcrop_fit : hp + 2 + 1 + 1 + (G.m + G.m) + G.m + G.m < 2 ^ w := by
    dsimp only [bud, cropTestBudget] at hhpfit; wr_omega
  sep_step from (G, eMask, rayEdges, delV, 0) -- jM := cropP(...)
  -- Unpack `cropGraphAssn` so `Assn.list (hp + 2) J.encode` and `Assn.list oePtr origE` are exposed.
  have hcrop_unpack : cropGraphAssn (hp + 2) G.m J origE =
      Assn.list (hp + 2) J.encode *
      Assn.block (hp + 2 + 1 + 1 + (J.m + J.m)) (G.m + G.m - (J.m + J.m)) *
      Assn.list (hp + 2 + 1 + 1 + (G.m + G.m)) origE *
      Assn.block (hp + 2 + 1 + 1 + (G.m + G.m) + origE.length) (G.m - origE.length) *
      Assn.block (hp + 2 + 1 + 1 + (G.m + G.m) + G.m) G.m := rfl
  sep_apply hcrop_unpack
  -- Call `pEnd := pairsP(jPtr, xPtr, a, msPtr, pHp)` with remainder `rem2 + r`.
  wr_set pHp0 := hp + 2 + 2 + G.m + G.m + G.m + G.m
  wr_set rem2 := rem1 - pBud
  have hrem1_sp : rem1 + r = pBud + (rem2 + r) := by
    dsimp only [rem2, rem1, bud, cropTestBudget]; wr_omega
  have hfree_p : Assn.free (hp + 2 + (2 + 4 * G.m)) (rem1 + r) =
      Assn.free pHp0 (pBud + (rem2 + r)) := by
    rw [hrem1_sp]; congr 1; dsimp only [pHp0]; wr_omega
  sep_apply hfree_p
  have hJ_step_fit : 6 * (J.n + J.m) + 3 < 2 ^ w := by wr_omega
  have hJ_enc_fit : hp + 2 + J.encode.length < 2 ^ w := by
    rw [graph_encode_length]; dsimp only [bud, cropTestBudget] at hhpfit; wr_omega
  have hp_fit : pHp0 + pBud + (rem2 + r) < 2 ^ w := by
    dsimp only [pHp0, rem2, rem1, bud, cropTestBudget] at hhpfit ⊢; wr_omega
  sep_step from (J, X, matchings, rem2 + r) -- pEnd := pairsP(...)
  have hpEnd_le : pEnd ≤ pHp0 + pBud := by assumption
  have hpOut_ge : pHp0 + 2 ≤ outPtr := by assumption
  have hpOut_le : outPtr + (allowedPairsWords res).length ≤ pEnd := by assumption
  have hpRes : AllowedPairsResult J X matchings res := by assumption
  sep_step -- txPtr := mem[pHp]
  sep_step -- txLen := mem[pHp + 1]
  subst htxLen
  sep_step -- if txLen == 0
  · -- Miss branch: `res = none`.
    have hres_none : res = none := (allowedPairsWords_length_eq_zero_iff res).mp hcond
    subst hres_none
    -- miss result carries over to the cropped graph specification
    have hcrop_none : CropTestResult G eMask rayEdges delV X matchings none := hpRes
    sep_apply hcrop_unpack.symm
    sep_apply cropGraphAssn_le_block (hp + 2) G.m J origE hJm_le hJm_eq.symm
    have hblk_ph1 : (pHp0 ↦ outPtr) ≤ Assn.block pHp0 1 := by
      have := Assn.list_le_block (a := pHp0) (l := [outPtr]) (n := 1) rfl
      simpa [Assn.list_cons, Assn.list_nil] using this
    have hblk_ph2 : (pHp0 + 1 ↦ 0) ≤ Assn.block (pHp0 + 1) 1 := by
      have := Assn.list_le_block (a := pHp0 + 1) (l := [0]) (n := 1) rfl
      simpa [Assn.list_cons, Assn.list_nil] using this
    sep_apply hblk_ph1
    sep_apply hblk_ph2
    have hfree_miss : Assn.free pEnd (rem2 + r) =
        Assn.free pEnd r * Assn.free (pEnd + r) rem2 := by
      rw [Nat.add_comm rem2 r, free_split]
    sep_apply hfree_miss
    sep_step -- mem[hp] := hp + 2
    sep_step -- mem[hp + 1] := 0
    sep_step -- return pEnd
    refine le_trans ?_ (Assn.mul_le_mul_of_le
      (le_iSup_of_le gPtr (le_iSup_of_le eMaskPtr (le_iSup_of_le rayPtr (le_iSup_of_le delPtr
        (le_iSup_of_le xPtr (le_iSup_of_le msPtr (le_iSup_of_le hp
          (le_iSup_of_le (hp + 2) (le_iSup_of_le (none : Option Transaction) le_rfl))))))))) le_rfl)
    simp only [allowedPairsWords, List.length_nil, Nat.add_zero, Nat.sub_self, Assn.block_zero,
      Assn.list_nil, mul_one]
    have hmerge : Assn.block (hp + 2) (2 + 4 * G.m) * Assn.block pHp0 1 * Assn.block (pHp0 + 1) 1 *
        Assn.block (pHp0 + 2) (outPtr - (pHp0 + 2)) *
        Assn.block (outPtr + 0) (pEnd - (outPtr + 0)) =
        Assn.block (hp + 2) (pEnd - (hp + 2)) := by
      rw [show pHp0 = hp + 2 + (2 + 4 * G.m) by dsimp only [pHp0]; wr_omega,
        ← Assn.block_add,
        show hp + 2 + (2 + 4 * G.m) + 1 = hp + 2 + (2 + 4 * G.m + 1) by wr_omega,
        ← Assn.block_add,
        show hp + 2 + (2 + 4 * G.m) + 2 = hp + 2 + (2 + 4 * G.m + 1 + 1) by wr_omega,
        ← Assn.block_add,
        show outPtr + 0 = hp + 2 + (2 + 4 * G.m + 1 + 1 + (outPtr - (hp + 2 + (2 + 4 * G.m + 1 + 1)))) by
          dsimp only [pHp0] at hpOut_ge; wr_omega,
        ← Assn.block_add]
      congr 1; dsimp only [pHp0] at hpOut_ge hpOut_le; wr_omega
    sep_apply hmerge
    sep_entail
    · have hcred_nat : (2 + 4 * G.m) + buildCropGraphCost G.m rayEdges.length + pBud + 140 ≤ bud := by
        dsimp only [bud, cropTestBudget]; wr_omega
      have hcast : ((2 + 4 * G.m : ℕ) : ℤ) + (buildCropGraphCost G.m rayEdges.length : ℤ) +
          (pBud : ℤ) + 140 ≤ (bud : ℤ) := by exact_mod_cast hcred_nat
      dsimp only [pBud, rLen, rows] at hcast ⊢
      wr_linarith
    · dsimp only [pHp0, bud, cropTestBudget, s, rLen, rows] at hpEnd_le hpBud_le ⊢; wr_omega
  · -- Hit branch: `res = some tx`, remap edge IDs via `origE`.
    cases res with
    | none => simp [allowedPairsWords] at hcond
    | some tx =>
      cases tx with
      | mk Ps =>
      obtain ⟨pairs, hpairs, hReal⟩ := hpRes
      have hpm := hms pairs hpairs
      have he_lt : ∀ P ∈ Ps, ∀ e ∈ P.edges, e < origE.length := by
        intro P hP e he
        obtain ⟨k, hk, hPk_eq⟩ := List.mem_iff_getElem.mp hP
        have hk' : k < pairs.length := by rw [← hReal.1]; exact hk
        have hPk := (hReal.2.1 k hk').1
        rw [List.getD_eq_getElem _ _ hk, hPk_eq] at hPk
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
        have hlt := (hPk.2.2.2.2 ⟨idx, hidx⟩).1
        change P.edges[idx]'hidx < J.m at hlt
        wr_omega
      -- Bound `(Transaction.encode ⟨Ps⟩).length ≤ trimOutSpace X.length s`.
      have htx_le : (Transaction.encode ⟨Ps⟩).length ≤ trimOutSpace X.length s := by
        have h1 : ∀ P ∈ Ps, P.encode.length ≤ 2 * G.n + 3 := by
          intro P hP
          obtain ⟨k, hk, hPk_eq⟩ := List.mem_iff_getElem.mp hP
          have hk' : k < pairs.length := by rw [← hReal.1]; exact hk
          have hPk := (hReal.2.1 k hk').1
          rw [List.getD_eq_getElem _ _ hk, hPk_eq] at hPk
          have hvl : P.verts.length ≤ G.n :=
            nodup_lt_length_le hPk.2.1 (fun v hv => hPk.2.2.2.1 v hv)
          have hel : P.edges.length ≤ G.n := by have := hPk.2.2.1; wr_omega
          simp only [Path.encode, encList, List.length_append, List.length_cons]; wr_omega
        have hsum : (Ps.flatMap Path.encode).length ≤ Ps.length * (2 * G.n + 3) := by
          have haux : ∀ (l : List Path), (∀ P ∈ l, P.encode.length ≤ 2 * G.n + 3) →
              (l.flatMap Path.encode).length ≤ l.length * (2 * G.n + 3) := by
            intro l hl
            induction l with
            | nil => simp
            | cons hd tl ih =>
              simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
              have hhd := hl hd (List.mem_cons_self ..)
              have htl := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
              wr_linarith
          exact haux Ps h1
        have hplen : Ps.length ≤ X.length := by
          have := matchingUnused_length hpm; rw [hReal.1]; wr_omega
        have hmul : Ps.length * (2 * G.n + 3) ≤ X.length * (2 * s + 3) :=
          Nat.mul_le_mul hplen (by wr_omega)
        simp only [Transaction.encode, List.length_cons, trimOutSpace]; wr_omega
      wr_set txEnc := Transaction.encode ⟨Ps⟩
      have hrem2_ge : txEnc.length ≤ rem2 := by
        dsimp only [rem2, rem1, bud, cropTestBudget]; wr_omega
      have hremap_cost_le : remapTxEdgesCost txEnc.length ≤ remapTxEdgesCost (trimOutSpace X.length s) := by
        unfold remapTxEdgesCost; wr_omega
      have hfree_hit : Assn.free pEnd (rem2 + r) =
          Assn.tank pEnd (txEnc.length + 0) * $ (-(txEnc.length : ℤ)) *
          Assn.free (pEnd + txEnc.length) (rem2 - txEnc.length + r) := by
        rw [Nat.add_zero, ← free_eq_tank_debt,
          show rem2 + r = txEnc.length + (rem2 - txEnc.length + r) by wr_omega,
          free_split]
      sep_apply hfree_hit
      have htx_words_eq : allowedPairsWords (some ⟨Ps⟩) = txEnc := rfl
      have hoe_addr_eq : hp + 2 + 1 + 1 + (G.m + G.m) = hp + 2 + 2 + G.m + G.m := by wr_omega
      sep_apply (congrArg (Assn.list outPtr) htx_words_eq)
      sep_apply (congrArg (fun a => Assn.list a origE) hoe_addr_eq)
      have htx_fit : outPtr + txEnc.length < 2 ^ w := by
        rw [htx_words_eq] at hpOut_le
        dsimp only [pHp0, rem2, rem1, bud, cropTestBudget] at hpEnd_le hhpfit ⊢; wr_omega
      have hout_fit : pEnd + txEnc.length + 0 < 2 ^ w := by
        dsimp only [pHp0, rem2, rem1, bud, cropTestBudget] at hpEnd_le hhpfit ⊢; wr_omega
      clear hjM
      sep_step from (Ps, origE, 0) -- outEnd := remapP(txPtr, oePtr, pEnd)
      subst houtEnd
      sep_apply (congrArg (fun a => Assn.list a origE) hoe_addr_eq.symm)
      wr_set outTx : Transaction := ⟨Ps.map (liftPath origE)⟩
      have houtLen_eq : outTx.encode.length = txEnc.length :=
        map_liftPath_tx_encode_length origE Ps
      -- Pack blocks in `[hp + 2, pEnd)` and split `Assn.free (pEnd + outTx.encode.length) r`.
      sep_apply hcrop_unpack.symm
      sep_apply cropGraphAssn_le_block (hp + 2) G.m J origE hJm_le hJm_eq.symm
      have hblk_ph1 : (pHp0 ↦ outPtr) ≤ Assn.block pHp0 1 := by
        have := Assn.list_le_block (a := pHp0) (l := [outPtr]) (n := 1) rfl
        simpa [Assn.list_cons, Assn.list_nil] using this
      have hblk_ph2 : (pHp0 + 1 ↦ (allowedPairsWords (some ⟨Ps⟩)).length) ≤ Assn.block (pHp0 + 1) 1 := by
        have := Assn.list_le_block (a := pHp0 + 1) (l := [(allowedPairsWords (some ⟨Ps⟩)).length]) (n := 1) rfl
        simpa [Assn.list_cons, Assn.list_nil] using this
      have hblk_tx : Assn.list outPtr txEnc ≤ Assn.block outPtr txEnc.length :=
        Assn.list_le_block rfl
      sep_apply hblk_ph1
      sep_apply hblk_ph2
      sep_apply hblk_tx
      have hfree_fin : Assn.free (pEnd + txEnc.length) (rem2 - txEnc.length + r) =
          Assn.free (pEnd + outTx.encode.length) r *
          Assn.free (pEnd + outTx.encode.length + r) (rem2 - txEnc.length) := by
        rw [houtLen_eq, Nat.add_comm (rem2 - txEnc.length) r, free_split]
      sep_apply hfree_fin
      sep_step -- mem[hp] := pEnd
      sep_step -- mem[hp + 1] := outEnd - pEnd
      sep_step -- return outEnd
      refine le_trans ?_ (Assn.mul_le_mul_of_le
        (le_iSup_of_le gPtr (le_iSup_of_le eMaskPtr (le_iSup_of_le rayPtr (le_iSup_of_le delPtr
          (le_iSup_of_le xPtr (le_iSup_of_le msPtr (le_iSup_of_le hp
            (le_iSup_of_le pEnd (le_iSup_of_le (some outTx) le_rfl))))))))) le_rfl)
      simp only [allowedPairsWords, Nat.add_sub_cancel_left, Nat.sub_self, Assn.block_zero, mul_one]
      have hmerge : Assn.block (hp + 2) (2 + 4 * G.m) * Assn.block pHp0 1 * Assn.block (pHp0 + 1) 1 *
          Assn.block (pHp0 + 2) (outPtr - (pHp0 + 2)) *
          Assn.block outPtr txEnc.length *
          Assn.block (outPtr + txEnc.length) (pEnd - (outPtr + txEnc.length)) =
          Assn.block (hp + 2) (pEnd - (hp + 2)) := by
        rw [block_merge2 (by dsimp only [pHp0]; wr_omega),
          block_merge2 (by dsimp only [pHp0]; wr_omega),
          block_merge2 (by dsimp only [pHp0]; wr_omega),
          block_merge2 (by dsimp only [pHp0] at hpOut_ge; wr_omega),
          block_merge2 (by dsimp only [pHp0] at hpOut_ge; wr_omega)]
        congr 1; rw [htx_words_eq] at hpOut_le; dsimp only [pHp0] at hpOut_ge hpOut_le; wr_omega
      sep_apply hmerge
      sep_entail
      · have hcred_nat : (2 + 4 * G.m) + buildCropGraphCost G.m rayEdges.length + pBud +
            txEnc.length + remapTxEdgesCost txEnc.length + 140 ≤ bud := by
          dsimp only [bud, cropTestBudget]; wr_omega
        have hcast : ((2 + 4 * G.m : ℕ) : ℤ) + (buildCropGraphCost G.m rayEdges.length : ℤ) +
            (pBud : ℤ) + (txEnc.length : ℤ) + (remapTxEdgesCost txEnc.length : ℤ) + 140 ≤
            (bud : ℤ) := by exact_mod_cast hcred_nat
        dsimp only [pBud, rLen, rows, txEnc] at hcast ⊢
        wr_linarith
      · dsimp only [pHp0, rem2, rem1, bud, cropTestBudget, s, rLen, rows] at hpEnd_le hpBud_le htx_le ⊢
        wr_omega
      · exact ⟨pairs, hpairs, Ps, hReal, rfl⟩

/-! ## 5. Runtime crooked-boundary matching generator (`unrankOnePerm`, `emitCrookedPerm`,
`genCrookedMatchings`) -/

/-- One Fisher–Yates unranking step at index `k < r`: swap slots `k` and `k + (rem % (r - k))`,
and replace `rem` by `rem / (r - k)`. -/
def fyStep (r k : ℕ) (st : List ℕ × ℕ) : List ℕ × ℕ :=
  let d := r - k
  let q := st.2 % d
  let a := st.1.getD k 0
  let b := st.1.getD (k + q) 0
  ((st.1.set k b).set (k + q) a, st.2 / d)

/-- Result of running `k` steps of Fisher–Yates unranking starting from `(List.range r, idx)`. -/
def fyLoop (r idx : ℕ) : ℕ → List ℕ × ℕ
  | 0 => (List.range r, idx)
  | k + 1 => fyStep r k (fyLoop r idx k)

/-- The `idx`-th permutation of `List.range r` produced by Fisher–Yates unranking. -/
def unrankPerm (r idx : ℕ) : List ℕ := (fyLoop r idx r).1

private theorem list_swap_set_perm {l : List ℕ} {i j : ℕ} (hi : i < l.length) (hj : j < l.length) :
    ((l.set i (l.getD j 0)).set j (l.getD i 0)).Perm l := by
  by_cases hij : i = j
  · subst hij
    rw [List.getD_eq_getElem _ _ hi]
    have h1 : l.set i (l[i]'hi) = l := List.set_getElem_self hi
    rw [h1, h1]
  · have h1 : l.getD j 0 = l[j]'hj := List.getD_eq_getElem _ _ hj
    have h2 : l.getD i 0 = l[i]'hi := List.getD_eq_getElem _ _ hi
    rw [h1, h2]
    have hsw : (l.set i (l[j]'hj)).set j (l[i]'hi) = l.swap i j := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        simp only [List.getElem_swap, List.getElem_set]
        by_cases hkj : j = k
        · subst hkj; simp [Ne.symm hij, hi]
        · by_cases hki : i = k
          · subst hki; simp [hkj, hj]
          · simp [hkj, hki, Ne.symm hkj, Ne.symm hki]
    rw [hsw]
    exact List.swap_perm l i j

theorem fyLoop_perm (r idx k : ℕ) (hk : k ≤ r) : (fyLoop r idx k).1.Perm (List.range r) := by
  induction k with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    have hk' : k < r := by wr_omega
    have hprev := ih (by wr_omega)
    have hlen : (fyLoop r idx k).1.length = r := hprev.length_eq.trans List.length_range
    have hq : (fyLoop r idx k).2 % (r - k) < r - k := Nat.mod_lt _ (by wr_omega)
    exact (list_swap_set_perm (by wr_omega) (by wr_omega)).trans hprev

theorem unrankPerm_perm (r idx : ℕ) : (unrankPerm r idx).Perm (List.range r) :=
  fyLoop_perm r idx r le_rfl

/-- Generalized Fisher–Yates loop starting from an arbitrary list `l` of length `r` at offset `k`. -/
private def fyRun (r : ℕ) : ℕ → List ℕ → ℕ → List ℕ
  | k, l, rem =>
    if k < r then
      let d := r - k
      let q := rem % d
      let a := l.getD k 0
      let b := l.getD (k + q) 0
      fyRun r (k + 1) ((l.set k b).set (k + q) a) (rem / d)
    else l
termination_by k => r - k

private theorem fyRun_eq_fyLoop (r idx : ℕ) :
    ∀ k ≤ r, fyRun r k (fyLoop r idx k).1 (fyLoop r idx k).2 = unrankPerm r idx := by
  intro k hk
  induction hd : r - k generalizing k with
  | zero =>
    have hkr : k = r := by wr_omega
    subst hkr; unfold fyRun; simp [unrankPerm]
  | succ d ih =>
    have hlt : k < r := by wr_omega
    rw [fyRun]; simp only [hlt, ↓reduceIte]
    exact ih (k + 1) (by wr_omega) (by wr_omega)

private theorem fyRun_getElem_lt (r k : ℕ) (l : List ℕ) (rem : ℕ) (hl : l.length = r)
    (j : ℕ) (hj : j < k) :
    (fyRun r k l rem).getD j 0 = l.getD j 0 := by
  induction hd : r - k generalizing k l rem with
  | zero => unfold fyRun; simp [show ¬ k < r by wr_omega]
  | succ d ih =>
    have hlt : k < r := by wr_omega
    rw [fyRun]; simp only [hlt, ↓reduceIte]
    have hq : rem % (r - k) < r - k := Nat.mod_lt _ (by wr_omega)
    have hl' : ((l.set k (l.getD (k + rem % (r - k)) 0)).set (k + rem % (r - k)) (l.getD k 0)).length = r := by
      simp [hl]
    rw [ih (k + 1) _ (rem / (r - k)) hl' (by wr_omega) (by wr_omega)]
    rw [getD_set_ne (by wr_omega), getD_set_ne (by wr_omega)]

private theorem fyRun_inj (r k : ℕ) :
    ∀ (l : List ℕ) (_hl : l.length = r) (_hnd : l.Nodup) (rem₁ rem₂ : ℕ),
      rem₁ < Nat.factorial (r - k) → rem₂ < Nat.factorial (r - k) →
      fyRun r k l rem₁ = fyRun r k l rem₂ → rem₁ = rem₂ := by
  induction hd : r - k generalizing k with
  | zero =>
    intro l _ _ rem₁ rem₂ h1 h2 _
    simp only [Nat.factorial_zero] at h1 h2; wr_omega
  | succ d ih =>
    intro l hl hnd rem₁ rem₂ h1 h2 hEq
    have hlt : k < r := by wr_omega
    wr_set q₁ := rem₁ % (r - k)
    wr_set q₂ := rem₂ % (r - k)
    have hq1 : q₁ < r - k := Nat.mod_lt _ (by wr_omega)
    have hq2 : q₂ < r - k := Nat.mod_lt _ (by wr_omega)
    wr_set l₁ := (l.set k (l.getD (k + q₁) 0)).set (k + q₁) (l.getD k 0)
    wr_set l₂ := (l.set k (l.getD (k + q₂) 0)).set (k + q₂) (l.getD k 0)
    have hEq1 : fyRun r k l rem₁ = fyRun r (k + 1) l₁ (rem₁ / (r - k)) := by
      rw [fyRun]; simp only [hlt, ↓reduceIte]; rfl
    have hEq2 : fyRun r k l rem₂ = fyRun r (k + 1) l₂ (rem₂ / (r - k)) := by
      rw [fyRun]; simp only [hlt, ↓reduceIte]; rfl
    rw [hEq1, hEq2] at hEq
    have hl1_len : l₁.length = r := by simp [l₁, hl]
    have hl2_len : l₂.length = r := by simp [l₂, hl]
    -- Compare entry `k` (never modified by `fyRun r (k + 1)`) to deduce `q₁ = q₂`.
    have hk_eq : l₁.getD k 0 = l₂.getD k 0 := by
      have ha := fyRun_getElem_lt r (k + 1) l₁ (rem₁ / (r - k)) hl1_len k (by wr_omega)
      have hb := fyRun_getElem_lt r (k + 1) l₂ (rem₂ / (r - k)) hl2_len k (by wr_omega)
      rw [← ha, ← hb, hEq]
    have hl1_k : l₁.getD k 0 = l.getD (k + q₁) 0 := by
      dsimp only [l₁]
      by_cases h0 : q₁ = 0
      · simp only [h0, Nat.add_zero]
        rw [getD_set_eq (by simp [hl]; wr_omega)]
      · rw [getD_set_ne (by wr_omega), getD_set_eq (by simp [hl]; wr_omega)]
    have hl2_k : l₂.getD k 0 = l.getD (k + q₂) 0 := by
      dsimp only [l₂]
      by_cases h0 : q₂ = 0
      · simp only [h0, Nat.add_zero]
        rw [getD_set_eq (by simp [hl]; wr_omega)]
      · rw [getD_set_ne (by wr_omega), getD_set_eq (by simp [hl]; wr_omega)]
    rw [hl1_k, hl2_k, List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hk_eq
    have hkq_eq : k + q₁ = k + q₂ := (List.Nodup.getElem_inj_iff hnd).mp hk_eq
    have hq_eq : q₁ = q₂ := by wr_omega
    have hl_eq : l₁ = l₂ := by simp only [l₁, l₂, hq_eq]
    rw [hl_eq] at hEq
    have hl2_nd : l₂.Nodup :=
      ((list_swap_set_perm (l := l) (by wr_omega) (by wr_omega)).nodup_iff).mpr hnd
    have hfac : (d + 1).factorial = (r - k) * d.factorial := by
      rw [Nat.factorial_succ, ← hd]
    have hdiv1 : rem₁ / (r - k) < d.factorial := by
      rw [Nat.div_lt_iff_lt_mul (by wr_omega), Nat.mul_comm, ← hfac]; exact h1
    have hdiv2 : rem₂ / (r - k) < d.factorial := by
      rw [Nat.div_lt_iff_lt_mul (by wr_omega), Nat.mul_comm, ← hfac]; exact h2
    have hdiv_eq := ih (k + 1) (by wr_omega) l₂ hl2_len hl2_nd (rem₁ / (r - k)) (rem₂ / (r - k))
      hdiv1 hdiv2 hEq
    have h1_rec := Nat.div_add_mod rem₁ (r - k)
    have h2_rec := Nat.div_add_mod rem₂ (r - k)
    have hmul_div : (r - k) * (rem₁ / (r - k)) = (r - k) * (rem₂ / (r - k)) :=
      congrArg ((r - k) * ·) hdiv_eq
    dsimp only [q₁, q₂] at hq_eq
    wr_omega

theorem unrankPerm_injOn (r : ℕ) {i j : ℕ} (hi : i < Nat.factorial r) (hj : j < Nat.factorial r)
    (hEq : unrankPerm r i = unrankPerm r j) : i = j := by
  have hi' := fyRun_eq_fyLoop r i 0 (Nat.zero_le r)
  have hj' := fyRun_eq_fyLoop r j 0 (Nat.zero_le r)
  simp only [fyLoop] at hi' hj'
  exact fyRun_inj r 0 (List.range r) List.length_range List.nodup_range i j
    (by simpa using hi) (by simpa using hj) (hi'.trans (hEq.trans hj'.symm))

/-- Surjectivity of Fisher–Yates unranking: every permutation of `List.range r` is `unrankPerm r idx`
for a unique `idx < Nat.factorial r`. -/
theorem unrankPerm_surj {r : ℕ} {π : List ℕ} (hπ : π.Perm (List.range r)) :
    ∃ idx < Nat.factorial r, unrankPerm r idx = π := by
  -- Map `Fin (Nat.factorial r)` injectively into `Equiv.Perm (Fin r)` (both have card `r!`).
  let toPerm : ∀ l : List ℕ, l.Perm (List.range r) → Equiv.Perm (Fin r) := fun l hl =>
    have hlen : l.length = r := hl.length_eq.trans List.length_range
    have hnd : l.Nodup := hl.nodup_iff.mpr List.nodup_range
    let f : Fin r → Fin r := fun i =>
      ⟨l[i.1]'(by wr_omega), List.mem_range.mp (hl.subset (List.getElem_mem _))⟩
    have hf : Function.Injective f := fun a b h => by
      have hv : l[a.1]'(by wr_omega) = l[b.1]'(by wr_omega) := congrArg Fin.val h
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hv)
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  let F : Fin (Nat.factorial r) → Equiv.Perm (Fin r) :=
    fun i => toPerm (unrankPerm r i.1) (unrankPerm_perm r i.1)
  have hF_inj : Function.Injective F := by
    intro a b hEq
    have hlist : unrankPerm r a.1 = unrankPerm r b.1 := by
      have ha_len : (unrankPerm r a.1).length = r := (unrankPerm_perm r a.1).length_eq.trans List.length_range
      have hb_len : (unrankPerm r b.1).length = r := (unrankPerm_perm r b.1).length_eq.trans List.length_range
      apply List.ext_getElem (by wr_omega)
      intro k hk1 hk2
      have := congrArg (fun e : Equiv.Perm (Fin r) => (e ⟨k, by wr_omega⟩).1) hEq
      simpa [F, toPerm] using this
    exact Fin.ext (unrankPerm_injOn r a.2 b.2 hlist)
  have hcard : Fintype.card (Fin (Nat.factorial r)) = Fintype.card (Equiv.Perm (Fin r)) := by
    simp [Fintype.card_perm]
  have hF_surj : Function.Surjective F :=
    (Fintype.bijective_iff_injective_and_card F).mpr ⟨hF_inj, hcard⟩ |>.2
  obtain ⟨idx, hidx⟩ := hF_surj (toPerm π hπ)
  refine ⟨idx.1, idx.2, ?_⟩
  have ha_len : (unrankPerm r idx.1).length = r := (unrankPerm_perm r idx.1).length_eq.trans List.length_range
  have hb_len : π.length = r := hπ.length_eq.trans List.length_range
  apply List.ext_getElem (by wr_omega)
  intro k hk1 hk2
  have := congrArg (fun e : Equiv.Perm (Fin r) => (e ⟨k, by wr_omega⟩).1) hidx
  simpa [F, toPerm] using this

/-- The list of crooked boundary matchings emitted for `idx ∈ 0 .. k - 1`. -/
def crookedBankMatchingsPrefix (r k : ℕ) : List (List (ℕ × ℕ)) :=
  (List.range k).filterMap fun idx =>
    let π := unrankPerm r idx
    if π.getD 0 0 ≠ r - 1 ∧ π.getD (r - 1) 0 ≠ 0 then some (permToBankPairs r π) else none

/-- The complete list of crooked boundary matchings for order `r`. -/
def crookedBankMatchings (r : ℕ) : List (List (ℕ × ℕ)) :=
  crookedBankMatchingsPrefix r (Nat.factorial r)

theorem crookedBankMatchings_spec {r : ℕ} (pairs : List (ℕ × ℕ)) :
    pairs ∈ crookedBankMatchings r ↔ ∃ π, IsCrookedPermList r π ∧ pairs = permToBankPairs r π := by
  simp only [crookedBankMatchings, crookedBankMatchingsPrefix, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨idx, _, h⟩
    split_ifs at h with hc
    exact ⟨unrankPerm r idx, ⟨unrankPerm_perm r idx, hc.1, hc.2⟩, (Option.some.inj h).symm⟩
  · rintro ⟨π, hπ, rfl⟩
    obtain ⟨idx, hidx, hEq⟩ := unrankPerm_surj hπ.1
    refine ⟨idx, hidx, ?_⟩
    rw [hEq]
    split_ifs with hc
    · rfl
    · exact (hc ⟨hπ.2.1, hπ.2.2⟩).elim

theorem crookedBankMatchings_isPartialMatching {r : ℕ} :
    ∀ m ∈ crookedBankMatchings r, IsPartialMatching (2 * r) m := by
  intro m hm
  obtain ⟨π, hπ, rfl⟩ := (crookedBankMatchings_spec m).mp hm
  exact isPartialMatching_permToBankPairs hπ.1

theorem crookedBankMatchings_length_le (r : ℕ) :
    (crookedBankMatchings r).length ≤ Nat.factorial r := by
  simpa [crookedBankMatchings, crookedBankMatchingsPrefix] using
    (List.length_filterMap_le _ (List.range (Nat.factorial r))).trans (by simp)

theorem crookedBankMatchingsPrefix_length_le (r k : ℕ) :
    (crookedBankMatchingsPrefix r k).length ≤ k := by
  simpa [crookedBankMatchingsPrefix] using
    (List.length_filterMap_le _ (List.range k)).trans (by simp)

theorem encodeMatchings_crooked_length (r k : ℕ) :
    ((crookedBankMatchingsPrefix r k).flatMap encPairs).length =
      (crookedBankMatchingsPrefix r k).length * (1 + 2 * r) := by
  have haux : ∀ l : List (List (ℕ × ℕ)), (∀ m ∈ l, m.length = r) →
      (l.flatMap encPairs).length = l.length * (1 + 2 * r) := by
    intro l hl
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      rw [encPairs_length, hl hd (List.mem_cons_self ..),
        ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
      ring
  apply haux
  intro m hm
  simp only [crookedBankMatchingsPrefix, List.mem_filterMap] at hm
  obtain ⟨idx, _, h⟩ := hm
  split_ifs at h
  rw [← Option.some.inj h]; simp [permToBankPairs]

theorem encodeMatchings_crooked_total_le (r : ℕ) :
    (encodeMatchings (crookedBankMatchings r)).length ≤ 1 + Nat.factorial r * (1 + 2 * r) := by
  have hle : (crookedBankMatchings r).length * (1 + 2 * r) ≤ Nat.factorial r * (1 + 2 * r) :=
    Nat.mul_le_mul_right (1 + 2 * r) (crookedBankMatchings_length_le r)
  simp only [encodeMatchings, List.length_cons, crookedBankMatchings] at hle ⊢
  rw [encodeMatchings_crooked_length]
  wr_omega

/-- Word-RAM procedure computing `unrankPerm r idx` into `pPtr .. pPtr + r - 1` by Fisher–Yates
unranking. -/
wram_def unrankOnePerm (r, idx, pPtr) {
  for j in 0 .. r {
    mem[pPtr + j] := j
  }
  rem := idx
  for k in 0 .. r {
    d := r - k
    q := rem % d
    rem := rem / d
    t := mem[pPtr + k]
    v := mem[pPtr + k + q]
    mem[pPtr + k] := v
    mem[pPtr + k + q] := t
  }
  return pPtr
}

def unrankOnePermSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ) where
  pre := fun (r, idx, init) args =>
    ⨆ pPtr : ℕ,
      ⌜args = [r, idx, pPtr] ∧ init.length = r ∧ pPtr + r < 2 ^ w ∧ idx < 2 ^ w⌝ *
      Assn.list pPtr init
  post := fun (r, idx, _) args ret =>
    ⨆ pPtr : ℕ,
      ⌜args = [r, idx, pPtr] ∧ ret = pPtr⌝ *
      Assn.list pPtr (unrankPerm r idx)

def unrankOnePermCost (r : ℕ) : ℕ := 115 * r + 90

private def rangePrefix (init : List ℕ) (j : ℕ) : List ℕ :=
  List.range j ++ init.drop j

private theorem length_rangePrefix {init : List ℕ} {r j : ℕ} (hi : init.length = r) (hj : j ≤ r) :
    (rangePrefix init j).length = r := by
  simp [rangePrefix, hi]; wr_omega

private theorem rangePrefix_set_succ {init : List ℕ} {r j : ℕ} (hi : init.length = r) (hj : j < r) :
    (rangePrefix init j).set j j = rangePrefix init (j + 1) := by
  apply List.ext_getElem
  · rw [List.length_set, length_rangePrefix hi (by wr_omega), length_rangePrefix hi (by wr_omega)]
  · intro i h1 _
    have hir : i < r := by rw [List.length_set, length_rangePrefix hi (by wr_omega)] at h1; exact h1
    rw [List.getElem_set]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, rangePrefix]
      rw [List.getElem_append_left (by simp), List.getElem_range]
    · simp only [hji, ↓reduceIte, rangePrefix]
      by_cases hlt : i < j
      · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_range,
          List.getElem_append_left (by simp; wr_omega), List.getElem_range]
      · rw [List.getElem_append_right (by simp; wr_omega), List.getElem_drop,
          List.getElem_append_right (by simp; wr_omega), List.getElem_drop]
        congr 1; simp only [List.length_range]; wr_omega

theorem unrankOnePerm_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some unrankOnePerm) :
    Meets w p f ((unrankOnePermSpec w).withCost fun x _ => unrankOnePermCost x.1) := by
  sep_enter ⟨r, idx, init⟩ with hinit hpfit hidxfit
  have hr0 : init = rangePrefix init 0 := by simp [rangePrefix]
  sep_apply (congrArg (Assn.list pPtr) hr0)
  -- Loop 1: `pPtr[j] := j`
  sep_for (fun j =>
    ⟨[r, idx, pPtr, j, 0, 0, 0, 0, 0, 0],
      j ≤ r,
      20 * (r - j) + (80 * r + 50),
      [Assn.list pPtr (rangePrefix init j)]⟩)
  · have hlen := length_rangePrefix hinit (show j ≤ r by wr_omega)
    sep_run
    rw [rangePrefix_set_succ hinit hhi]
  · have hr_full : rangePrefix init r = List.range r := by
      simp [rangePrefix, List.drop_of_length_le (by wr_omega : init.length ≤ r)]
    rw [hr_full]
    sep_step -- rem := idx
    -- Loop 2: Fisher–Yates steps `k in 0 .. r`
    sep_for (fun k (st : ℕ × ℕ × ℕ × ℕ) =>
      let cur := fyLoop r idx k
      ⟨[r, idx, pPtr, r, cur.2, k, st.1, st.2.1, st.2.2.1, st.2.2.2],
        k ≤ r,
        65 * (r - k) + 25,
        [Assn.list pPtr cur.1]⟩)
      with ⟨d_old, q_old, t_old, v_old⟩
    · wr_set cur := fyLoop r idx k
      have hperm := fyLoop_perm r idx k (by wr_omega)
      have hlen : cur.1.length = r := hperm.length_eq.trans List.length_range
      have hq : cur.2 % (r - k) < r - k := Nat.mod_lt _ (by wr_omega)
      have hrem_le_all : ∀ m, (fyLoop r idx m).2 ≤ idx := fun m => by
        induction m with
        | zero => exact le_rfl
        | succ m ih => exact le_trans (Nat.div_le_self _ _) ih
      have hrem_le : cur.2 ≤ idx := hrem_le_all k
      have hd_pos : 0 < r - k := by wr_omega
      have hget1 : cur.1[k]'(by wr_omega) = cur.1.getD k 0 := (List.getD_eq_getElem _ _ _).symm
      have hget2 : cur.1[k + cur.2 % (r - k)]'(by wr_omega) = cur.1.getD (k + cur.2 % (r - k)) 0 :=
        (List.getD_eq_getElem _ _ _).symm
      sep_step -- d := r - k
      sep_step -- q := rem % d
      sep_step -- rem := rem / d
      sep_step -- t := mem[pPtr + k]
      sep_step -- v := mem[pPtr + k + q]
      sep_step -- mem[pPtr + k] := v
      sep_step -- mem[pPtr + k + q] := t
      all_goals (subst_vars; simp only [fyLoop, fyStep, cur, hget1, hget2])
    · sep_run
  · unfold unrankOnePermCost; simp only [Nat.sub_zero]; push_cast; wr_omega

/-- Word-RAM procedure checking whether the permutation `π` at `pPtr` (`length = r`) is crooked
(`π[0] ≠ r - 1 ∧ π[r - 1] ≠ 0`), and if so emitting `encPairs (permToBankPairs r π)` at `outPos`
and returning `outPos + 1 + 2 * r`, else returning `outPos`. -/
wram_def emitCrookedPerm (r, pPtr, outPos) {
  p0 := mem[pPtr + 0]
  pl := mem[pPtr + (r - 1)]
  if p0 == r - 1 {
    return outPos
  } else {
    if pl == 0 {
      return outPos
    } else {
      mem[outPos] := r
      for i in 0 .. r {
        v := mem[pPtr + i]
        mem[outPos + 1 + i + i] := i
        mem[outPos + 1 + i + i + 1] := r + v
      }
      return outPos + 1 + r + r
    }
  }
}

def emitCrookedPermSpec (w : ℕ) : Spec (ℕ × List ℕ × ℕ) where
  pre := fun (r, π, ro) args =>
    ⨆ (pPtr : ℕ) (outPos : ℕ),
      ⌜args = [r, pPtr, outPos] ∧ 1 ≤ r ∧ π.Perm (List.range r) ∧
        outPos + (1 + 2 * r) + ro < 2 ^ w⌝ *
      Assn.list pPtr π *
      Assn.tank outPos (1 + 2 * r + ro)
  post := fun (r, π, ro) args ret =>
    ⨆ (pPtr : ℕ) (outPos : ℕ),
      let em : List ℕ :=
        if π.getD 0 0 ≠ r - 1 ∧ π.getD (r - 1) 0 ≠ 0 then encPairs (permToBankPairs r π) else []
      ⌜args = [r, pPtr, outPos] ∧ ret = outPos + em.length⌝ *
      Assn.list pPtr π *
      Assn.list outPos em *
      Assn.tank (outPos + em.length) (1 + 2 * r - em.length + ro)

def emitCrookedPermCost (r : ℕ) : ℕ := 50 * r + 70

private def bankPairsPrefix (r : ℕ) (π : List ℕ) (i : ℕ) : List ℕ :=
  ((List.range i).flatMap fun k => [k, r + π.getD k 0]) ++ List.replicate (2 * r - 2 * i) 0

private theorem length_bankPairsPrefix {r i : ℕ} (π : List ℕ) (hi : i ≤ r) :
    (bankPairsPrefix r π i).length = 2 * r := by
  have h1 : ((List.range i).flatMap fun k => [k, r + π.getD k 0]).length = 2 * i := by
    induction i with
    | zero => simp
    | succ m ih => simp [List.range_succ, List.flatMap_append]; wr_omega
  simp [bankPairsPrefix]; wr_omega

private theorem bankPairsPrefix_set_two {r i : ℕ} (π : List ℕ) (hi : i < r) :
    ((bankPairsPrefix r π i).set (i + i) i).set (i + i + 1) (r + π.getD i 0) =
      bankPairsPrefix r π (i + 1) := by
  have h1 : ∀ m, ((List.range m).flatMap fun k => [k, r + π.getD k 0]).length = 2 * m := by
    intro m; induction m with
    | zero => simp
    | succ k ih => simp [List.range_succ, List.flatMap_append]; wr_omega
  have hlen := length_bankPairsPrefix π (show i ≤ r by wr_omega)
  have hlenS := length_bankPairsPrefix π (show i + 1 ≤ r by wr_omega)
  apply List.ext_getElem
  · simp [hlen, hlenS]
  · intro j hj1 _
    have hjr : j < 2 * r := by simp [hlen] at hj1; exact hj1
    have hsplit : bankPairsPrefix r π (i + 1) =
        ((List.range i).flatMap fun k => [k, r + π.getD k 0]) ++
        [i, r + π.getD i 0] ++ List.replicate (2 * r - 2 * (i + 1)) 0 := by
      simp [bankPairsPrefix, List.range_succ, List.flatMap_append, List.append_assoc]
    rw [List.getElem_set, List.getElem_set]
    by_cases hj2 : i + i + 1 = j
    · subst hj2
      simp only [↓reduceIte, hsplit, List.append_assoc]
      rw [List.getElem_append_right (by rw [h1]; wr_omega)]
      have hidx : i + i + 1 - ((List.range i).flatMap fun k => [k, r + π.getD k 0]).length = 1 := by
        rw [h1]; wr_omega
      simp only [hidx]; rfl
    · by_cases hj1' : i + i = j
      · subst hj1'
        simp only [hj2, ↓reduceIte, hsplit, List.append_assoc]
        rw [List.getElem_append_right (by rw [h1]; wr_omega)]
        have hidx : i + i - ((List.range i).flatMap fun k => [k, r + π.getD k 0]).length = 0 := by
          rw [h1]; wr_omega
        simp only [hidx]; rfl
      · simp only [hj2, hj1', ↓reduceIte]
        have hL : (bankPairsPrefix r π i)[j]'(by wr_omega) =
            (((List.range i).flatMap fun k => [k, r + π.getD k 0]) ++
              List.replicate (2 * r - 2 * i) 0)[j]'(by rw [List.length_append, h1, List.length_replicate]; wr_omega) := rfl
        have hR : (bankPairsPrefix r π (i + 1))[j]'(by wr_omega) =
            (((List.range i).flatMap fun k => [k, r + π.getD k 0]) ++
              ([i, r + π.getD i 0] ++ List.replicate (2 * r - 2 * (i + 1)) 0))[j]'(by
                rw [List.length_append, List.length_append, h1, List.length_cons, List.length_cons,
                  List.length_nil, List.length_replicate]; wr_omega) := by
          simp only [hsplit, List.append_assoc]
        rw [hL, hR]
        by_cases hlt : j < 2 * i
        · rw [List.getElem_append_left (by rw [h1]; wr_omega),
            List.getElem_append_left (by rw [h1]; wr_omega)]
        · rw [List.getElem_append_right (by rw [h1]; wr_omega),
            List.getElem_append_right (by rw [h1]; wr_omega),
            List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; rw [h1]; wr_omega)]
          simp

theorem emitCrookedPerm_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some emitCrookedPerm) :
    Meets w p f ((emitCrookedPermSpec w).withCost fun x _ => emitCrookedPermCost x.1) := by
  sep_enter ⟨r, π, ro⟩ with hr1 hπ hofit
  have hπlen : π.length = r := hπ.length_eq.trans List.length_range
  have hπlt : ∀ i < r, π.getD i 0 < r := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    exact List.mem_range.mp (hπ.subset (List.getElem_mem _))
  have hget0 : π[0]'(by wr_omega) = π.getD 0 0 := (List.getD_eq_getElem _ _ _).symm
  have hgetl : π[r - 1]'(by wr_omega) = π.getD (r - 1) 0 := (List.getD_eq_getElem _ _ _).symm
  sep_step -- p0 := mem[pPtr + 0]
  sep_step -- pl := mem[pPtr + (r - 1)]
  subst hpl
  sep_step -- if p0 == r - 1
  · have hnot : ¬ (π.getD 0 0 ≠ r - 1 ∧ π.getD (r - 1) 0 ≠ 0) := by
      have h0 : π[0]'(by wr_omega) = r - 1 := by simpa using hcond
      rw [hget0] at h0; exact fun h => h.1 h0
    have hem : (if π.getD 0 0 ≠ r - 1 ∧ π.getD (r - 1) 0 ≠ 0 then
        encPairs (permToBankPairs r π) else []) = [] :=
      ite_eq_right_iff.mpr fun h => (hnot h).elim
    sep_step -- return outPos
    · rw [hem]; simp only [List.length_nil, Nat.add_zero, Nat.sub_zero, Assn.list_nil, one_mul]
      sep_entail
      unfold emitCrookedPermCost; push_cast; wr_omega
    · rw [hem]; simp
  · sep_step -- if pl == 0
    · have hnot : ¬ (π.getD 0 0 ≠ r - 1 ∧ π.getD (r - 1) 0 ≠ 0) := by
        have hl : π[r - 1]'(by wr_omega) = 0 := by
          have hsub : pPtr + (r - 1) - pPtr = r - 1 := by wr_omega
          simpa [hsub] using hcond_1
        rw [hgetl] at hl; exact fun h => h.2 hl
      have hem : (if π.getD 0 0 ≠ r - 1 ∧ π.getD (r - 1) 0 ≠ 0 then
          encPairs (permToBankPairs r π) else []) = [] :=
        ite_eq_right_iff.mpr fun h => (hnot h).elim
      sep_step -- return outPos
      · rw [hem]; simp only [List.length_nil, Nat.add_zero, Nat.sub_zero, Assn.list_nil, one_mul]
        sep_entail
        unfold emitCrookedPermCost; push_cast; wr_omega
      · rw [hem]; simp
    · have hcr : π.getD 0 0 ≠ r - 1 ∧ π.getD (r - 1) 0 ≠ 0 := by
        have h0 : π[0]'(by wr_omega) ≠ r - 1 := by simpa using hcond
        have hl : π[r - 1]'(by wr_omega) ≠ 0 := by
          have hsub : pPtr + (r - 1) - pPtr = r - 1 := by wr_omega
          simpa [hsub] using hcond_1
        rw [hget0] at h0; rw [hgetl] at hl; exact ⟨h0, hl⟩
      have hem : (if π.getD 0 0 ≠ r - 1 ∧ π.getD (r - 1) 0 ≠ 0 then
          encPairs (permToBankPairs r π) else []) = encPairs (permToBankPairs r π) :=
        ite_eq_left_iff.mpr fun h => (h hcr).elim
      sep_apply Assn.tank_take outPos (1 + 2 * r) ro
      sep_apply (show Assn.list outPos (List.replicate (1 + 2 * r) 0) =
          (outPos ↦ 0) * Assn.list (outPos + 1) (bankPairsPrefix r π 0) by
        simp [bankPairsPrefix, Nat.add_comm 1 (2 * r), List.replicate_succ, Assn.list_cons])
      sep_step -- mem[outPos] := r
      sep_for (fun i (v_old : ℕ) =>
        ⟨[r, pPtr, outPos, π[pPtr + 0 - pPtr]'(by wr_omega), π[pPtr + (r - 1) - pPtr]'(by wr_omega), i, v_old],
          i ≤ r,
          35 * (r - i) + 25,
          [Assn.list pPtr π, outPos ↦ r,
           Assn.list (outPos + 1) (bankPairsPrefix r π i),
           Assn.tank (outPos + (1 + 2 * r)) ro]⟩)
        with v_old
      · have hlen := length_bankPairsPrefix π (show i ≤ r by wr_omega)
        have hgi : π[i]'(by wr_omega) = π.getD i 0 := (List.getD_eq_getElem _ _ _).symm
        have hpi_lt : π.getD i 0 < r := hπlt i hhi
        sep_step -- v := mem[pPtr + i]
        sep_run
        simp only [hgi]
        rw [bankPairsPrefix_set_two π hhi]
      · have hfull : (outPos ↦ r) * Assn.list (outPos + 1) (bankPairsPrefix r π r) =
            Assn.list outPos (encPairs (permToBankPairs r π)) := by
          have h1 : bankPairsPrefix r π r = (permToBankPairs r π).flatMap fun p => [p.1, p.2] := by
            simp [bankPairsPrefix, permToBankPairs, List.flatMap_map]
          have hlen_p : (permToBankPairs r π).length = r := by simp [permToBankPairs]
          rw [h1, encPairs, hlen_p, Assn.list_cons]
        sep_apply hfull
        have hel : (encPairs (permToBankPairs r π)).length = 1 + 2 * r := by
          rw [encPairs_length]; simp [permToBankPairs]
        sep_step -- return outPos + 1 + r + r
        · rw [hem]
        · rw [hem, hel]; simp only [Nat.sub_self, Nat.zero_add]; sep_entail
        · rw [hem, hel]; wr_omega
      · unfold emitCrookedPermCost; push_cast; wr_omega

/-- Word-RAM procedure generating `encodeMatchings (crookedBankMatchings r)` at `hp + r` (using
`hp .. hp + r - 1` as scratch for Fisher–Yates unranking) and returning the end pointer
`hp + r + (encodeMatchings (crookedBankMatchings r)).length`. Takes `r` at run time! -/
wram_def genCrookedMatchings (unrankP emitP : ℕ) (r, hp) {
  fact := 1
  for j in 1 .. r + 1 {
    fact := fact * j
  }
  outPos := hp + r + 1
  cnt := 0
  step := 1 + r + r
  for idx in 0 .. fact {
    x := unrankP(r, idx, hp)
    nextPos := emitP(r, hp, outPos)
    cnt := cnt + (nextPos - outPos) / step
    outPos := nextPos
  }
  mem[hp + r] := cnt
  return outPos
}

def genCrookedSpace (r : ℕ) : ℕ := r + 1 + Nat.factorial r * (1 + 2 * r)

def genCrookedMatchingsSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (r, ro) args =>
    ⨆ hp : ℕ,
      ⌜args = [r, hp] ∧ 1 ≤ r ∧ hp + genCrookedSpace r + ro < 2 ^ w⌝ *
      Assn.tank hp (genCrookedSpace r + ro)
  post := fun (r, ro) args ret =>
    ⨆ hp : ℕ,
      let ms := crookedBankMatchings r
      ⌜args = [r, hp] ∧ ret = hp + r + (encodeMatchings ms).length ∧
        (encodeMatchings ms).length ≤ 1 + Nat.factorial r * (1 + 2 * r)⌝ *
      Assn.block hp r *
      Assn.list (hp + r) (encodeMatchings ms) *
      Assn.tank (hp + r + (encodeMatchings ms).length)
        (genCrookedSpace r - r - (encodeMatchings ms).length + ro)

def genCrookedMatchingsCost (r : ℕ) : ℕ :=
  Nat.factorial r * (180 * r + 240) + 45 * r + 160

private theorem fact_le_genCrookedSpace (r : ℕ) : Nat.factorial r ≤ genCrookedSpace r := by
  unfold genCrookedSpace
  have : Nat.factorial r * 1 ≤ Nat.factorial r * (1 + 2 * r) := Nat.mul_le_mul_left _ (by wr_omega)
  wr_omega

private theorem genCrooked_step_prefix (r idx : ℕ) :
    let π := unrankPerm r idx
    let c := π.getD 0 0 ≠ r - 1 ∧ π.getD (r - 1) 0 ≠ 0
    crookedBankMatchingsPrefix r (idx + 1) =
      if c then crookedBankMatchingsPrefix r idx ++ [permToBankPairs r π]
      else crookedBankMatchingsPrefix r idx := by
  dsimp only
  simp only [crookedBankMatchingsPrefix, List.range_succ, List.filterMap_append,
    List.filterMap_cons, List.filterMap_nil]
  split_ifs <;> simp

theorem genCrookedMatchings_meets {w : ℕ} {p : Program} {f unrankP emitP : ℕ} (hw : 1 < 2 ^ w)
    (hproc : p.procs[f]? = some (genCrookedMatchings unrankP emitP))
    (hunr : Meets w p unrankP ((unrankOnePermSpec w).withCost fun x _ => unrankOnePermCost x.1))
    (hemit : Meets w p emitP ((emitCrookedPermSpec w).withCost fun x _ => emitCrookedPermCost x.1)) :
    Meets w p f ((genCrookedMatchingsSpec w).withCost fun x _ => genCrookedMatchingsCost x.1) := by
  sep_enter ⟨r, ro⟩ with hr1 hfit
  have hfac_lt : Nat.factorial r < 2 ^ w := lt_of_le_of_lt (fact_le_genCrookedSpace r) (by wr_omega)
  have hr1_lt : r + 1 < 2 ^ w := by
    have : r + 1 ≤ genCrookedSpace r := by unfold genCrookedSpace; wr_omega
    wr_omega
  sep_step -- fact := 1
  -- Loop 1: compute `fact = r!` for `j in 1 .. r + 1`.
  sep_for (fun j =>
    ⟨[r, hp, Nat.factorial (j - 1), j, 0, 0, 0, 0, 0, 0],
      1 ≤ j ∧ j ≤ r + 1,
      20 * (r + 1 - j) + (Nat.factorial r * (180 * r + 240) + 70),
      [Assn.tank hp (genCrookedSpace r + ro)]⟩)
  · have hfac_mono : Nat.factorial j ≤ Nat.factorial r := Nat.factorial_le (by wr_omega)
    have hmul_eq : Nat.factorial (j - 1) * j = Nat.factorial j := by
      have : j = (j - 1) + 1 := by wr_omega
      conv_rhs => rw [this, Nat.factorial_succ]
      rw [Nat.mul_comm]; congr 1
    sep_run
  · simp only [Nat.add_sub_cancel]
    have hpr_fit : hp + r < 2 ^ w := by unfold genCrookedSpace at hfit; wr_omega
    have hpr1_fit : hp + r + 1 < 2 ^ w := by unfold genCrookedSpace at hfit; wr_omega
    have h1rr_fit : 1 + r + r < 2 ^ w := by
      unfold genCrookedSpace at hfit
      have : 1 * (1 + 2 * r) ≤ Nat.factorial r * (1 + 2 * r) :=
        Nat.mul_le_mul_right _ (Nat.factorial_pos r)
      wr_omega
    sep_step -- outPos := hp + r + 1
    sep_step -- cnt := 0
    sep_step -- step := 1 + r + r
    -- Split `Assn.tank hp (genCrookedSpace r + ro)` into `hp .. hp+r-1` (perm buffer),
    -- `hp + r` (count cell), and output tank `hp + r + 1`.
    have hgs_eq : genCrookedSpace r + ro = r + (1 + (Nat.factorial r * (1 + 2 * r) + ro)) := by
      unfold genCrookedSpace; wr_omega
    sep_apply (congrArg (Assn.tank hp) hgs_eq)
    sep_apply Assn.tank_take hp r (1 + (Nat.factorial r * (1 + 2 * r) + ro))
    sep_apply Assn.tank_take (hp + r) 1 (Nat.factorial r * (1 + 2 * r) + ro)
    sep_apply (show Assn.list (hp + r) (List.replicate 1 0) = (hp + r ↦ 0) by simp)
    have hsp0 : Assn.tank (hp + r + 1) (Nat.factorial r * (1 + 2 * r) + ro) =
        Assn.list (hp + r + 1) ((crookedBankMatchingsPrefix r 0).flatMap encPairs) *
        Assn.tank (hp + r + 1 + ((crookedBankMatchingsPrefix r 0).flatMap encPairs).length)
          (Nat.factorial r * (1 + 2 * r) - ((crookedBankMatchingsPrefix r 0).flatMap encPairs).length + ro) := by
      simp [crookedBankMatchingsPrefix]
    sep_apply hsp0
    -- empty prefix has length zero
    have hlen0 : ((crookedBankMatchingsPrefix r 0).flatMap encPairs).length = 0 := by
      simp [crookedBankMatchingsPrefix]
    -- Loop 2: enumerate `idx in 0 .. r!`
    sep_for (fun idx (st : List ℕ × ℕ × ℕ) =>
      let ms := crookedBankMatchingsPrefix r idx
      let enc := ms.flatMap encPairs
      ⟨[r, hp, Nat.factorial r, r + 1, hp + r + 1 + enc.length, ms.length, 1 + r + r,
        idx, st.2.1, st.2.2],
        idx ≤ Nat.factorial r ∧ st.1.length = r,
        (180 * r + 230) * (Nat.factorial r - idx) + 30,
        [Assn.list hp st.1,
         hp + r ↦ 0,
         Assn.list (hp + r + 1) enc,
         Assn.tank (hp + r + 1 + enc.length) (Nat.factorial r * (1 + 2 * r) - enc.length + ro)]⟩)
      with ⟨permBuf, x_old, next_old⟩
    · wr_set ms := crookedBankMatchingsPrefix r idx
      wr_set enc := ms.flatMap encPairs
      have hms_le : ms.length ≤ idx := crookedBankMatchingsPrefix_length_le r idx
      have henc_eq : enc.length = ms.length * (1 + 2 * r) := encodeMatchings_crooked_length r idx
      have hmul_le : (idx + 1) * (1 + 2 * r) ≤ Nat.factorial r * (1 + 2 * r) :=
        Nat.mul_le_mul_right _ (by wr_omega)
      have hms_mul_le : ms.length * (1 + 2 * r) ≤ idx * (1 + 2 * r) :=
        Nat.mul_le_mul_right _ hms_le
      rw [Nat.succ_mul] at hmul_le
      have htank_sp : Nat.factorial r * (1 + 2 * r) - enc.length + ro =
          (1 + 2 * r) + (Nat.factorial r * (1 + 2 * r) - enc.length - (1 + 2 * r) + ro) := by wr_omega
      sep_apply (congrArg (Assn.tank (hp + r + 1 + enc.length)) htank_sp)
      have hp_r_fit : hp + r < 2 ^ w := by unfold genCrookedSpace at hfit; wr_omega
      sep_step from (r, idx, permBuf) -- x := unrankP(r, idx, hp)
      wr_set π := unrankPerm r idx
      have hπ_perm : π.Perm (List.range r) := unrankPerm_perm r idx
      have hπ_len : π.length = r := hπ_perm.length_eq.trans List.length_range
      have hout_fit : hp + r + 1 + enc.length + (1 + 2 * r) +
          (Nat.factorial r * (1 + 2 * r) - enc.length - (1 + 2 * r) + ro) < 2 ^ w := by
        unfold genCrookedSpace at hfit; wr_omega
      sep_step from (r, π, Nat.factorial r * (1 + 2 * r) - enc.length - (1 + 2 * r) + ro)
      subst hnextPos
      wr_set em := if π.getD 0 0 ≠ r - 1 ∧ π.getD (r - 1) 0 ≠ 0 then encPairs (permToBankPairs r π) else []
      have hmsS := genCrooked_step_prefix r idx
      have hstep_pos : 0 < 1 + r + r := by wr_omega
      have hcomb_enc : Assn.list (hp + r + 1) enc * Assn.list (hp + r + 1 + enc.length) em =
          Assn.list (hp + r + 1) ((crookedBankMatchingsPrefix r (idx + 1)).flatMap encPairs) := by
        rw [← Assn.list_append]
        congr 1
        dsimp only [enc, ms, em, π]
        rw [hmsS]
        split_ifs <;> simp
      have hlen_S : ((crookedBankMatchingsPrefix r (idx + 1)).flatMap encPairs).length =
          enc.length + em.length := by
        dsimp only [enc, ms, em, π]
        rw [hmsS]
        split_ifs <;> simp
      have hcnt_S : ms.length + em.length / (1 + r + r) = (crookedBankMatchingsPrefix r (idx + 1)).length := by
        dsimp only [ms, em, π]
        rw [hmsS]
        split_ifs
        · have hel : (encPairs (permToBankPairs r (unrankPerm r idx))).length = 1 + r + r := by
            rw [encPairs_length]; simp [permToBankPairs]; wr_omega
          rw [hel, Nat.div_self hstep_pos]; simp
        · simp
      have hem_le : em.length ≤ 1 + 2 * r := by
        dsimp only [em]; split_ifs
        · rw [encPairs_length]; simp [permToBankPairs]
        · simp
      have htank_next : Assn.tank (hp + r + 1 + enc.length + em.length)
            (1 + 2 * r - em.length + (Nat.factorial r * (1 + 2 * r) - enc.length - (1 + 2 * r) + ro)) =
          Assn.tank (hp + r + 1 + ((crookedBankMatchingsPrefix r (idx + 1)).flatMap encPairs).length)
            (Nat.factorial r * (1 + 2 * r) - ((crookedBankMatchingsPrefix r (idx + 1)).flatMap encPairs).length + ro) := by
        congr 1 <;> wr_omega
      sep_apply hcomb_enc
      sep_apply htank_next
      have hcnt_fit : ms.length +
          (hp + r + 1 + enc.length + em.length - (hp + r + 1 + enc.length)) / (1 + r + r) < 2 ^ w := by
        rw [Nat.add_sub_cancel_left, hcnt_S]
        have := crookedBankMatchingsPrefix_length_le r (idx + 1)
        wr_omega
      sep_step -- cnt := cnt + (nextPos - outPos) / step
      subst hcnt
      sep_step -- outPos := nextPos
      have hlin : (180 * (r : ℤ) + 230) * ((Nat.factorial r : ℤ) - (idx : ℤ)) -
          (180 * (r : ℤ) + 230) * ((Nat.factorial r : ℤ) - ((idx : ℤ) + 1)) =
          180 * (r : ℤ) + 230 := by ring
      unfold unrankOnePermCost emitCrookedPermCost
      push_cast at hlin ⊢
      wr_linarith
    · sep_step -- mem[hp + r] := cnt
      have hbuf_len : permBuf.length = r := by assumption
      sep_apply Assn.list_le_block (a := hp) hbuf_len
      have hms_comb : (hp + r ↦ (crookedBankMatchingsPrefix r (Nat.factorial r)).length) *
          Assn.list (hp + r + 1) ((crookedBankMatchingsPrefix r (Nat.factorial r)).flatMap encPairs) =
          Assn.list (hp + r) (encodeMatchings (crookedBankMatchings r)) := by
        simp [encodeMatchings, crookedBankMatchings, Assn.list_cons]
      sep_apply hms_comb
      sep_run
      · rw [show hp + r + 1 + ((crookedBankMatchingsPrefix r (Nat.factorial r)).flatMap encPairs).length =
            hp + r + (encodeMatchings (crookedBankMatchings r)).length by
          simp [encodeMatchings, crookedBankMatchings]; wr_omega,
          show Nat.factorial r * (1 + 2 * r) - ((crookedBankMatchingsPrefix r (Nat.factorial r)).flatMap encPairs).length =
            genCrookedSpace r - r - (encodeMatchings (crookedBankMatchings r)).length by
          simp [genCrookedSpace, encodeMatchings, crookedBankMatchings]; wr_omega]
        sep_entail
      · simp [encodeMatchings, crookedBankMatchings]; wr_omega
      · exact encodeMatchings_crooked_total_le r
  · unfold genCrookedMatchingsCost; simp only [Nat.add_sub_cancel]; push_cast; wr_omega

/-! ## 6. Lemma 10.4 Word-RAM program, `AlmostLinear` time bound, and contract -/

/-- Exact row-table encoding length for `crookedBankMatchings r` (each matching is a perfect
matching of `r` pairs on `2 * r` society vertices, so every concrete row has exact encoding length
`3 + 3 * r`). -/
def crookedRowsLen (r : ℕ) : ℕ :=
  (encodeConcreteRows ((crookedBankMatchings r).map (matchingConcreteRow (2 * r)))).length

theorem crookedRowsLen_le (r : ℕ) :
    crookedRowsLen r ≤ 1 + Nat.factorial r * (4 * r + 3) := by
  have h := encodeConcreteRows_matching_length_le (crookedBankMatchings_isPartialMatching (r := r))
  have hlen := crookedBankMatchings_length_le r
  have hmul : (crookedBankMatchings r).length * (2 * (2 * r) + 3) ≤ Nat.factorial r * (4 * r + 3) :=
    Nat.mul_le_mul hlen (by wr_omega)
  unfold crookedRowsLen; wr_omega

/-- Computable upper bound for `crookedRowsLen r` used in the `AlmostLinear` bound of Lemma 10.4. -/
def crookedRowsCap (r : ℕ) : ℕ := 1 + Nat.factorial r * (4 * r + 3)

/-- Top-level Word-RAM procedure of **Lemma 10.4** (`lem:root-crooked`):
takes `r ≥ 4` at run time (one program for all `r`), generates the crooked boundary matchings on
`2 * r` society vertices (`genP`), runs `cropTest` (`cropTestP`), copies the 2-word output header
`(outPtr, outLen)` to `(hp, hp + 1)`, and returns the new heap top `v`. -/
wram_def lemma104Main (genP cropTestP : ℕ)
    (r, gPtr, eMaskPtr, rayPtr, rayLen, delPtr, xPtr, hp) {
  msPtr := hp + 2 + r
  ctHp := genP(r, hp + 2)
  ctEnd := cropTestP(gPtr, eMaskPtr, rayPtr, rayLen, delPtr, xPtr, r + r, msPtr, ctHp)
  outPtr := mem[ctHp]
  outLen := mem[ctHp + 1]
  mem[hp] := outPtr
  mem[hp + 1] := outLen
  return ctEnd
}

/-- Computable time and space budget of `lemma104Main` as a function of order `r` and input size
`s = S.size + rayEdges.length`. -/
def lemma104Budget (T_RM : ℕ × ℕ → ℕ → ℕ) (r s : ℕ) : ℕ :=
  2 + genCrookedSpace r + genCrookedMatchingsCost r +
  cropTestBudget T_RM (2 * r) (Nat.factorial r) (crookedRowsCap r) s + 160

/-- `lemma104Budget T_RM` is `AlmostLinear` whenever `T_RM` is `AlmostLinear`. -/
theorem almostLinear_lemma104Budget {T_RM : ℕ × ℕ → ℕ → ℕ} (hT : AlmostLinear T_RM) :
    AlmostLinear (lemma104Budget T_RM) := by
  have cadd : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable (fun r => f r + g r) :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have cmul : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable (fun r => f r * g r) :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have hfac : Computable Nat.factorial := computable_factorial
  have h2r : Computable (fun r : ℕ => 2 * r) := cmul (Computable.const 2) Computable.id
  have h1 : Computable (fun r : ℕ => 2 + genCrookedSpace r + genCrookedMatchingsCost r + 160) := by
    unfold genCrookedSpace genCrookedMatchingsCost
    exact cadd
      (cadd
        (cadd (Computable.const 2)
          (cadd (cadd Computable.id (Computable.const 1))
            (cmul hfac (cadd (Computable.const 1) h2r))))
        (cadd
          (cadd
            (cmul hfac (cadd (cmul (Computable.const 180) Computable.id) (Computable.const 240)))
            (cmul (Computable.const 45) Computable.id))
          (Computable.const 160)))
      (Computable.const 160)
  have hcap : Computable crookedRowsCap := by
    unfold crookedRowsCap
    exact cadd (Computable.const 1)
      (cmul hfac (cadd (cmul (Computable.const 4) Computable.id) (Computable.const 3)))
  have hRM_max : AlmostLinear (maxBudget T_RM) := almostLinear_maxBudget hT
  have hRM_param : AlmostLinear (fun r s => maxBudget T_RM (2 * r, 0) s) :=
    hRM_max.comp_param (Computable.pair h2r (Computable.const 0))
  have hRM_shift : AlmostLinear (fun r s => maxBudget T_RM (2 * r, 0) (s + crookedRowsCap r)) := by
    have h := hRM_param.comp_size_linear (Computable.const 1) hcap
    exact AlmostLinear.of_le (fun r s => by simp) h
  -- Linear part of `cropTestBudget` in `s`, with computable coefficients in `r`.
  let linA : ℕ → ℕ := fun r =>
    4 + 200 + (2 * r) * 12 + (2 * r) * 2 + (2 * r) * 610 + 91 * (2 * r) * 2
  let linB : ℕ → ℕ := fun r =>
    116 + (2 * r + crookedRowsCap r) +
    encodeMatchingRowsCost (2 * r) (Nat.factorial r) +
    (2 * r) * 3 + (1 + (2 * r) * 3) + ((2 * r) * 700 + 300) + 160 +
    (1 + (2 * r) * 3) + (90 * (1 + (2 * r) * 3) + 90) + 160
  have hlinA : Computable linA := by
    dsimp only [linA]
    exact cadd
      (cadd
        (cadd
          (cadd
            (cadd (Computable.const 4) (Computable.const 200))
            (cmul h2r (Computable.const 12)))
          (cmul h2r (Computable.const 2)))
        (cmul h2r (Computable.const 610)))
      (cmul (cmul (Computable.const 91) h2r) (Computable.const 2))
  have hlinB : Computable linB := by
    dsimp only [linB]
    have henc : Computable (fun r : ℕ => encodeMatchingRowsCost (2 * r) (Nat.factorial r)) := by
      unfold encodeMatchingRowsCost
      exact cadd
        (cadd (cmul (Computable.const 35) h2r)
          (cmul (cadd (cmul (Computable.const 130) h2r) (Computable.const 220)) hfac))
        (Computable.const 150)
    have h1p6r : Computable (fun r : ℕ => 1 + (2 * r) * 3) :=
      cadd (Computable.const 1) (cmul h2r (Computable.const 3))
    exact cadd
      (cadd
        (cadd
          (cadd
            (cadd
              (cadd
                (cadd
                  (cadd
                    (cadd (Computable.const 116) (cadd h2r hcap))
                    henc)
                  (cmul h2r (Computable.const 3)))
                h1p6r)
              (cadd (cmul h2r (Computable.const 700)) (Computable.const 300)))
            (Computable.const 160))
          h1p6r)
        (cadd (cmul (Computable.const 90) h1p6r) (Computable.const 90)))
      (Computable.const 160)
  have hlin : AlmostLinear (fun r s => linA r * s + linB r) := AlmostLinear.linear hlinA hlinB
  have hconst : AlmostLinear (fun r _ => 2 + genCrookedSpace r + genCrookedMatchingsCost r + 160) :=
    AlmostLinear.of_computable_const h1
  refine AlmostLinear.of_le (fun r s => ?_) (hconst.add (hRM_shift.add hlin))
  dsimp only [lemma104Budget, cropTestBudget, pairsBudget, buildCropGraphCost, trimWorkSpace,
    trimOutSpace, trimWitnessToPathsCost, remapTxEdgesCost, linA, linB]
  have hring : (4 + 200 + 2 * r * 12 + 2 * r * 2 + 2 * r * 610 + 91 * (2 * r) * 2) * s +
      (116 + (2 * r + crookedRowsCap r) +
        encodeMatchingRowsCost (2 * r) (Nat.factorial r) +
        2 * r * 3 + (1 + 2 * r * 3) + (2 * r * 700 + 300) + 160 +
        (1 + 2 * r * 3) + (90 * (1 + 2 * r * 3) + 90) + 160) =
      2 + (2 + 4 * s) + (155 * s + 45 * s + 110) +
      (2 + (2 * r + crookedRowsCap r) + encodeMatchingRowsCost (2 * r) (Nat.factorial r) +
        2 * r * (6 * (s + s) + 3) + (1 + 2 * r * (2 * s + 3)) +
        (2 * r * (210 * s + 400 * s + 700) + 300) + 160) +
      (1 + 2 * r * (2 * s + 3)) + (90 * (1 + 2 * r * (2 * s + 3)) + 90) + 160 := by ring
  wr_omega

/-- Word-RAM specification of **Lemma 10.4** (`lemma104Main`): takes `r ≥ 4` and the restriction
inputs `(G, eMask, rayEdges, delV, X)` at run time, with direct `2 ^ w` preconditions and
`AlmostLinear` budget `lemma104Budget T_RM r (G.size + rayEdges.length)`. -/
def lemma104Spec (w : ℕ) (T_RM : ℕ × ℕ → ℕ → ℕ) :
    Spec (ℕ × Graph × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (r, G, eMask, rayEdges, delV, X, rem) args =>
    ⨆ (gPtr : ℕ) (eMaskPtr : ℕ) (rayPtr : ℕ) (delPtr : ℕ) (xPtr : ℕ) (hp : ℕ),
      let bud := lemma104Budget T_RM r (G.size + rayEdges.length)
      ⌜args = [r, gPtr, eMaskPtr, rayPtr, rayEdges.length, delPtr, xPtr, hp] ∧
        4 ≤ r ∧ X.length = 2 * r ∧
        G.IsValid ∧ eMask.length = G.m ∧ delV.length = G.n ∧
        X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
        6 * (G.n + G.m) + 3 < 2 ^ w ∧
        gPtr + G.encode.length < 2 ^ w ∧
        xPtr + X.length < 2 ^ w ∧
        hp + bud + rem < 2 ^ w⌝ *
      Assn.list gPtr G.encode * Assn.list eMaskPtr eMask * Assn.list rayPtr rayEdges *
      Assn.list delPtr delV * Assn.list xPtr X *
      Assn.free hp (bud + rem) * $ (bud : ℤ)
  post := fun (r, G, eMask, rayEdges, delV, X, rem) args v =>
    ⨆ (gPtr : ℕ) (eMaskPtr : ℕ) (rayPtr : ℕ) (delPtr : ℕ) (xPtr : ℕ) (hp : ℕ)
      (outPtr : ℕ) (res : Option Transaction),
      let bud := lemma104Budget T_RM r (G.size + rayEdges.length)
      ⌜args = [r, gPtr, eMaskPtr, rayPtr, rayEdges.length, delPtr, xPtr, hp] ∧
        hp + 2 ≤ outPtr ∧ outPtr + (allowedPairsWords res).length ≤ v ∧
        v ≤ hp + bud ∧
        CropTestResult G eMask rayEdges delV X (crookedBankMatchings r) res⌝ *
      Assn.list gPtr G.encode * Assn.list eMaskPtr eMask * Assn.list rayPtr rayEdges *
      Assn.list delPtr delV * Assn.list xPtr X *
      (hp ↦ outPtr) * (hp + 1 ↦ (allowedPairsWords res).length) *
      Assn.block (hp + 2) (outPtr - (hp + 2)) *
      Assn.list outPtr (allowedPairsWords res) *
      Assn.block (outPtr + (allowedPairsWords res).length)
        (v - (outPtr + (allowedPairsWords res).length)) *
      Assn.free v rem

/-- `lemma104Main` meets `lemma104Spec` in deterministic `AlmostLinear` time/space
`lemma104Budget T_RM r (G.size + rayEdges.length)`. -/
theorem lemma104Main_meets {w : ℕ} {p : Program} {f genP cropTestP : ℕ}
    {T_RM : ℕ × ℕ → ℕ → ℕ}
    (hproc : p.procs[f]? = some (lemma104Main genP cropTestP))
    (hgen : Meets w p genP ((genCrookedMatchingsSpec w).withCost fun x _ => genCrookedMatchingsCost x.1))
    (hct : Meets w p cropTestP (cropTestSpec w T_RM)) :
    Meets w p f (lemma104Spec w T_RM) := by
  sep_enter ⟨r, G, eMask, rayEdges, delV, X, rem⟩ with
    hr4 hXlen hG heMask hdelV hXnd hXlt hstepfit hgfit hxfit hhpfit
  wr_set s := G.size + rayEdges.length
  wr_set ms := crookedBankMatchings r
  wr_set bud := lemma104Budget T_RM r s
  have hrl_eq : (encodeConcreteRows (ms.map (matchingConcreteRow X.length))).length = crookedRowsLen r := by
    rw [hXlen]; rfl
  wr_set ctBud := cropTestBudget T_RM X.length ms.length (encodeConcreteRows (ms.map (matchingConcreteRow X.length))).length s
  have hctBud_le : ctBud ≤ cropTestBudget T_RM (2 * r) (Nat.factorial r) (crookedRowsCap r) s := by
    unfold ctBud
    rw [hrl_eq]
    unfold cropTestBudget pairsBudget encodeMatchingRowsCost
    rw [hXlen]
    dsimp only [ms]
    have hmsl := crookedBankMatchings_length_le r
    have hrl_cap : crookedRowsLen r ≤ crookedRowsCap r := crookedRowsLen_le r
    have hrm := maxBudget_mono (T := T_RM) (p := (2 * r, 0)) (show s + crookedRowsLen r ≤ s + crookedRowsCap r by wr_omega)
    have hmul := Nat.mul_le_mul_left (130 * (2 * r) + 220) hmsl
    wr_omega
  -- Split `Assn.free hp (bud + rem)` into header (2) + `genCrookedSpace r` + `(rem1 + rem)`.
  wr_set rem1 := bud - 2 - genCrookedSpace r
  have hbud_sp1 : bud + rem = 2 + (genCrookedSpace r + (rem1 + rem)) := by
    dsimp only [rem1, bud, lemma104Budget]; wr_omega
  sep_apply (congrArg (Assn.free hp) hbud_sp1)
  sep_apply free_split hp 2 (genCrookedSpace r + (rem1 + rem))
  sep_apply free_split (hp + 2) (genCrookedSpace r) (rem1 + rem)
  have hhdr : Assn.free hp 2 = (hp ↦ 0) * (hp + 1 ↦ 0) := by
    simp [Assn.free, Assn.list_cons, Assn.list_nil]
  sep_apply hhdr
  have hmsPtr_fit : hp + 2 + r < 2 ^ w := by
    dsimp only [bud, lemma104Budget, genCrookedSpace] at hhpfit; wr_omega
  sep_step -- msPtr := hp + 2 + r
  -- Call `ctHp := genP(r, hp + 2)` with `ro = 0`.
  have hgen_free : Assn.free (hp + 2) (genCrookedSpace r) =
      Assn.tank (hp + 2) (genCrookedSpace r + 0) * $ (-(genCrookedSpace r : ℤ)) := by
    rw [Nat.add_zero]; exact free_eq_tank_debt (hp + 2) (genCrookedSpace r)
  sep_apply hgen_free
  have hgen_fit : hp + 2 + genCrookedSpace r + 0 < 2 ^ w := by
    dsimp only [bud, lemma104Budget] at hhpfit; wr_omega
  sep_step from (r, 0) -- ctHp := genP(r, hp + 2)
  subst hctHp
  wr_set msLen := (encodeMatchings ms).length
  have hmsLen_le : msLen ≤ 1 + Nat.factorial r * (1 + 2 * r) := by assumption
  -- Merge leftover tank from `genP` with `Assn.free (hp + 2 + genCrookedSpace r) (rem1 + rem)`
  -- to get `Assn.free (hp + 2 + r + msLen) (ctBud + (rem2 + rem))`.
  wr_set ctHp0 := hp + 2 + r + msLen
  wr_set extraGen := genCrookedSpace r - r - msLen
  wr_set rem2 := extraGen + rem1 - ctBud
  sep_apply tank_le_free_gc ctHp0 (extraGen + 0)
  have hfree_ct : Assn.free ctHp0 (extraGen + 0) * Assn.free (hp + 2 + genCrookedSpace r) (rem1 + rem) =
      Assn.free ctHp0 (ctBud + (rem2 + rem)) := by
    rw [Nat.add_zero,
      show hp + 2 + genCrookedSpace r = ctHp0 + extraGen by
        dsimp only [ctHp0, extraGen, genCrookedSpace]; wr_omega,
      ← free_split]
    congr 1; dsimp only [rem2, rem1, extraGen, bud, lemma104Budget]; wr_omega
  sep_apply hfree_ct
  have hms_pm : ∀ m ∈ ms, IsPartialMatching X.length m := by
    rw [hXlen]; exact crookedBankMatchings_isPartialMatching
  have hms_fit : hp + 2 + r + msLen < 2 ^ w := by
    dsimp only [genCrookedSpace, bud, lemma104Budget] at hhpfit ⊢; wr_omega
  have hct_fit : ctHp0 + ctBud + (rem2 + rem) < 2 ^ w := by
    dsimp only [ctHp0, rem2, extraGen, rem1, genCrookedSpace, bud, lemma104Budget] at hhpfit ⊢; wr_omega
  -- Call `ctEnd := cropTestP(gPtr, eMaskPtr, rayPtr, rayLen, delPtr, xPtr, r + r, msPtr, ctHp)`.
  have h2r_eq : r + r = X.length := by wr_omega
  sep_step from (G, eMask, rayEdges, delV, X, ms, rem2 + rem) -- ctEnd := cropTestP(...)
  have hctEnd_le : ctEnd ≤ ctHp0 + ctBud := by assumption
  have hctOut_ge : ctHp0 + 2 ≤ outPtr := by assumption
  have hctOut_le : outPtr + (allowedPairsWords res).length ≤ ctEnd := by assumption
  have hctRes : CropTestResult G eMask rayEdges delV X ms res := by assumption
  sep_step -- outPtr := mem[ctHp]
  sep_step -- outLen := mem[ctHp + 1]
  -- Pack `[hp + 2, ctHp0 + 2)` into `Assn.block` and split `Assn.free ctEnd rem`.
  have hblk_ms : Assn.list (hp + 2 + r) (encodeMatchings ms) ≤ Assn.block (hp + 2 + r) msLen :=
    Assn.list_le_block rfl
  have hblk_ch1 : (ctHp0 ↦ outPtr) ≤ Assn.block ctHp0 1 := by
    have := Assn.list_le_block (a := ctHp0) (l := [outPtr]) (n := 1) rfl
    simpa [Assn.list_cons, Assn.list_nil] using this
  have hblk_ch2 : (ctHp0 + 1 ↦ (allowedPairsWords res).length) ≤ Assn.block (ctHp0 + 1) 1 := by
    have := Assn.list_le_block (a := ctHp0 + 1) (l := [(allowedPairsWords res).length]) (n := 1) rfl
    simpa [Assn.list_cons, Assn.list_nil] using this
  sep_apply hblk_ms
  sep_apply hblk_ch1
  sep_apply hblk_ch2
  have hfree_fin : Assn.free ctEnd (rem2 + rem) =
      Assn.free ctEnd rem * Assn.free (ctEnd + rem) rem2 := by
    rw [Nat.add_comm rem2 rem, free_split]
  sep_apply hfree_fin
  have hmerge : Assn.block (hp + 2) r * Assn.block (hp + 2 + r) msLen *
      Assn.block ctHp0 1 * Assn.block (ctHp0 + 1) 1 *
      Assn.block (ctHp0 + 2) (outPtr - (ctHp0 + 2)) =
      Assn.block (hp + 2) (outPtr - (hp + 2)) := by
    rw [← Assn.block_add,
      show ctHp0 = hp + 2 + (r + msLen) by dsimp only [ctHp0]; wr_omega,
      ← Assn.block_add,
      show hp + 2 + (r + msLen) + 1 = hp + 2 + (r + msLen + 1) by wr_omega,
      ← Assn.block_add,
      show hp + 2 + (r + msLen) + 2 = hp + 2 + (r + msLen + 1 + 1) by wr_omega,
      ← Assn.block_add]
    congr 1; dsimp only [ctHp0] at hctOut_ge; wr_omega
  sep_apply hmerge
  sep_step -- mem[hp] := outPtr
  sep_step -- mem[hp + 1] := outLen
  sep_step -- return ctEnd
  · have hcred_nat : genCrookedSpace r + genCrookedMatchingsCost r + ctBud + 120 ≤ bud := by
      dsimp only [bud, lemma104Budget]; wr_omega
    have hcast : (genCrookedSpace r : ℤ) + (genCrookedMatchingsCost r : ℤ) + (ctBud : ℤ) + 120 ≤
        (bud : ℤ) := by exact_mod_cast hcred_nat
    dsimp only [ctBud, ms, s] at hcast ⊢
    wr_linarith
  · dsimp only [ctHp0, genCrookedSpace, bud, lemma104Budget, s] at hctEnd_le hctBud_le ⊢; wr_omega

/-! ## 7. End-to-end Lemma 10.4 mathematical interpretation and linked module contract -/

/-- Linking `CropTestResult` on `crookedBankMatchings r` to **Lemma 10.4** (`lemma_10_4_crop_hit`
and `lemma_10_4_crop_miss` in `MinorDecomp/Nest/CropMath.lean`):
* On a hit (`res = some Q`), `Q` is a proper crooked transaction of order `r` in `S` coterminal
  with the `2r` selected radial paths on the outer subgraph of `C_{6r+13}`.
* On a miss (`res = none`), the entire society `S` has no proper crooked transaction of order `≥ r`. -/
theorem cropTestResult_lemma_10_4 {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {r : ℕ} (hr : 4 ≤ r) {s : ℕ} (hs : 6 * r + 13 ≤ s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (P : Fin (4 * r) → Path)
    (hP_orth : ∀ c : Fin (4 * r), T.IsOrthogonal arcChoice (by wr_omega)
      (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C (P c))
    (hP_disj : ∀ c₁ c₂ : Fin (4 * r), c₁ ≠ c₂ →
      Disjoint {v | v ∈ (P c₁).verts} {v | v ∈ (P c₂).verts})
    (sel : Fin (2 * r) → Fin (4 * r))
    (hsel_cyc : CyclicSublist (List.ofFn fun i : Fin (2 * r) => (P (sel i)).first) S.sites)
    {eMask rayEdges delV : List ℕ}
    (heMask_iff : ∀ e < S.graph.m, eMask.getD e 0 ≠ 0 ↔
      e ∈ (T.innerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨6 * r + 10, by wr_omega⟩)
          (hN.avoids_center ⟨6 * r + 10, by wr_omega⟩))).edges)
    (hray_mem : ∀ i : Fin (2 * r), ∀ e ∈ (P (sel i)).edges, e ∈ rayEdges)
    (hray_sub : ∀ e ∈ rayEdges, ∃ i : Fin (2 * r), e ∈ (P (sel i)).edges)
    (hdelV_site : ∀ v < S.graph.n,
      (v ∈ S.sites ∧ v ∉ List.ofFn (fun i : Fin (2 * r) => (P (sel i)).first)) →
      delV.getD v 0 ≠ 0)
    (hdelV_only : ∀ v < S.graph.n, delV.getD v 0 ≠ 0 →
      v ∈ S.sites ∧ v ∉ List.ofFn (fun i : Fin (2 * r) => (P (sel i)).first))
    {res : Option Transaction}
    (hres : CropTestResult S.graph eMask rayEdges delV
      (List.ofFn fun i : Fin (2 * r) => (P (sel i)).first) (crookedBankMatchings r) res) :
    match res with
    | some Q => Q.IsTransaction S ∧ Q.IsCrooked S.sites ∧ Q.paths.length = r ∧
        IsCoterminal Q.paths (List.ofFn fun i : Fin (2 * r) => P (sel i))
          (T.outerSubgraph arcChoice
            (T.fullTrace hR (hN.grounded ⟨6 * r + 12, by wr_omega⟩)
              (hN.avoids_center ⟨6 * r + 12, by wr_omega⟩)))
    | none => ∀ Q₀ : Transaction, Q₀.IsTransaction S → Q₀.IsCrooked S.sites →
        ¬ r ≤ Q₀.paths.length := by
  cases res with
  | some Q =>
    obtain ⟨pairs, hpairs, Ps_J, hReal_J, hQ_paths⟩ := hres
    obtain ⟨π, hπ, rfl⟩ := (crookedBankMatchings_spec pairs).mp hpairs
    have hRs_orth : ∀ i : Fin (2 * r), T.IsOrthogonal arcChoice (by wr_omega)
        (fun k => T.fullTrace hR (hN.grounded k) (hN.avoids_center k)) C (P (sel i)) :=
      fun i => hP_orth (sel i)
    have hRs_disj : ∀ i₁ i₂ : Fin (2 * r), i₁ ≠ i₂ →
        Disjoint {v | v ∈ (P (sel i₁)).verts} {v | v ∈ (P (sel i₂)).verts} := by
      intro i₁ i₂ hne
      apply hP_disj (sel i₁) (sel i₂)
      intro hsel_eq
      obtain ⟨rot, hsub⟩ := hsel_cyc
      have hnd : (List.ofFn fun i : Fin (2 * r) => (P (sel i)).first).Nodup :=
        (List.nodup_rotate.mpr hS.2.1).sublist hsub
      have hget : (List.ofFn fun i : Fin (2 * r) => (P (sel i)).first)[i₁.1]'(by simp) =
          (List.ofFn fun i : Fin (2 * r) => (P (sel i)).first)[i₂.1]'(by simp) := by
        simp [hsel_eq]
      exact hne (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hget))
    have hhit := lemma_10_4_crop_hit T hS hR hCyl arcChoice hr hs hN
      (fun i => P (sel i)) hRs_orth hRs_disj hsel_cyc
      (fun e he h => (heMask_iff e he).mp h) hray_sub
      (fun v hv hnot => hdelV_site v (hS.2.2 v hv) ⟨hv, hnot⟩) hπ hReal_J
    have hQ_eq : Q = ⟨Ps_J.map (liftPath (cropOrigE S.graph eMask rayEdges delV))⟩ := by
      cases Q; simp only [Transaction.mk.injEq]; exact hQ_paths
    dsimp only
    rw [hQ_eq]
    exact hhit
  | none =>
    refine lemma_10_4_crop_miss T hS hR hCyl arcChoice hr hs hN P hP_orth hP_disj sel hsel_cyc
      (fun e he h => (heMask_iff e he).mpr h) hray_mem hdelV_only ?_
    intro π hπ hX_nd hmod
    have hpairs : permToBankPairs r π ∈ crookedBankMatchings r :=
      (crookedBankMatchings_spec _).mpr ⟨π, hπ, rfl⟩
    have hX_lt : ∀ v ∈ (List.ofFn fun i : Fin (2 * r) => (P (sel i)).first),
        v < (cropGraph S.graph eMask rayEdges delV).n := by
      intro v hv
      obtain ⟨rot, hsub⟩ := hsel_cyc
      exact hS.2.2 v (List.mem_rotate.mp (hsub.subset hv))
    have hpm : IsPartialMatching (List.ofFn fun i : Fin (2 * r) => (P (sel i)).first).length
        (permToBankPairs r π) := by
      simpa using isPartialMatching_permToBankPairs hπ.1
    have hmod' : (ConcreteRow.toRow (List.ofFn fun i : Fin (2 * r) => (P (sel i)).first) hX_nd
        (matchingConcreteRow (List.ofFn fun i : Fin (2 * r) => (P (sel i)).first).length
          (permToBankPairs r π))
        (matchingConcreteRow_isValid hpm)).HasModel (cropGraph S.graph eMask rayEdges delV) := by
      simpa only [List.length_ofFn] using hmod
    obtain ⟨Ps_J, hPs_J⟩ := (realizesMatching_iff_hasModel hX_nd hX_lt hpm).mpr hmod'
    exact hres (permToBankPairs r π) hpairs ⟨Ps_J, hPs_J⟩

/-- The crop/Lemma 10.4 glue module (`crop.pathsOnAllowedPairs`, `crop.cropTest`,
`crop.unrankOnePerm`, `crop.emitCrookedPerm`, `crop.genCrookedMatchings`, `crop.lemma104Main`),
parameterized only by the procedure name of `RootedMinor`'s query entry. -/
def cropAlgoMod (rmQueryName : String) : Module String :=
  ⟨[("crop.pathsOnAllowedPairs", fun idx => pathsOnAllowedPairs
      (idx "nest.encodeMatchingRows") (idx rmQueryName) (idx "nest.trimWitnessToPaths")),
    ("crop.cropTest", fun idx => cropTest
      (idx "nest.buildCropGraph") (idx "crop.pathsOnAllowedPairs") (idx "nest.remapTxEdges")),
    ("crop.unrankOnePerm", fun _ => unrankOnePerm),
    ("crop.emitCrookedPerm", fun _ => emitCrookedPerm),
    ("crop.genCrookedMatchings", fun idx => genCrookedMatchings
      (idx "crop.unrankOnePerm") (idx "crop.emitCrookedPerm")),
    ("crop.lemma104Main", fun idx => lemma104Main
      (idx "crop.genCrookedMatchings") (idx "crop.cropTest"))]⟩

/-- Combined deterministic `Module String` linking `RootedMinor` (under prefix `"rm."`) with
`arrayMod`, `incMod`, `nestScanMod`, `trimMod` (under prefix `"nest."`), and `cropAlgoMod`
(whose names start with `"crop."`). -/
def lemma104CombinedMod (rmMod : Module String) (rmQueryEntry : String) : Module String :=
  ⟨linkProcs
    [renameModule ("rm." ++ ·) rmMod,
     renameModule ("nest." ++ ·) arrayMod,
     renameModule ("nest." ++ ·) incMod,
     renameModule ("nest." ++ ·) nestScanMod,
     renameModule ("nest." ++ ·) trimMod,
     cropAlgoMod ("rm." ++ rmQueryEntry)]⟩

private theorem prefix_injective (pref : String) : Function.Injective (pref ++ ·) := by
  intro a b h
  have h1 : (pref ++ a).toList = (pref ++ b).toList := congrArg String.toList h
  simp only [String.toList_append] at h1
  exact String.ext (List.append_cancel_left h1)

/-- Concrete disjointness for our three module prefixes `"rm."`, `"nest."`, `"crop."`. -/
private theorem pref_ne_rm_nest (a b : String) : "rm." ++ a ≠ "nest." ++ b := by
  intro h
  have := congrArg (fun s : String => s.toList.head?) h
  simp [String.toList_append] at this

private theorem pref_ne_rm_crop (a b : String) : "rm." ++ a ≠ "crop." ++ b := by
  intro h
  have := congrArg (fun s : String => s.toList.head?) h
  simp [String.toList_append] at this

private theorem pref_ne_nest_crop (a b : String) : "nest." ++ a ≠ "crop." ++ b := by
  intro h
  have := congrArg (fun s : String => s.toList.head?) h
  simp [String.toList_append] at this

private theorem nest_base_names_nodup :
    (arrayMod.names ++ incMod.names ++ nestScanMod.names ++ trimMod.names).Nodup := by
  fast_names_nodup

private theorem cropAlgoMod_names_nodup (q : String) : (cropAlgoMod q).names.Nodup := by
  simp only [cropAlgoMod, Module.names, List.map_cons, List.map_nil]
  decide

private theorem cropAlgoMod_noRand (q : String) : (cropAlgoMod q).NoRand := by
  unfold cropAlgoMod; wram_no_rand

private theorem lemma104CombinedMod_noRand {rmMod : Module String} (hrm : rmMod.NoRand)
    (q : String) : (lemma104CombinedMod rmMod q).NoRand := by
  intro proc hproc idx
  simp only [lemma104CombinedMod, linkProcs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_append] at hproc
  rcases hproc with h | h | h | h | h | h
  · exact renameModule_noRand ("rm." ++ ·) hrm proc h idx
  · have harray : arrayMod.NoRand := by unfold arrayMod; wram_no_rand
    exact renameModule_noRand ("nest." ++ ·) harray proc h idx
  · exact renameModule_noRand ("nest." ++ ·) incMod_noRand proc h idx
  · exact renameModule_noRand ("nest." ++ ·) nestScanMod_noRand proc h idx
  · exact renameModule_noRand ("nest." ++ ·) trimMod_noRand proc h idx
  · exact cropAlgoMod_noRand ("rm." ++ q) proc h idx

private theorem lemma104CombinedMod_names_nodup {rmMod : Module String} (hrm : rmMod.names.Nodup)
    (q : String) : (lemma104CombinedMod rmMod q).names.Nodup := by
  have hEq : (lemma104CombinedMod rmMod q).names =
      rmMod.names.map ("rm." ++ ·) ++
      (arrayMod.names ++ incMod.names ++ nestScanMod.names ++ trimMod.names).map ("nest." ++ ·) ++
      (cropAlgoMod ("rm." ++ q)).names := by
    simp only [lemma104CombinedMod, Module.names, linkProcs, renameModule, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.map_append, List.map_map, List.append_assoc]
    rfl
  rw [hEq]
  have h1 : (rmMod.names.map ("rm." ++ ·)).Nodup := hrm.map (prefix_injective "rm.")
  have h2 : ((arrayMod.names ++ incMod.names ++ nestScanMod.names ++ trimMod.names).map
      ("nest." ++ ·)).Nodup := nest_base_names_nodup.map (prefix_injective "nest.")
  have h3 : (cropAlgoMod ("rm." ++ q)).names.Nodup := cropAlgoMod_names_nodup _
  have hcrop_pref : ∀ y ∈ (cropAlgoMod ("rm." ++ q)).names, ∃ b, y = "crop." ++ b := by
    intro y hy
    simp only [cropAlgoMod, Module.names, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨"pathsOnAllowedPairs", rfl⟩
    · exact ⟨"cropTest", rfl⟩
    · exact ⟨"unrankOnePerm", rfl⟩
    · exact ⟨"emitCrookedPerm", rfl⟩
    · exact ⟨"genCrookedMatchings", rfl⟩
    · exact ⟨"lemma104Main", rfl⟩
  rw [List.nodup_append]
  refine ⟨?_, h3, ?_⟩
  · rw [List.nodup_append]
    refine ⟨h1, h2, ?_⟩
    intro x hx y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    exact pref_ne_rm_nest a b
  · intro x hx y hy
    obtain ⟨b, rfl⟩ := hcrop_pref y hy
    rcases List.mem_append.mp hx with hx1 | hx2
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx1; exact pref_ne_rm_crop a b
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx2; exact pref_ne_nest_crop a b

/-- **Main Word-RAM theorem for Lemma 10.4 (`lem:root-crooked`, Section 10.3):**
Assuming `RootedMinorContract` (Lemma 14.1), there exist:
* an `AlmostLinear` computable time/space budget `T : ℕ → ℕ → ℕ` (`O_r((s + 2)^{1 + o(1)})`),
* a computable threshold `θ : ℕ → ℕ` beyond which `T r s ≤ (s + 2) ^ 3`, and
* **one deterministic linkable `Module String` `mod`** (`mod.NoRand ∧ mod.names.Nodup`, independent
  of `r`, `|X|`, and the pairings) with entry `"crop.lemma104Main"`,
such that in every program placing `mod` and at every word size `w` with `6 < 2 ^ w`:
1. `"crop.pathsOnAllowedPairs"` meets `pathsOnAllowedPairsSpec w T_RM` (`par:crooked-fixed-banks`),
2. `"crop.cropTest"` meets `cropTestSpec w T_RM` (`par:surface-crop`), and
3. `"crop.lemma104Main"` meets `lemma104Spec w T_RM` (Lemma 10.4) with budget
   `T = lemma104Budget T_RM` and full hit/miss correctness via `cropTestResult_lemma_10_4`. -/
theorem lemma104_contract (hRM : RootedMinorContract) :
    ∃ (T_RM : ℕ × ℕ → ℕ → ℕ) (θ : ℕ → ℕ) (mod : Module String),
      AlmostLinear (lemma104Budget T_RM) ∧
      Computable θ ∧
      (∀ r s, θ r ≤ s → lemma104Budget T_RM r s ≤ (s + 2) ^ 3) ∧
      mod.NoRand ∧ mod.names.Nodup ∧
      "crop.pathsOnAllowedPairs" ∈ mod.names ∧
      "crop.cropTest" ∈ mod.names ∧
      "crop.lemma104Main" ∈ mod.names ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ), 6 < 2 ^ w → mod.Placed p idx →
        Meets w p (idx "crop.pathsOnAllowedPairs") (pathsOnAllowedPairsSpec w T_RM) ∧
        Meets w p (idx "crop.cropTest") (cropTestSpec w T_RM) ∧
        Meets w p (idx "crop.lemma104Main") (lemma104Spec w T_RM) := by
  obtain ⟨T_RM, _, _, _, _, _, _, _, hT_al, _, _, _, _, _, _,
    rmMod, _, queryEntry, _, _, _, hrm_nr, hrm_nd, _, _, _, _, _, hrm_meets⟩ := hRM
  have h104_al : AlmostLinear (lemma104Budget T_RM) := almostLinear_lemma104Budget hT_al
  obtain ⟨θ, hθ_comp, hθ_bound⟩ := h104_al.exists_threshold
  let mod := lemma104CombinedMod rmMod queryEntry
  refine ⟨T_RM, θ, mod, h104_al, hθ_comp, hθ_bound,
    lemma104CombinedMod_noRand hrm_nr queryEntry,
    lemma104CombinedMod_names_nodup hrm_nd queryEntry,
    ?_, ?_, ?_, ?_⟩
  · simp [mod, lemma104CombinedMod, Module.names, linkProcs, renameModule, cropAlgoMod]
  · simp [mod, lemma104CombinedMod, Module.names, linkProcs, renameModule, cropAlgoMod]
  · simp [mod, lemma104CombinedMod, Module.names, linkProcs, renameModule, cropAlgoMod]
  · intro w p idx hw hpl
    have h1 : 1 < 2 ^ w := by wr_omega
    have hsub : ∀ m ∈ [renameModule ("rm." ++ ·) rmMod,
        renameModule ("nest." ++ ·) arrayMod,
        renameModule ("nest." ++ ·) incMod,
        renameModule ("nest." ++ ·) nestScanMod,
        renameModule ("nest." ++ ·) trimMod,
        cropAlgoMod ("rm." ++ queryEntry)], m.Placed p idx := by
      intro m hm n b hq
      exact hpl n b (List.mem_flatMap.mpr ⟨m, hm, hq⟩)
    have hpl_rm : rmMod.Placed p (idx ∘ ("rm." ++ ·)) :=
      placed_of_renameModule (hsub _ (by simp))
    have hpl_arr : arrayMod.Placed p (idx ∘ ("nest." ++ ·)) :=
      placed_of_renameModule (hsub _ (by simp))
    have hpl_inc : incMod.Placed p (idx ∘ ("nest." ++ ·)) :=
      placed_of_renameModule (hsub _ (by simp))
    have hpl_scan : nestScanMod.Placed p (idx ∘ ("nest." ++ ·)) :=
      placed_of_renameModule (hsub _ (by simp))
    have hpl_trim : trimMod.Placed p (idx ∘ ("nest." ++ ·)) :=
      placed_of_renameModule (hsub _ (by simp))
    have hpl_crop : (cropAlgoMod ("rm." ++ queryEntry)).Placed p idx :=
      hsub _ (by simp)
    have hQ := (hrm_meets w p (idx ∘ ("rm." ++ ·)) hpl_rm).2.1
    have hTrim := trimMod_meets hw hpl_trim hpl_inc hpl_arr
    have hCropG := buildCropGraph_meets h1
      (hpl_scan.get (n := "buildCropGraph") (b := fun _ => buildCropGraph) (by first | mem_step | simp [nestScanMod]))
    have hPairs := pathsOnAllowedPairs_meets
      (hpl_crop.get (n := "crop.pathsOnAllowedPairs") (b := fun i => pathsOnAllowedPairs
        (i "nest.encodeMatchingRows") (i ("rm." ++ queryEntry)) (i "nest.trimWitnessToPaths"))
        (by first | mem_step | simp [cropAlgoMod]))
      hTrim.1 hQ hTrim.2.1
    have hCropTest := cropTest_meets
      (hpl_crop.get (n := "crop.cropTest") (b := fun i => cropTest
        (i "nest.buildCropGraph") (i "crop.pathsOnAllowedPairs") (i "nest.remapTxEdges"))
        (by first | mem_step | simp [cropAlgoMod]))
      hCropG hPairs hTrim.2.2
    have hUnr := unrankOnePerm_meets h1
      (hpl_crop.get (n := "crop.unrankOnePerm") (b := fun _ => unrankOnePerm) (by first | mem_step | simp [cropAlgoMod]))
    have hEmit := emitCrookedPerm_meets h1
      (hpl_crop.get (n := "crop.emitCrookedPerm") (b := fun _ => emitCrookedPerm) (by first | mem_step | simp [cropAlgoMod]))
    have hGen := genCrookedMatchings_meets h1
      (hpl_crop.get (n := "crop.genCrookedMatchings") (b := fun i => genCrookedMatchings
        (i "crop.unrankOnePerm") (i "crop.emitCrookedPerm")) (by first | mem_step | simp [cropAlgoMod]))
      hUnr hEmit
    have hMain := lemma104Main_meets
      (hpl_crop.get (n := "crop.lemma104Main") (b := fun i => lemma104Main
        (i "crop.genCrookedMatchings") (i "crop.cropTest")) (by first | mem_step | simp [cropAlgoMod]))
      hGen hCropTest
    exact ⟨hPairs, hCropTest, hMain⟩

end MinorDecomp
