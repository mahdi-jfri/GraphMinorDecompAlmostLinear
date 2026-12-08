module

public import MinorDecomp.Drivers.AlmostLinear
public import MinorDecomp.Society.Improper
public import MinorDecomp.Statement.Main
public import MinorDecomp.Wram.DepthRules
public import WordRAM.Module
public import WordRAM.Sep.Layouts
public import WordRAM.Sep.Spec
import WordRAM.Entry
import MinorDecomp.Wram.FastArithHook

/-!
# The form of module contracts, and contracts for `CrookedPaths`, `Cylinder`, and `SmallSociety`

## The form of a contract

The main theorems (`MinorDecomp/Statement/Main.lean`) ask for **one** deterministic word-RAM
program reading the parameter (`H` or `q`) from its input, running on words of `wordSize c input`
bits for **one fixed constant `c`** independent of the parameter. Every module contract in this
repository therefore follows one uniform shape:

1. **One deterministic module for all parameter values.** A contract supplies a single `Module
   String` `m` with `m.NoRand ∧ m.names.Nodup` (linkable via `renameModule` without name
   collisions). Every parameter (`q`, `u`, `h`, `d`, `allowed`, etc.) is passed at run time as an
   argument or read from memory; nothing about any parameter value is built into the code.
2. **Direct word-size preconditions (no parameter-dependent word-size constant).** The
   specification of the entry procedure `entry` never mentions `wordSize c_param input ≤ w`.
   Instead, its precondition states directly what the routine needs of `2 ^ w`: the input
   addresses fit (`a + input.length < 2 ^ w`, etc.) and its heap budget fits
   (`h + T param N + r < 2 ^ w`), owning `Assn.free h (T param N + r)` and `$ (T param N : ℤ)`.
   It writes a 2-word header `(outPtr, outLen)` at `h, h + 1`, writes its encoded output at
   `outPtr` inside `[h + 2, v)`, and returns `v ≤ h + T param N` with `Assn.free v r` intact.
3. **Small inputs: computable threshold with a capped-evaluation tester (`fitsEntry`).** On words
   of `c · log N` bits for a fixed `c`, a routine whose internal tables depend only on the
   parameter cannot fit in addressable memory when `N` is small next to the parameter. Each
   contract therefore also provides:
   * a computable threshold `θ` of the parameter and a fixed constant `d : ℕ` (independent of the
     parameter) such that `θ param ≤ N → T param N ≤ (N + 2) ^ d` (for `RootedMinor`, also
     `m a ≤ (N + 2) ^ d` and `T_m a ≤ (N + 2) ^ d`), and
   * a deterministic tester procedure `fitsEntry ∈ m.names` meeting `thresholdFitsSpec` (or
     `thresholdFitsSpec2`), which tests `θ param ≤ N` using capped evaluation in space polynomial
     in `param + N + 2` (`fitsSpace dFits param N = (param + N + 2) ^ (dFits + 1)`, with a fixed
     exponent `dFits` independent of the parameter) and `AlmostLinear` time `T_f`.

   **Why a threshold tester rather than a self-checking "too small" return:**
   * *Intermediate callers stay clean.* Subroutines such as `LinkedBag`, `Compact`, `Cylinder`,
     `CrookedPaths`, `Split`, `Surface`, and `FindRim` never thread an available-space budget or
     branch on "too small" inside loops or recursive calls: their own space precondition already
     implies every subcall fits, including on tiny subproblems (such as a small component piece
     `P_c` inside `Compact` or a small private component inside `Grow`) where the machine word
     size is large from the outer input.
   * *Top-level drivers test once.* Only the top-level drivers (`Society`, `Decompose`) call
     `fitsEntry` once at entry, branching to the almost-linear pipeline when `N ≥ θ param` and to
     the polynomial-space exhaustive-search routine (`SmallSociety`, etc.) when `N < θ param`.
   * *Composition is direct.* Combining modules with thresholds `θ₁, θ₂` and fixed exponents
     `d₁, d₂` gives threshold `max θ₁ θ₂` and fixed exponent `max d₁ d₂ + 1` simply by running
     both testers, without inspecting internal time constants.
4. **Almost-linear time with computable bounds.** `T` and `T_f` satisfy `AlmostLinear` (or, for
   `LeanContract`, the sharper vertex/edge-linear bound `leanBudget (C h) C' G` with computable
   `C`). `AlmostLinear.exists_threshold` below verifies that every `AlmostLinear` bound admits a
   computable threshold with `d = 3`.

## Contracts in this file

* `CrookedPathsContract` (`crookedPathsSpec`, Lemma 12.1): given `q ≥ 4` and any valid
  society `(G, Ω)`, returns either a proper crooked transaction of order `q`, or a miss certifying
  that `(G, Ω)` has no *improper* crooked transaction (`Transaction.IsImproperTransaction`) of
  order `2q - 2`.
* `CylinderContract` (`cylinderSpec`, Lemma 8.1): given `u ≥ 4` and a valid society
  `(G, Ω)` (possibly disconnected, with loops or parallel edges) with no *improper* crooked
  transaction of order `u`, returns an explicit cylindrical rendition of depth at most `18u + 4`
  with every original edge assigned.
* `SmallSocietyContract` (`smallSocietySpec`): given `q ≥ 4` and any valid society `(G, Ω)`,
  returns an answer satisfying `IsSocietyAnswer q S`, in space polynomial in `q + S.size + 2`
  (`smallSocietySpace d q S.size`) and time bounded by a computable function `T q S.size`.

The miss guarantee of `CrookedPaths` and the precondition of `Cylinder` exclude *improper*
crooked transactions,
matching Graph Minors IX (6.1) (`GraphMinor.GM09.theorem_6_1`) and Lemma 12.1.

## Satisfiability

The final section proves that every precondition and every postcondition branch of
`thresholdFitsSpec`, `thresholdFitsSpec2`, `CrookedPathsContract`, `CylinderContract`, and
`SmallSocietyContract` is satisfiable for all `q ≥ 4` and `u ≥ 4`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-! ## Module renaming for collision-free linking -/

/-- Rename every procedure of `m` by `f : ι → ι'`, routing internal calls through `f`. -/
def renameModule {ι ι' : Type} (f : ι → ι') (m : Module ι) : Module ι' :=
  ⟨m.procs.map fun q => (f q.1, fun idx => q.2 (idx ∘ f))⟩

theorem renameModule_names {ι ι' : Type} (f : ι → ι') (m : Module ι) :
    (renameModule f m).names = m.names.map f := by
  simp [renameModule, Module.names, List.map_map]

theorem renameModule_names_nodup {ι ι' : Type} {f : ι → ι'} (hf : Function.Injective f)
    {m : Module ι} (hnd : m.names.Nodup) : (renameModule f m).names.Nodup := by
  rw [renameModule_names]
  exact hnd.map hf

theorem renameModule_noRand {ι ι' : Type} (f : ι → ι') {m : Module ι} (h : m.NoRand) :
    (renameModule f m).NoRand := by
  intro q hq idx
  simp only [renameModule, List.mem_map] at hq
  obtain ⟨q₀, hq₀, rfl⟩ := hq
  exact h q₀ hq₀ (idx ∘ f)

/-- If the renamed module is placed in `p` under `idx`, then the original module is placed in `p`
under `idx ∘ f`. -/
theorem placed_of_renameModule {ι ι' : Type} {f : ι → ι'} {m : Module ι} {p : Program}
    {idx : ι' → ℕ} (h : (renameModule f m).Placed p idx) : m.Placed p (idx ∘ f) := by
  intro n b hq
  exact h (f n) (fun idx' => b (idx' ∘ f))
    (List.mem_map.mpr ⟨(n, b), hq, rfl⟩)

/-! ## Word size and society encoding helpers -/

/-- Length of `encPairs ps`: `1 + 2 * ps.length`. -/
theorem encPairs_length (ps : List (ℕ × ℕ)) :
    (encPairs ps).length = 1 + 2 * ps.length := by
  unfold encPairs
  simp only [List.length_cons, List.length_flatMap]
  induction ps with
  | nil => simp
  | cons p tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil] at ih ⊢; omega

/-- Length of `Graph.encode G`: `2 + 2 * G.m`. -/
theorem graph_encode_length (G : Graph) :
    G.encode.length = 2 + 2 * G.m := by
  simp only [Graph.encode, Graph.m, List.length_cons, encPairs_length]
  omega

/-- Length of `Society.encode S`: `3 + 2 * S.graph.m + S.sites.length`. -/
theorem society_encode_length (S : Society) :
    S.encode.length = 3 + 2 * S.graph.m + S.sites.length := by
  simp only [Society.encode, encList, List.length_append, List.length_cons, graph_encode_length]
  omega

lemma le_foldr_max_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    simp only [List.foldr_cons]
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih hx) (le_max_right _ _)

/-- The society size `N + 2 = |V(G)| + |E(G)| + 2` is bounded by `len + max + 2` of `S.encode`. -/
theorem society_size_add_two_le (S : Society) :
    S.size + 2 ≤ S.encode.length + S.encode.foldr max 0 + 2 := by
  have hn : S.graph.n ≤ S.encode.foldr max 0 := by
    apply le_foldr_max_of_mem
    simp [Society.encode, Graph.encode]
  have hm : S.graph.m ≤ S.encode.length := by
    have := society_encode_length S
    omega
  simp only [Society.size, Graph.size]
  omega

/-! ## Threshold testers for small inputs -/

/-- Every `AlmostLinear` bound admits a computable threshold `θ` beyond which `T p N ≤ (N + 2) ^ 3`,
showing the threshold condition of module contracts is always satisfiable. -/
theorem AlmostLinear.exists_threshold {α : Type*} [Primcodable α] {T : α → ℕ → ℕ}
    (hT : AlmostLinear T) :
    ∃ θ : α → ℕ, Computable θ ∧ ∀ p N, θ p ≤ N → T p N ≤ (N + 2) ^ 3 := by
  obtain ⟨C, hC, hb⟩ := hT
  refine ⟨fun p => C p 0, hC.comp Computable.id (Computable.const 0), fun p N hN => ?_⟩
  have h0 := hb p N 0
  simp only [Nat.cast_zero, zero_add, div_one] at h0
  have hr : (((N : ℝ) + 2) ^ ((1 : ℝ) + 1)) = (((N + 2) ^ 2 : ℕ) : ℝ) := by
    rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    push_cast; rfl
  rw [hr] at h0
  have hnat : T p N ≤ C p 0 * (N + 2) ^ 2 := by exact_mod_cast h0
  dsimp only at hN
  calc T p N ≤ C p 0 * (N + 2) ^ 2 := hnat
    _ ≤ (N + 2) * (N + 2) ^ 2 := Nat.mul_le_mul_right _ (by omega)
    _ = (N + 2) ^ 3 := by ring

/-- Space budget of a capped-evaluation threshold tester for a 1-parameter routine:
polynomial in `p + N + 2` with fixed exponent `dFits + 1` (at least `p + N + 2 ≥ 2`). -/
def fitsSpace (dFits p N : ℕ) : ℕ :=
  (p + N + 2) ^ (dFits + 1)

theorem one_le_fitsSpace (dFits p N : ℕ) : 1 ≤ fitsSpace dFits p N :=
  Nat.one_le_pow _ _ (by omega)

/-- Specification of a capped-evaluation threshold tester for a computable threshold `θ : ℕ → ℕ`.

* **Arguments:** `[p, N, hp]`, where `p` is the routine parameter, `N` is the input size, and
  `hp` is the bump-allocator heap pointer.
* **Precondition:** `hp + fitsSpace dFits p N + r < 2 ^ w`, owning
  `Assn.free hp (fitsSpace dFits p N + r)` and `T_f p N` time credits.
* **Postcondition:** writes `1` at `hp` if `θ p ≤ N` and `0` otherwise, uses scratch `[hp + 1, v)`
  with `hp + 1 ≤ v ≤ hp + fitsSpace dFits p N`, preserves `Assn.free v r`, and returns `v`. -/
def thresholdFitsSpec (w : ℕ) (θ : ℕ → ℕ) (dFits : ℕ) (T_f : ℕ → ℕ → ℕ) :
    Spec (ℕ × ℕ × ℕ) where
  pre := fun (p, N, r) args => ⨆ hp : ℕ,
    ⌜args = [p, N, hp] ∧ hp + fitsSpace dFits p N + r < 2 ^ w⌝ *
    Assn.free hp (fitsSpace dFits p N + r) * $ (T_f p N : ℤ)
  post := fun (p, N, r) args v => ⨆ hp : ℕ,
    ⌜args = [p, N, hp] ∧ hp + 1 ≤ v ∧ v ≤ hp + fitsSpace dFits p N⌝ *
    (hp ↦ (if θ p ≤ N then 1 else 0)) *
    Assn.block (hp + 1) (v - (hp + 1)) *
    Assn.free v r

/-- Space budget of a capped-evaluation threshold tester for a 2-parameter routine:
polynomial in `a + d + N + 2` with fixed exponent `dFits + 1`. -/
def fitsSpace2 (dFits a d N : ℕ) : ℕ :=
  (a + d + N + 2) ^ (dFits + 1)

/-- Specification of a capped-evaluation threshold tester for a 2-parameter threshold
`θ : ℕ × ℕ → ℕ`.

* **Arguments:** `[a, d, N, hp]`, where `(a, d)` is the parameter pair, `N` is the input size,
  and `hp` is the heap pointer.
* **Precondition:** `hp + fitsSpace2 dFits a d N + r < 2 ^ w`, owning
  `Assn.free hp (fitsSpace2 dFits a d N + r)` and `T_f (a, d) N` time credits.
* **Postcondition:** writes `1` at `hp` if `θ (a, d) ≤ N` and `0` otherwise, uses scratch
  `[hp + 1, v)` with `hp + 1 ≤ v ≤ hp + fitsSpace2 dFits a d N`, preserves `Assn.free v r`, and
  returns `v`. -/
def thresholdFitsSpec2 (w : ℕ) (θ : ℕ × ℕ → ℕ) (dFits : ℕ) (T_f : ℕ × ℕ → ℕ → ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (a, d, N, r) args => ⨆ hp : ℕ,
    ⌜args = [a, d, N, hp] ∧ hp + fitsSpace2 dFits a d N + r < 2 ^ w⌝ *
    Assn.free hp (fitsSpace2 dFits a d N + r) * $ (T_f (a, d) N : ℤ)
  post := fun (a, d, N, r) args v => ⨆ hp : ℕ,
    ⌜args = [a, d, N, hp] ∧ hp + 1 ≤ v ∧ v ≤ hp + fitsSpace2 dFits a d N⌝ *
    (hp ↦ (if θ (a, d) ≤ N then 1 else 0)) *
    Assn.block (hp + 1) (v - (hp + 1)) *
    Assn.free v r

/-! ## Contract of `CrookedPaths` (Lemma 12.1) -/

/-- Logical output of `CrookedPaths` (Lemma 12.1) on society `S` with parameter `q`:
* `some T` (hit): `T` is a proper crooked transaction of order `q` in `S`.
* `none` (miss): `S` has no improper crooked transaction of order `2 * q - 2`.

The miss branch excludes improper crooked transactions (`Transaction.IsImproperTransaction`), as
proved in
Lemma 12.1: "Every eligible original family extends, even with internal society
visits, since the added arms meet `G` only at their own ends. A miss gives the exclusion."
On a hit, `Transaction.IsTransaction S T` (`MinorDecomp/Statement/Society.lean`) enforces
properness (`∀ v ∈ P.inner, v ∉ S.sites`) and original edge identifiers `< S.graph.m`. -/
def CrookedPathsResult (q : ℕ) (S : Society) : Option Transaction → Prop
  | some T => T.IsTransaction S ∧ T.IsCrooked S.sites ∧ T.paths.length = q
  | none => ¬ ∃ T : Transaction, T.IsImproperTransaction S ∧ T.IsCrooked S.sites ∧
      T.paths.length = 2 * q - 2

/-- Encoded words of a `CrookedPaths` result: `T.encode` on a hit (always nonempty, so
`length ≥ 1`), and `[]` on a miss (`length = 0`). -/
def crookedPathsWords : Option Transaction → List ℕ
  | some T => T.encode
  | none => []

theorem crookedPathsWords_length_pos_of_some (T : Transaction) :
    0 < (crookedPathsWords (some T)).length := by
  simp [crookedPathsWords, Transaction.encode]

/-- Word-RAM specification of `CrookedPaths` (Lemma 12.1) at machine word size `w` with time/space
budget `T : ℕ → ℕ → ℕ` (a function of `(q, S.size)`). The order `q ≥ 4` is passed at run time.

* **Arguments:** `[q, a, S.encode.length, h]`, where `q ≥ 4` is the transaction order, `a` holds
  `S.encode` (preserved read-only), and `h` is the heap pointer.
* **Precondition:** `4 ≤ q`, `S.IsValid`, `a + S.encode.length < 2 ^ w`,
  `h + T q S.size + r < 2 ^ w`, owning `Assn.list a S.encode`, `Assn.free h (T q S.size + r)`,
  and `T q S.size` time credits.
* **Postcondition:** returns the new heap pointer `v ≤ h + T q S.size`, leaves
  `Assn.list a S.encode` and `Assn.free v r` intact, writes a 2-word header `(outPtr, outLen)` at
  `h, h + 1`, and writes `crookedPathsWords res` at `outPtr` inside `[h + 2, v)` for some `res`
  satisfying `CrookedPathsResult q S res` (so `outLen > 0` iff hit, `outLen = 0` iff miss). -/
def crookedPathsSpec (w : ℕ) (T : ℕ → ℕ → ℕ) : Spec (ℕ × Society × ℕ) where
  pre := fun (q, S, r) args => ⨆ (a : ℕ) (h : ℕ),
    ⌜args = [q, a, S.encode.length, h] ∧ 4 ≤ q ∧ S.IsValid ∧
      a + S.encode.length < 2 ^ w ∧
      h + T q S.size + r < 2 ^ w⌝ *
    Assn.list a S.encode * Assn.free h (T q S.size + r) * $ (T q S.size : ℤ)
  post := fun (q, S, r) args v => ⨆ (a : ℕ) (h : ℕ) (outPtr : ℕ) (res : Option Transaction),
    ⌜args = [q, a, S.encode.length, h] ∧
      h + 2 ≤ outPtr ∧ outPtr + (crookedPathsWords res).length ≤ v ∧
      v ≤ h + T q S.size ∧
      CrookedPathsResult q S res⌝ *
    Assn.list a S.encode *
    (h ↦ outPtr) * (h + 1 ↦ (crookedPathsWords res).length) *
    Assn.block (h + 2) (outPtr - (h + 2)) *
    Assn.list outPtr (crookedPathsWords res) *
    Assn.block (outPtr + (crookedPathsWords res).length)
      (v - (outPtr + (crookedPathsWords res).length)) *
    Assn.free v r

/-- **Module contract of `CrookedPaths`** (Section 2, "Module contracts"; Lemma 12.1).

There are one deterministic `Module String` `m` (independent of `q`), an `AlmostLinear` budget
`T : ℕ → ℕ → ℕ`, a computable threshold `θ : ℕ → ℕ`, fixed exponents `d dFits dT : ℕ`, and an
`AlmostLinear` tester time bound `T_f : ℕ → ℕ → ℕ` such that:
* for all `q` and `N`, the tester time satisfies `T_f q N ≤ fitsSpace dT q N`;
* whenever `4 ≤ q` and `θ q ≤ N`, `T q N ≤ (N + 2) ^ d`;
* `entry` meets `crookedPathsSpec w T` and `fitsEntry` meets `thresholdFitsSpec w θ dFits T_f` in
  every program placing `m` and at every word size `w`. -/
def CrookedPathsContract : Prop :=
  ∃ (T : ℕ → ℕ → ℕ) (θ : ℕ → ℕ) (d dFits dT : ℕ) (T_f : ℕ → ℕ → ℕ),
    AlmostLinear T ∧ Computable θ ∧ AlmostLinear T_f ∧
    (∀ q N, T_f q N ≤ fitsSpace dT q N) ∧
    (∀ q N, 4 ≤ q → θ q ≤ N → T q N ≤ (N + 2) ^ d) ∧
    ∃ (m : Module String) (entry fitsEntry : String),
      m.NoRand ∧ m.names.Nodup ∧ entry ∈ m.names ∧ fitsEntry ∈ m.names ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
        Meets w p (idx entry) (crookedPathsSpec w T) ∧
        Meets w p (idx fitsEntry) (thresholdFitsSpec w θ dFits T_f)

/-! ## Contract of `Cylinder` (Lemma 8.1) -/

/-- Word-RAM specification of `Cylinder` (Lemma 8.1) at machine word size `w` with
time/space budget `T : ℕ → ℕ → ℕ` (a function of `(u, S.size)`). The exclusion order `u ≥ 4` is
passed at run time.

* **Arguments:** `[u, a, S.encode.length, h]`, where `u ≥ 4`, `a` holds `S.encode` (preserved
  read-only), and `h` is the heap pointer.
* **Precondition:** `4 ≤ u`, `S.IsValid` (allowing disconnected graphs, loops, and parallel
  edges), `S` has no improper crooked transaction of order `u`, `a + S.encode.length < 2 ^ w`,
  `h + T u S.size + r < 2 ^ w`, owning
  `Assn.list a S.encode`, `Assn.free h (T u S.size + r)`, and `T u S.size` time credits.
* **Postcondition:** returns the new heap pointer `v ≤ h + T u S.size`, leaves
  `Assn.list a S.encode` and `Assn.free v r` intact, writes a 2-word header
  `(outPtr, R.encode.length)` at `h, h + 1`, and writes `R.encode` at `outPtr` inside `[h + 2, v)`
  for a cylindrical rendition `R` of `S` of depth at most `18 * u + 4`. -/
def cylinderSpec (w : ℕ) (T : ℕ → ℕ → ℕ) : Spec (ℕ × Society × ℕ) where
  pre := fun (u, S, r) args => ⨆ (a : ℕ) (h : ℕ),
    ⌜args = [u, a, S.encode.length, h] ∧ 4 ≤ u ∧ S.IsValid ∧
      (¬ ∃ Tr : Transaction, Tr.IsImproperTransaction S ∧ Tr.IsCrooked S.sites ∧
        Tr.paths.length = u) ∧
      a + S.encode.length < 2 ^ w ∧
      h + T u S.size + r < 2 ^ w⌝ *
    Assn.list a S.encode * Assn.free h (T u S.size + r) * $ (T u S.size : ℤ)
  post := fun (u, S, r) args v => ⨆ (a : ℕ) (h : ℕ) (outPtr : ℕ) (R : Rendition),
    ⌜args = [u, a, S.encode.length, h] ∧
      h + 2 ≤ outPtr ∧ outPtr + R.encode.length ≤ v ∧
      v ≤ h + T u S.size ∧
      R.IsRendition S ∧ R.IsCylindrical ∧ R.DepthAtMost S (18 * u + 4)⌝ *
    Assn.list a S.encode *
    (h ↦ outPtr) * (h + 1 ↦ R.encode.length) *
    Assn.block (h + 2) (outPtr - (h + 2)) *
    Assn.list outPtr R.encode *
    Assn.block (outPtr + R.encode.length) (v - (outPtr + R.encode.length)) *
    Assn.free v r

/-- **Module contract of `Cylinder`** (Section 2, "Module contracts"; Lemma 8.1).

There are one deterministic `Module String` `m` (independent of `u`), an `AlmostLinear` budget
`T : ℕ → ℕ → ℕ`, a computable threshold `θ : ℕ → ℕ`, fixed exponents `d dFits dT : ℕ`, and an
`AlmostLinear` tester time bound `T_f : ℕ → ℕ → ℕ` such that:
* for all `u` and `N`, the tester time satisfies `T_f u N ≤ fitsSpace dT u N`;
* whenever `4 ≤ u` and `θ u ≤ N`, `T u N ≤ (N + 2) ^ d`;
* `entry` meets `cylinderSpec w T` and `fitsEntry` meets `thresholdFitsSpec w θ dFits T_f` in
  every program placing `m` and at every word size `w`. -/
def CylinderContract : Prop :=
  ∃ (T : ℕ → ℕ → ℕ) (θ : ℕ → ℕ) (d dFits dT : ℕ) (T_f : ℕ → ℕ → ℕ),
    AlmostLinear T ∧ Computable θ ∧ AlmostLinear T_f ∧
    (∀ u N, T_f u N ≤ fitsSpace dT u N) ∧
    (∀ u N, 4 ≤ u → θ u ≤ N → T u N ≤ (N + 2) ^ d) ∧
    ∃ (m : Module String) (entry fitsEntry : String),
      m.NoRand ∧ m.names.Nodup ∧ entry ∈ m.names ∧ fitsEntry ∈ m.names ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
        Meets w p (idx entry) (cylinderSpec w T) ∧
        Meets w p (idx fitsEntry) (thresholdFitsSpec w θ dFits T_f)

/-! ## Contract of `SmallSociety` (exhaustive search on small inputs) -/

/-- Polynomial space budget `(q + N + 2) ^ (d + 1)` of `SmallSociety` (fixed degree `d + 1`
independent of `q`, at least `q + N + 2`). -/
def smallSocietySpace (d q N : ℕ) : ℕ :=
  (q + N + 2) ^ (d + 1)

/-- Word-RAM specification of `SmallSociety`: given `q ≥ 4` and any valid society `S`, returns an
encoded answer `out` satisfying `IsSocietyAnswer q S out` in space `smallSocietySpace d q S.size`
(polynomial in the input, independent of `q`) and time `T q S.size` (a computable function of `q`
and `S.size`).

* **Arguments:** `[q, a, S.encode.length, h]`, where `q ≥ 4`, `a` holds `S.encode` (read-only),
  and `h` is the heap pointer.
* **Precondition:** `4 ≤ q`, `S.IsValid`, `a + S.encode.length < 2 ^ w`,
  `h + smallSocietySpace d q S.size + r < 2 ^ w`, owning `Assn.list a S.encode`,
  `Assn.free h (smallSocietySpace d q S.size + r)`, and `T q S.size` time credits.
* **Postcondition:** returns `v ≤ h + smallSocietySpace d q S.size`, leaves `Assn.list a S.encode`
  and `Assn.free v r` intact, writes `(outPtr, out.length)` at `h, h + 1`, and writes `out` at
  `outPtr ∈ [h + 2, v)` with `IsSocietyAnswer q S out`. -/
def smallSocietySpec (w d : ℕ) (T : ℕ → ℕ → ℕ) : Spec (ℕ × Society × ℕ) where
  pre := fun (q, S, r) args => ⨆ (a : ℕ) (h : ℕ),
    ⌜args = [q, a, S.encode.length, h] ∧ 4 ≤ q ∧ S.IsValid ∧
      a + S.encode.length < 2 ^ w ∧
      h + smallSocietySpace d q S.size + r < 2 ^ w⌝ *
    Assn.list a S.encode * Assn.free h (smallSocietySpace d q S.size + r) * $ (T q S.size : ℤ)
  post := fun (q, S, r) args v => ⨆ (a : ℕ) (h : ℕ) (outPtr : ℕ) (out : List ℕ),
    ⌜args = [q, a, S.encode.length, h] ∧
      h + 2 ≤ outPtr ∧ outPtr + out.length ≤ v ∧
      v ≤ h + smallSocietySpace d q S.size ∧
      IsSocietyAnswer q S out⌝ *
    Assn.list a S.encode *
    (h ↦ outPtr) * (h + 1 ↦ out.length) *
    Assn.block (h + 2) (outPtr - (h + 2)) *
    Assn.list outPtr out *
    Assn.block (outPtr + out.length) (v - (outPtr + out.length)) *
    Assn.free v r

/-- **Module contract of `SmallSociety`**:
one deterministic `Module String` `m` (independent of `q`) that, given `q ≥ 4` and any valid
society `S`, returns an answer satisfying `IsSocietyAnswer q S` in polynomial space
`smallSocietySpace d q S.size` (fixed `d : ℕ`) and time bounded by a computable function
`T : ℕ → ℕ → ℕ` of `q` and `S.size`, with a uniform constant bound on call-stack depth. -/
def SmallSocietyContract : Prop :=
  ∃ (d : ℕ) (T : ℕ → ℕ → ℕ), Computable₂ T ∧
    ∃ (m : Module String) (entry : String),
      m.NoRand ∧ m.names.Nodup ∧ entry ∈ m.names ∧
      (∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
        Meets w p (idx entry) (smallSocietySpec w d T)) ∧
      ∃ D : ℕ, ∀ (w : ℕ) (p : Program) (idx : String → ℕ) (ω : ℕ → Bool) (r : ℕ)
        (args : List Expr) (st : State), m.Placed p idx →
          Wram.DepthOk w p ω D (.call r (idx entry) args) st

end MinorDecomp
