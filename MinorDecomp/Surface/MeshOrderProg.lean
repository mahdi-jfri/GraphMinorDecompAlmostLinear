module

public import MinorDecomp.Surface.MeshOrderMesh
public import MinorDecomp.Drivers.SmallDecompMinorSearch
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The program of the mesh order `M` of Lemma 10.9

Lemma 10.9 of the paper computes, for a fixed nonplanar simple graph `H`, an order `M ≥ 4` such
that the cylindrical mesh of order `M` of every word of length at most `α = choose |V(H)| 2`
whose surface admits `H` contains `H` as a minor. `Nest/Lemma109.lean` takes the least such
order as `surfaceMeshBound H.encode` (`surfaceMeshBound_isLeast`), and `4` when `H` is planar.
This file computes that number on the machine, for a graph `H` given at run time.

The program is a search over `M = 4, 5, …`. For one `M` it scans all words of length at most
`α` (as lists of digits, `1` a handle and `0` a crosscap) and tests each word with `wordTest`:

* the word is too long, or `H` does not embed in its surface (`embedTest`): the word is good;
* otherwise the program writes the mesh of the word (`writeMesh`) and asks the minor search
  `hasMinorSearch` of `Drivers/SmallDecompMinorSearch.lean` whether `H` is a minor of it.

A word is bad (`BadWord`) when its surface admits `H` and its mesh has no `H` minor. The order
`M` is a mesh order exactly when no word is bad (`exists_badWord_iff`). The search stops at the
first such `M`, which is `surfaceMeshBound H.encode`. So the time is a sum over the orders
`4, …, surfaceMeshBound H.encode`, and depends only on `H` (`meshOrderCost`).

* `wordTest_meets`: the word test.
* `meshOrderSpec` and `meshOrder_meets`: the program returns `surfaceMeshBound H.encode`.
-/

@[expose] public section

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Sizes -/

/-- The room kept for the words of the mesh of order `M` of a word of length at most `lim`. -/
def meshCap (lim M : ℕ) : ℕ :=
  2 + 2 * (8 * lim * M * M + 2 * lim * M)

/-- The number of vertices and edges of the mesh of order `M` of a word of Euler genus `g`. -/
def meshSizeOf (g M : ℕ) : ℕ :=
  M * (2 * g * M) + (M * (2 * g * M) + (M - 1) * (2 * g * M) + g * M)

theorem surfaceMesh_size (W : SurfaceWord) (M : ℕ) :
    (surfaceMesh W M).size = meshSizeOf W.eulerGenus M := by
  unfold Graph.size meshSizeOf
  rw [show (surfaceMesh W M).n = M * (W.blockCount * M) from rfl, surfaceMesh_m, blockCount_eq]

theorem eulerGenus_wordOfDigits_le (ds : List ℕ) :
    (wordOfDigits ds).eulerGenus ≤ 2 * ds.length := by
  rw [eulerGenus_wordOfDigits]
  have := List.count_le_length (a := 1) (l := ds)
  wr_omega

theorem encode_length_le_meshCap {ds : List ℕ} {lim M : ℕ} (h : ds.length ≤ lim) :
    (surfaceMesh (wordOfDigits ds) M).encode.length ≤ meshCap lim M := by
  rw [graph_encode_length, surfaceMesh_m, blockCount_eq]
  have hg := eulerGenus_wordOfDigits_le ds
  wr_set g := (wordOfDigits ds).eulerGenus
  have h1 : (M - 1) * (2 * g * M) ≤ M * (2 * g * M) := Nat.mul_le_mul_right _ (Nat.sub_le M 1)
  have h2 : g ≤ 2 * lim := by wr_omega
  have h3 : M * (2 * g * M) ≤ M * (2 * (2 * lim) * M) := by gcongr
  have h4 : g * M ≤ 2 * lim * M := Nat.mul_le_mul_right _ h2
  unfold meshCap
  wr_nlinarith

theorem embedTestCost_mono {n m g g' : ℕ} (h : g ≤ g') :
    embedTestCost n m g ≤ embedTestCost n m g' := by
  unfold embedTestCost
  have hB : 4 * (n + m + g + 1) ≤ 4 * (n + m + g' + 1) := by wr_omega
  have hR := embedRoundCost_mono (n := n) (m := m) hB (by wr_omega)
  have := Nat.mul_le_mul (Nat.add_le_add_right hR 10) hB
  wr_omega

theorem embedSpace_mono {n m g g' : ℕ} (h : g ≤ g') : embedSpace n m g ≤ embedSpace n m g' := by
  unfold embedSpace
  wr_omega

theorem le_meshCap {lim M : ℕ} (h : 1 ≤ lim) : M ≤ meshCap lim M := by
  unfold meshCap
  have : M ≤ 2 * lim * M := by wr_nlinarith
  wr_omega

theorem meshCap_mono {lim M M' : ℕ} (h : M ≤ M') : meshCap lim M ≤ meshCap lim M' := by
  unfold meshCap
  gcongr

/-! ## Blocks -/

/-- The work block of the minor search is whole again after the search. -/
theorem block_rejoin (work n sp : ℕ) (ws : List ℕ) (h : n + ws.length ≤ sp) :
    Assn.block work n * Assn.list (work + n) ws *
      Assn.block (work + n + ws.length) (sp - (n + ws.length)) ≤ Assn.block work sp := by
  have h1 : Assn.list (work + n) ws ≤ Assn.block (work + n) ws.length := Assn.list_le_block rfl
  have h2 : Assn.block (work + n) ws.length *
      Assn.block (work + n + ws.length) (sp - (n + ws.length)) =
      Assn.block (work + n) (sp - n) := by
    rw [← Assn.block_add]; congr 1; wr_omega
  have h3 : Assn.block work n * Assn.block (work + n) (sp - n) = Assn.block work sp := by
    rw [← Assn.block_add]; congr 1; wr_omega
  calc Assn.block work n * Assn.list (work + n) ws *
        Assn.block (work + n + ws.length) (sp - (n + ws.length))
      ≤ Assn.block work n * Assn.block (work + n) ws.length *
          Assn.block (work + n + ws.length) (sp - (n + ws.length)) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl h1) le_rfl
    _ = Assn.block work n * (Assn.block (work + n) ws.length *
          Assn.block (work + n + ws.length) (sp - (n + ws.length))) := mul_assoc _ _ _
    _ = Assn.block work n * Assn.block (work + n) (sp - n) := by rw [h2]
    _ = Assn.block work sp := h3

/-- A block in four parts. -/
theorem block_four {a b c d : ℕ} (n₁ n₂ n₃ n₄ : ℕ) (hb : b = a + n₁) (hc : c = b + n₂)
    (hd : d = c + n₃) :
    Assn.block a (n₁ + (n₂ + (n₃ + n₄))) =
      Assn.block a n₁ * Assn.block b n₂ * Assn.block c n₃ * Assn.block d n₄ := by
  subst hb hc hd
  rw [Assn.block_add, Assn.block_add, Assn.block_add]
  simp only [mul_assoc]

/-- A block in three parts. -/
theorem block_three {a b c : ℕ} (n₁ n₂ n₃ : ℕ) (hb : b = a + n₁) (hc : c = b + n₂) :
    Assn.block a (n₁ + (n₂ + n₃)) = Assn.block a n₁ * Assn.block b n₂ * Assn.block c n₃ := by
  subst hb hc
  rw [Assn.block_add, Assn.block_add]
  simp only [mul_assoc]

/-! ## The word test -/

/-- The pointers and the sizes that the word test reads from its record. -/
structure WordData (w : ℕ) where
  H : Graph
  M : ℕ
  lim : ℕ
  hPtr : ℕ
  ework : ℕ
  mPtr : ℕ
  hS : H.IsSimple
  hM : 4 ≤ M
  hw : 4 < 2 ^ w
  hh : hPtr + H.encode.length < 2 ^ w
  he : ework + embedSpace H.n H.m (2 * lim) + 1 < 2 ^ w
  hm : mPtr + meshCap lim M + hasMinorSearchSpace H.size (meshCap lim M) + 1 < 2 ^ w

/-- The record at `info`, the graph `H`, and the work blocks of the word test. -/
def wordFrame {w : ℕ} (d : WordData w) (info : ℕ) : Assn :=
  ⌜info + 6 < 2 ^ w⌝ *
  Assn.list info [d.hPtr, d.M, d.lim, d.ework, d.mPtr, d.mPtr + meshCap d.lim d.M] *
  Assn.list d.hPtr d.H.encode * Assn.block d.ework (embedSpace d.H.n d.H.m (2 * d.lim)) *
  Assn.block d.mPtr (meshCap d.lim d.M) *
  Assn.block (d.mPtr + meshCap d.lim d.M) (hasMinorSearchSpace d.H.size (meshCap d.lim d.M))

/-- The word of the digits `ds` is short, its surface admits `H`, and its mesh of order `M` does
not contain `H` as a minor. -/
def BadWord (H : Graph) (M lim : ℕ) (ds : List ℕ) : Prop :=
  ds.length ≤ lim ∧
    H.EmbedsIn (wordOfDigits ds).eulerChar ((wordOfDigits ds).isOrientable = true) ∧
    ¬ H.HasMinor (surfaceMesh (wordOfDigits ds) M)

/-- The time of the word test. -/
def wordTestCost (H : Graph) (lim M : ℕ) : ℕ :=
  25 * lim + embedTestCost H.n H.m (2 * lim) + 60 * meshCap lim M + (80 * M + 130) * lim +
    (∑ g ∈ Finset.range (2 * lim + 1), hasMinorSearchTime H.size (meshSizeOf g M)) + 400

/-- Test whether the word of the digits at `a` is bad: its surface admits `H` (with
`embedTest`), and `H` is not a minor of its mesh (with `hasMinorSearch`). -/
wram_def wordTest (count embed mesh minor : ℕ) (info, a, len) {
  hPtr := mem[info]
  m := mem[info + 1]
  lim := mem[info + 2]
  ework := mem[info + 3]
  mPtr := mem[info + 4]
  mwork := mem[info + 5]
  if lim < len { return 0 }
  s := count(a, len)
  g := len + s
  ori := s == len
  e := embed(hPtr, g, ori, ework)
  if e == 0 { return 0 }
  t := mesh(a, len, g, m, mPtr)
  r := minor(hPtr, mPtr, mwork)
  if r == 0 { return 1 }
  return 0
}

theorem wordTest_meets {w : ℕ} {p : Program} {f count embed mesh minor : ℕ}
    (hp : p.procs[f]? = some (wordTest count embed mesh minor))
    (hCount : Meets w p count (countOnesSpec w)) (hEmbed : Meets w p embed (embedTestSpec w))
    (hMesh : Meets w p mesh (writeMeshSpec w)) (hMinor : Meets w p minor (hasMinorSearchSpec w)) :
    Meets w p f (depthCandidateSpec w (wordFrame (w := w)) (fun d ws => BadWord d.H d.M d.lim ws)
      (fun d _ => wordTestCost d.H d.lim d.M)) := by
  sep_enter ⟨d, info, ds⟩ with ha
  sep_apply (show wordFrame d info = ⌜info + 6 < 2 ^ w⌝ *
    Assn.list info [d.hPtr, d.M, d.lim, d.ework, d.mPtr, d.mPtr + meshCap d.lim d.M] *
    Assn.list d.hPtr d.H.encode * Assn.block d.ework (embedSpace d.H.n d.H.m (2 * d.lim)) *
    Assn.block d.mPtr (meshCap d.lim d.M) *
    Assn.block (d.mPtr + meshCap d.lim d.M) (hasMinorSearchSpace d.H.size (meshCap d.lim d.M))
    from rfl)
  have hinfo : info + 6 < 2 ^ w := by assumption
  have hdS := d.hS
  have hdM := d.hM
  have hdw := d.hw
  have hdh := d.hh
  have hde := d.he
  have hdm := d.hm
  have hcost0 : (300 : ℤ) ≤ wordTestCost d.H d.lim d.M := by
    have : 300 ≤ wordTestCost d.H d.lim d.M := by unfold wordTestCost; wr_omega
    exact_mod_cast this
  sep_step
  simp only [List.getElem_cons_zero] at hhPtr
  subst hhPtr
  sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hm
  subst hm
  sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlim
  subst hlim
  sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hework
  subst hework
  sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hmPtr
  subst hmPtr
  sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hmwork
  subst hmwork
  sep_step
  · sep_run
    · unfold wordFrame; sep_entail
    · exact ⟨fun h => by wr_omega, fun h => absurd h.1 (by wr_omega)⟩
  · have hlen : ds.length ≤ d.lim := by wr_omega
    have hcnt := List.count_le_length (a := 1) (l := ds)
    have hEsp : 2 * d.lim ≤ embedSpace d.H.n d.H.m (2 * d.lim) := by unfold embedSpace; wr_omega
    have hgE : ds.length + ds.count 1 = (wordOfDigits ds).eulerGenus :=
      (eulerGenus_wordOfDigits ds).symm
    have hgle : (wordOfDigits ds).eulerGenus ≤ 2 * d.lim :=
      (eulerGenus_wordOfDigits_le ds).trans (by wr_omega)
    have hori' : (if ds.count 1 = ds.length then 1 else 0) =
        (wordOfDigits ds).isOrientable.toNat := by
      rw [isOrientable_wordOfDigits]
      by_cases h : ds.count 1 = ds.length
      · rw [show (ds.count 1 == ds.length) = true from beq_iff_eq.mpr h]; simp [h]
      · rw [show (ds.count 1 == ds.length) = false from beq_false_of_ne h]; simp [h]
    sep_step
    sep_step from ds
    sep_step
    have hg' := hg.trans hgE
    subst hg'
    sep_step
    have hori2 := hori.trans hori'
    subst hori2
    -- the embedding test
    have hsp := embedSpace_mono (n := d.H.n) (m := d.H.m) hgle
    have hsplitE : Assn.block d.ework (embedSpace d.H.n d.H.m (2 * d.lim)) =
        Assn.block d.ework (embedSpace d.H.n d.H.m (wordOfDigits ds).eulerGenus) *
        Assn.block (d.ework + embedSpace d.H.n d.H.m (wordOfDigits ds).eulerGenus)
          (embedSpace d.H.n d.H.m (2 * d.lim) -
            embedSpace d.H.n d.H.m (wordOfDigits ds).eulerGenus) := by
      rw [← Assn.block_add]; congr 1; wr_omega
    sep_apply hsplitE
    have hV : d.H.IsValid := hdS.1
    sep_step from (d.H, (wordOfDigits ds).eulerGenus, (wordOfDigits ds).isOrientable)
      with he1 he2
    sep_apply hsplitE.symm
    -- the cost facts
    have hencle : (surfaceMesh (wordOfDigits ds) d.M).encode.length ≤ meshCap d.lim d.M :=
      encode_length_le_meshCap hlen
    have hm2 := graph_encode_length (surfaceMesh (wordOfDigits ds) d.M)
    have hnm := surfaceMesh_n_le_m (wordOfDigits ds) d.M
    have hsize : (surfaceMesh (wordOfDigits ds) d.M).size ≤ meshCap d.lim d.M := by
      unfold Graph.size; wr_omega
    have hcE := embedTestCost_mono (n := d.H.n) (m := d.H.m) hgle
    have hcM : 60 * (surfaceMesh (wordOfDigits ds) d.M).m + (80 * d.M + 130) * ds.length + 200 ≤
        60 * meshCap d.lim d.M + (80 * d.M + 130) * d.lim + 200 := by
      have := Nat.mul_le_mul_left (80 * d.M + 130) hlen
      wr_omega
    have hcT : hasMinorSearchTime d.H.size (surfaceMesh (wordOfDigits ds) d.M).size ≤
        ∑ g ∈ Finset.range (2 * d.lim + 1), hasMinorSearchTime d.H.size (meshSizeOf g d.M) := by
      rw [surfaceMesh_size]
      exact Finset.single_le_sum (f := fun g => hasMinorSearchTime d.H.size (meshSizeOf g d.M))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by wr_omega))
    have hWC : (wordTestCost d.H d.lim d.M : ℤ) = 25 * d.lim +
        embedTestCost d.H.n d.H.m (2 * d.lim) +
        60 * meshCap d.lim d.M + (80 * d.M + 130) * d.lim +
        (∑ g ∈ Finset.range (2 * d.lim + 1), hasMinorSearchTime d.H.size (meshSizeOf g d.M) : ℕ) +
        400 := by
      unfold wordTestCost; push_cast; ring
    have hcE' : (embedTestCost d.H.n d.H.m (wordOfDigits ds).eulerGenus : ℤ) ≤
        embedTestCost d.H.n d.H.m (2 * d.lim) := by exact_mod_cast hcE
    have hcM' : ((60 * (surfaceMesh (wordOfDigits ds) d.M).m + (80 * d.M + 130) * ds.length +
        200 : ℕ) : ℤ) ≤ 60 * meshCap d.lim d.M + (80 * d.M + 130) * d.lim + 200 := by
      exact_mod_cast hcM
    have hcT' : (hasMinorSearchTime d.H.size (surfaceMesh (wordOfDigits ds) d.M).size : ℤ) ≤
        (∑ g ∈ Finset.range (2 * d.lim + 1),
          hasMinorSearchTime d.H.size (meshSizeOf g d.M) : ℕ) := by
      exact_mod_cast hcT
    have hlenZ : (ds.length : ℤ) ≤ d.lim := by exact_mod_cast hlen
    sep_step
    · sep_run
      all_goals first
        | (unfold wordFrame; sep_entail)
        | exact ⟨fun h => by wr_omega, fun h => absurd (he2.mpr h.2.1) (by wr_omega)⟩
    · have he : e = 1 := by wr_omega
      have hemb := he2.mp he
      sep_step
      have hsplitM : Assn.block d.mPtr (meshCap d.lim d.M) =
          Assn.block d.mPtr (surfaceMesh (wordOfDigits ds) d.M).encode.length *
          Assn.block (d.mPtr + (surfaceMesh (wordOfDigits ds) d.M).encode.length)
            (meshCap d.lim d.M - (surfaceMesh (wordOfDigits ds) d.M).encode.length) := by
        rw [← Assn.block_add]; congr 1; wr_omega
      sep_apply hsplitM
      have hmfit : d.mPtr + (surfaceMesh (wordOfDigits ds) d.M).encode.length < 2 ^ w := by
        wr_omega
      sep_step from (ds, d.M)
      have hGS := surfaceMesh_isSimple (wordOfDigits ds) (M := d.M) (by wr_omega)
      have hmsp : hasMinorSearchSpace d.H.size (surfaceMesh (wordOfDigits ds) d.M).size ≤
          hasMinorSearchSpace d.H.size (meshCap d.lim d.M) := by
        unfold hasMinorSearchSpace; wr_omega
      have hsplitS : Assn.block (d.mPtr + meshCap d.lim d.M)
          (hasMinorSearchSpace d.H.size (meshCap d.lim d.M)) =
          Assn.block (d.mPtr + meshCap d.lim d.M)
            (hasMinorSearchSpace d.H.size (surfaceMesh (wordOfDigits ds) d.M).size) *
          Assn.block (d.mPtr + meshCap d.lim d.M +
              hasMinorSearchSpace d.H.size (surfaceMesh (wordOfDigits ds) d.M).size)
            (hasMinorSearchSpace d.H.size (meshCap d.lim d.M) -
              hasMinorSearchSpace d.H.size (surfaceMesh (wordOfDigits ds) d.M).size) := by
        rw [← Assn.block_add]; congr 1; wr_omega
      sep_apply hsplitS
      sep_step from (d.H, surfaceMesh (wordOfDigits ds) d.M) with hws hr0 hrne
      have hre : Assn.block (d.mPtr + meshCap d.lim d.M)
            (4 + 2 * (surfaceMesh (wordOfDigits ds) d.M).n) *
          Assn.list (d.mPtr + meshCap d.lim d.M + 4 +
            2 * (surfaceMesh (wordOfDigits ds) d.M).n) ws *
          Assn.block (d.mPtr + meshCap d.lim d.M + 4 + 2 * (surfaceMesh (wordOfDigits ds) d.M).n +
              ws.length)
            (hasMinorSearchSpace d.H.size (surfaceMesh (wordOfDigits ds) d.M).size -
              (4 + 2 * (surfaceMesh (wordOfDigits ds) d.M).n + ws.length)) ≤
          Assn.block (d.mPtr + meshCap d.lim d.M)
            (hasMinorSearchSpace d.H.size (surfaceMesh (wordOfDigits ds) d.M).size) := by
        have hle : 4 + 2 * (surfaceMesh (wordOfDigits ds) d.M).n + ws.length ≤
            hasMinorSearchSpace d.H.size (surfaceMesh (wordOfDigits ds) d.M).size := by
          unfold hasMinorSearchSpace minorWordBound Graph.size at *; wr_omega
        simpa only [Nat.add_assoc] using block_rejoin (d.mPtr + meshCap d.lim d.M)
          (4 + 2 * (surfaceMesh (wordOfDigits ds) d.M).n)
          (hasMinorSearchSpace d.H.size (surfaceMesh (wordOfDigits ds) d.M).size) ws hle
      sep_apply hre
      sep_apply hsplitS.symm
      sep_apply (Assn.list_le_block (a := d.mPtr)
        (rfl : (surfaceMesh (wordOfDigits ds) d.M).encode.length = _))
      sep_apply hsplitM.symm
      sep_step
      · sep_run
        all_goals first
          | (unfold wordFrame; sep_entail)
          | exact ⟨fun _ => ⟨hlen, hemb, hr0.mp (by assumption)⟩, fun _ => rfl⟩
      · sep_step
        sep_run
        all_goals first
          | (unfold wordFrame; sep_entail)
          | exact ⟨fun h => by wr_omega, fun h => absurd (hr0.mpr h.2.2) (by assumption)⟩

/-- For `M ≥ 4`, a bad word of length at most `Nat.choose H.n 2` exists exactly when `M` is not a
mesh order of `H`. -/
theorem exists_badWord_iff {H : Graph} {M : ℕ} (hM : 4 ≤ M) :
    (∃ ws : List ℕ, ws.length ≤ H.n.choose 2 ∧ (∀ v ∈ ws, v < 2) ∧
      BadWord H M (H.n.choose 2) ws) ↔ ¬ IsMeshOrder H M := by
  constructor
  · rintro ⟨ws, hl, -, -, he, hn⟩ ⟨_, hall⟩
    exact hn (hall _ (by rw [wordOfDigits, List.length_map]; exact hl) he)
  · intro h
    have h' : ¬ ∀ W : SurfaceWord, W.length ≤ H.n.choose 2 →
        H.EmbedsIn W.eulerChar (W.isOrientable = true) → H.HasMinor (surfaceMesh W M) :=
      fun hall => h ⟨hM, hall⟩
    simp only [not_forall] at h'
    obtain ⟨W, hW, he, hn⟩ := h'
    refine ⟨digitsOfWord W, by rw [length_digitsOfWord]; exact hW, digitsOfWord_lt W, ?_⟩
    rw [BadWord, wordOfDigits_digitsOfWord, length_digitsOfWord]
    exact ⟨hW, he, hn⟩

/-! ## The search over the orders -/

/-- The workspace of `meshOrder`. -/
def meshOrderSpace (H : Graph) : ℕ :=
  smallPlanarTestSpace H.size + 6 + H.n.choose 2 + embedSpace H.n H.m (2 * H.n.choose 2) +
    (meshCap (H.n.choose 2) (surfaceMeshBound H.encode) +
      hasMinorSearchSpace H.size (meshCap (H.n.choose 2) (surfaceMeshBound H.encode)))

/-- The time of one round of `meshOrder`: the test of all words for one order `M`. -/
def meshRoundCost (H : Graph) (M : ℕ) : ℕ :=
  (scanDepthRoundCost (wordTestCost H (H.n.choose 2) M) (H.n.choose 2) 2 + 15) *
    (H.n.choose 2 + 1) + 100

/-- The time of `meshOrder`. It depends only on `H`. -/
def meshOrderCost (H : Graph) : ℕ :=
  smallPlanarTestTime H.size +
    (∑ M ∈ Finset.Ico 4 (surfaceMeshBound H.encode + 1), meshRoundCost H M) + 300

/-- Compute the mesh order `M` of Lemma 10.9: return `4` when `H` is planar, and otherwise the
least `M ≥ 4` for which no word is bad. -/
wram_def meshOrder (planar scanL : ℕ) (hPtr, work) {
  r := planar(hPtr, work)
  if r == 1 { return 4 }
  hn := mem[hPtr]
  hm := mem[hPtr + 1]
  lim := hn * (hn - 1) / 2
  info := work + 59 + 4 * (hn + hm)
  digits := info + 6
  ework := digits + lim
  bb := 4 * (hn + hm + 2 * lim + 1)
  mPtr := ework + 10 * bb + hn + hm + 10
  mem[info] := hPtr
  mem[info + 1] := 4
  mem[info + 2] := lim
  mem[info + 3] := ework
  mem[info + 4] := mPtr
  mem[info + 5] := mPtr + 2 + 2 * (8 * lim * 4 * 4 + 2 * lim * 4)
  m := 4
  live := 1
  while live == 1 {
    b := scanL(info, digits, lim, 2)
    if b == 0 { return m }
    m := m + 1
    mem[info + 1] := m
    mem[info + 5] := mPtr + 2 + 2 * (8 * lim * m * m + 2 * lim * m)
    live := 1
  }
  return 0
}

/-- `meshOrder` returns `surfaceMeshBound H.encode` (Lemma 10.9) for every simple graph `H`. -/
def meshOrderSpec (w : ℕ) : Spec Graph where
  pre := fun H args => ⨆ (hPtr : ℕ) (work : ℕ),
    ⌜args = [hPtr, work] ∧ H.IsSimple ∧ 22 < 2 ^ w ∧ hPtr + H.encode.length < 2 ^ w ∧
      work + meshOrderSpace H + 1 < 2 ^ w⌝ *
    Assn.list hPtr H.encode * Assn.block work (meshOrderSpace H) * $ (meshOrderCost H : ℤ)
  post := fun H args r => ⨆ (hPtr : ℕ) (work : ℕ),
    ⌜args = [hPtr, work] ∧ r = surfaceMeshBound H.encode⌝ *
    Assn.list hPtr H.encode * Assn.block work (meshOrderSpace H)

theorem meshOrder_meets {w : ℕ} {p : Program} {f planar scanL : ℕ}
    (hp : p.procs[f]? = some (meshOrder planar scanL))
    (hPlanar : Meets w p planar (smallPlanarTestSpec w))
    (hScan : Meets w p scanL (scanDepthLengthsSpec w (wordFrame (w := w))
      (fun d ws => BadWord d.H d.M d.lim ws) (fun d => wordTestCost d.H d.lim d.M))) :
    Meets w p f (meshOrderSpec w) := by
  sep_enter H with hS hw hh hwork
  have hsp : meshOrderSpace H = smallPlanarTestSpace H.size + (6 + (H.n.choose 2 +
      (embedSpace H.n H.m (2 * H.n.choose 2) +
      (meshCap (H.n.choose 2) (surfaceMeshBound H.encode) +
        hasMinorSearchSpace H.size (meshCap (H.n.choose 2) (surfaceMeshBound H.encode)))))) := by
    unfold meshOrderSpace; wr_omega
  sep_apply (show Assn.block work (meshOrderSpace H) =
      Assn.block work (smallPlanarTestSpace H.size) *
      Assn.block (work + smallPlanarTestSpace H.size) (6 + (H.n.choose 2 +
      (embedSpace H.n H.m (2 * H.n.choose 2) +
      (meshCap (H.n.choose 2) (surfaceMeshBound H.encode) +
        hasMinorSearchSpace H.size (meshCap (H.n.choose 2) (surfaceMeshBound H.encode)))))) by
    rw [hsp, Assn.block_add])
  unfold meshOrderCost
  sep_step from H with hr01 hrP
  sep_step
  · have h4 := surfaceMeshBound_of_planar hS (hrP.mp hcond)
    sep_apply (show Assn.block work (smallPlanarTestSpace H.size) *
        Assn.block (work + smallPlanarTestSpace H.size) (6 + (H.n.choose 2 +
        (embedSpace H.n H.m (2 * H.n.choose 2) +
        (meshCap (H.n.choose 2) (surfaceMeshBound H.encode) +
          hasMinorSearchSpace H.size (meshCap (H.n.choose 2) (surfaceMeshBound H.encode)))))) =
        Assn.block work (meshOrderSpace H) by rw [hsp, ← Assn.block_add])
    sep_run
  · have hnp : ¬ H.EmbedsIn 2 True := fun h => hcond (hrP.mpr h)
    obtain ⟨hMbGood, hMbLeast⟩ := surfaceMeshBound_isLeast hS hnp
    have hMb4 : 4 ≤ surfaceMeshBound H.encode := hMbGood.1
    have hnn : H.n * (H.n - 1) = 2 * H.n.choose 2 := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self H.n).two_dvd]
    have hPS : smallPlanarTestSpace H.size = 59 + 4 * (H.n + H.m) := by
      unfold smallPlanarTestSpace hasMinorSearchSpace Graph.size; wr_omega
    have hES : embedSpace H.n H.m (2 * H.n.choose 2) =
        10 * (4 * (H.n + H.m + 2 * H.n.choose 2 + 1)) + H.n + H.m + 10 := by
      unfold embedSpace; wr_omega
    have hlen2 : 2 ≤ H.encode.length := by rw [graph_encode_length]; wr_omega
    have hH0 : H.encode[0]'(by wr_omega) = H.n := rfl
    have hH1 : H.encode[1]'(by wr_omega) = H.m := rfl
    sep_step
    sep_step
    have hhn' := hhn.trans hH0
    subst hhn'
    sep_step
    have hhm' := hhm.trans hH1
    subst hhm'
    sep_step
    have hlim' : lim = H.n.choose 2 := hlim.trans (Nat.choose_two_right _).symm
    subst hlim'
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    subst hmPtr
    subst hbb
    subst hework
    subst hinfo
    generalize hIdef : work + 59 + 4 * (H.n + H.m) = I at *
    generalize hEdef : I + 6 + H.n.choose 2 = E at *
    generalize hPdef :
      E + 10 * (4 * (H.n + H.m + 2 * H.n.choose 2 + 1)) + H.n + H.m + 10 = P at *
    generalize hMbdef : surfaceMeshBound H.encode = Mb at *
    have hEP : P = E + embedSpace H.n H.m (2 * H.n.choose 2) := by rw [hES]; wr_omega
    sep_apply (show Assn.block (work + smallPlanarTestSpace H.size) (6 + (H.n.choose 2 +
        (embedSpace H.n H.m (2 * H.n.choose 2) + (meshCap (H.n.choose 2) Mb +
          hasMinorSearchSpace H.size (meshCap (H.n.choose 2) Mb))))) =
        Assn.block I 6 * Assn.block (I + 6) (H.n.choose 2) *
          Assn.block E (embedSpace H.n H.m (2 * H.n.choose 2)) *
          Assn.block P (meshCap (H.n.choose 2) Mb +
            hasMinorSearchSpace H.size (meshCap (H.n.choose 2) Mb)) by
      rw [show work + smallPlanarTestSpace H.size = I by wr_omega]
      exact block_four _ _ _ _ rfl hEdef.symm hEP)
    sep_apply (show Assn.block I 6 = ⨆ ys : List ℕ, ⌜ys.length = 6⌝ * Assn.list I ys from rfl)
    have hys : ys.length = 6 := by assumption
    have hcap4 := meshCap_mono (lim := H.n.choose 2) hMb4
    have hP : P + meshCap (H.n.choose 2) Mb +
        hasMinorSearchSpace H.size (meshCap (H.n.choose 2) Mb) + 1 < 2 ^ w := by
      unfold meshOrderSpace at hwork; rw [hPS, hMbdef] at hwork; wr_omega
    have hcap4' : meshCap (H.n.choose 2) 4 =
        2 + 2 * (8 * H.n.choose 2 * 4 * 4 + 2 * H.n.choose 2 * 4) := rfl
    have hLe : 2 * H.n.choose 2 ≤ embedSpace H.n H.m (2 * H.n.choose 2) := by
      unfold embedSpace; wr_omega
    have hL1 : 1 ≤ H.n.choose 2 := by
      have := nonplanar_simple_bounds hS hnp
      wr_omega
    have hMbcap : Mb ≤ meshCap (H.n.choose 2) Mb := le_meshCap hL1
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    have hys6 : ((((((ys.set 0 hPtr).set 1 4).set 2 (H.n.choose 2)).set 3 E).set 4 P).set 5
        (P + 2 + 2 * (8 * H.n.choose 2 * 4 * 4 + 2 * H.n.choose 2 * 4))) =
        [hPtr, 4, H.n.choose 2, E, P, P + meshCap (H.n.choose 2) 4] := by
      match ys, hys with
      | [_, _, _, _, _, _], _ => simp only [List.set, hcap4', Nat.add_assoc]
    sep_apply (show Assn.list I ((((((ys.set 0 hPtr).set 1 4).set 2 (H.n.choose 2)).set 3
        E).set 4 P).set 5 (P + 2 + 2 * (8 * H.n.choose 2 * 4 * 4 + 2 * H.n.choose 2 * 4))) =
        Assn.list I [hPtr, 4, H.n.choose 2, E, P, P + meshCap (H.n.choose 2) 4] by rw [hys6])
    sep_step
    sep_step
    have hjoin : Assn.block work (smallPlanarTestSpace H.size) *
        (Assn.block I 6 * Assn.block (I + 6) (H.n.choose 2) *
          Assn.block E (embedSpace H.n H.m (2 * H.n.choose 2)) *
          Assn.block P (meshCap (H.n.choose 2) Mb +
            hasMinorSearchSpace H.size (meshCap (H.n.choose 2) Mb))) =
        Assn.block work (meshOrderSpace H) := by
      conv_rhs => rw [hsp, Assn.block_add]
      rw [← block_four 6 (H.n.choose 2) (embedSpace H.n H.m (2 * H.n.choose 2))
        (meshCap (H.n.choose 2) Mb + hasMinorSearchSpace H.size (meshCap (H.n.choose 2) Mb))
        rfl hEdef.symm hEP, show work + smallPlanarTestSpace H.size = I by wr_omega]
    sep_while (fun st : ℕ × ℕ =>
      ⟨[hPtr, work, r, H.n, H.m, H.n.choose 2, I, I + 6, E,
          4 * (H.n + H.m + 2 * H.n.choose 2 + 1), P, st.1, 1, st.2],
        4 ≤ st.1 ∧ st.1 ≤ Mb,
        (∑ M ∈ Finset.Ico st.1 (Mb + 1), meshRoundCost H M) + 10,
        [Assn.list I [hPtr, st.1, H.n.choose 2, E, P, P + meshCap (H.n.choose 2) st.1],
          Assn.block (I + 6) (H.n.choose 2), Assn.block E (embedSpace H.n H.m (2 * H.n.choose 2)),
          Assn.block P (meshCap (H.n.choose 2) Mb +
            hasMinorSearchSpace H.size (meshCap (H.n.choose 2) Mb)),
          Assn.list hPtr H.encode, Assn.block work (smallPlanarTestSpace H.size)]⟩)
      (fun st => Mb + 1 - st.1) from (4, 0) with ⟨mo, oldB⟩
    · have hcapM := meshCap_mono (lim := H.n.choose 2) hinv_1
      have hRM : meshCap (H.n.choose 2) mo +
          hasMinorSearchSpace H.size (meshCap (H.n.choose 2) mo) ≤
          meshCap (H.n.choose 2) Mb + hasMinorSearchSpace H.size (meshCap (H.n.choose 2) Mb) := by
        unfold hasMinorSearchSpace; wr_omega
      have hsplitR : Assn.block P (meshCap (H.n.choose 2) Mb +
            hasMinorSearchSpace H.size (meshCap (H.n.choose 2) Mb)) =
          Assn.block P (meshCap (H.n.choose 2) mo) *
          Assn.block (P + meshCap (H.n.choose 2) mo)
            (hasMinorSearchSpace H.size (meshCap (H.n.choose 2) mo)) *
          Assn.block (P + meshCap (H.n.choose 2) mo +
              hasMinorSearchSpace H.size (meshCap (H.n.choose 2) mo))
            (meshCap (H.n.choose 2) Mb + hasMinorSearchSpace H.size (meshCap (H.n.choose 2) Mb) -
              (meshCap (H.n.choose 2) mo +
                hasMinorSearchSpace H.size (meshCap (H.n.choose 2) mo))) := by
        conv_lhs => rw [show meshCap (H.n.choose 2) Mb +
            hasMinorSearchSpace H.size (meshCap (H.n.choose 2) Mb) =
            meshCap (H.n.choose 2) mo + (hasMinorSearchSpace H.size (meshCap (H.n.choose 2) mo) +
              (meshCap (H.n.choose 2) Mb +
                hasMinorSearchSpace H.size (meshCap (H.n.choose 2) Mb) -
              (meshCap (H.n.choose 2) mo +
                hasMinorSearchSpace H.size (meshCap (H.n.choose 2) mo))))
          by wr_omega]
        exact block_three _ _ _ rfl rfl
      sep_apply hsplitR
      have hd1 : 4 < 2 ^ w := by wr_omega
      have hd2 : E + embedSpace H.n H.m (2 * H.n.choose 2) + 1 < 2 ^ w := by wr_omega
      have hd3 : P + meshCap (H.n.choose 2) mo +
          hasMinorSearchSpace H.size (meshCap (H.n.choose 2) mo) + 1 < 2 ^ w := by wr_omega
      let d : WordData w := ⟨H, mo, H.n.choose 2, hPtr, E, P, hS, hinv, hd1, hh, hd2, hd3⟩
      sep_apply (show Assn.list I [hPtr, mo, H.n.choose 2, E, P, P + meshCap (H.n.choose 2) mo] *
          Assn.list hPtr H.encode * Assn.block E (embedSpace H.n H.m (2 * H.n.choose 2)) *
          Assn.block P (meshCap (H.n.choose 2) mo) *
          Assn.block (P + meshCap (H.n.choose 2) mo)
            (hasMinorSearchSpace H.size (meshCap (H.n.choose 2) mo)) ≤ wordFrame d I by
        unfold wordFrame; sep_entail)
      sep_step from (d, I, H.n.choose 2, 2) with hb1 hbiff
      sep_apply (show wordFrame d I = ⌜I + 6 < 2 ^ w⌝ *
          Assn.list I [hPtr, mo, H.n.choose 2, E, P, P + meshCap (H.n.choose 2) mo] *
          Assn.list hPtr H.encode * Assn.block E (embedSpace H.n H.m (2 * H.n.choose 2)) *
          Assn.block P (meshCap (H.n.choose 2) mo) *
          Assn.block (P + meshCap (H.n.choose 2) mo)
            (hasMinorSearchSpace H.size (meshCap (H.n.choose 2) mo)) from rfl)
      sep_apply hsplitR.symm
      have hbad := exists_badWord_iff (H := H) hinv
      have hsumE : (∑ M ∈ Finset.Ico mo (Mb + 1), meshRoundCost H M) = meshRoundCost H mo +
          ∑ M ∈ Finset.Ico (mo + 1) (Mb + 1), meshRoundCost H M :=
        Finset.sum_eq_sum_Ico_succ_bot (by wr_omega) _
      have hround : meshRoundCost H mo = (scanDepthRoundCost (wordTestCost d.H d.lim d.M)
          (H.n.choose 2) 2 + 15) * (H.n.choose 2 + 1) + 40 + 60 := rfl
      have hrec6 : [hPtr, mo, H.n.choose 2, E, P, P + meshCap (H.n.choose 2) mo].length = 6 := rfl
      sep_step
      · have hgood : IsMeshOrder H mo := by
          by_contra hc
          have := hbiff.mpr (hbad.mpr hc)
          wr_omega
        have hle := hMbLeast hgood
        sep_apply (Assn.list_le_block (a := I) hrec6)
        sep_apply hjoin
        sep_run
      · have hb : b = 1 := by wr_omega
        have hnot : ¬ IsMeshOrder H mo := hbad.mp (hbiff.mp hb)
        have hlt : mo < Mb := by
          rcases Nat.lt_or_eq_of_le hinv_1 with h | h
          · exact h
          · exact absurd (h ▸ hMbGood) hnot
        have hcapM1 := meshCap_mono (lim := H.n.choose 2) (show mo + 1 ≤ Mb by wr_omega)
        have hcap1' : meshCap (H.n.choose 2) (mo + 1) = 2 + 2 * (8 * H.n.choose 2 * (mo + 1) *
            (mo + 1) + 2 * H.n.choose 2 * (mo + 1)) := rfl
        have hm1 : 8 * H.n.choose 2 * (mo + 1) ≤ 8 * H.n.choose 2 * (mo + 1) * (mo + 1) :=
          Nat.le_mul_of_pos_right _ (by wr_omega)
        have hm2 : 8 * H.n.choose 2 ≤ 8 * H.n.choose 2 * (mo + 1) :=
          Nat.le_mul_of_pos_right _ (by wr_omega)
        have hm3 : 2 * H.n.choose 2 ≤ 2 * H.n.choose 2 * (mo + 1) :=
          Nat.le_mul_of_pos_right _ (by wr_omega)
        sep_step
        sep_step
        sep_step
        sep_step
        sep_apply (show Assn.list I (([hPtr, mo, H.n.choose 2, E, P,
            P + meshCap (H.n.choose 2) mo].set 1 (mo + 1)).set 5
            (P + 2 + 2 * (8 * H.n.choose 2 * (mo + 1) * (mo + 1) + 2 * H.n.choose 2 * (mo + 1)))) =
            Assn.list I [hPtr, mo + 1, H.n.choose 2, E, P, P + meshCap (H.n.choose 2) (mo + 1)] by
          simp only [List.set, hcap1', Nat.add_assoc])
        sep_step

end MinorDecomp
