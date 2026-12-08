module

public import MinorDecomp.Nest.CylGrid
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Count
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# Surface words, cylindrical surface meshes, and paired-word normalization

This file defines the surface words and cylindrical meshes of **Lemma 10.9**
(`\label{lem:surface-constants}`, Section 10) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026), and proves the pure combinatorial paired-word normalization theorem used in its proof:

* `SurfaceLetter` (`handle` or `crosscap`) and `SurfaceWord := List SurfaceLetter`.
* `SurfaceWord.eulerGenus`, `SurfaceWord.eulerChar`, `SurfaceWord.isOrientable`,
  `SurfaceWord.blockCount`, `surfaceWordPairs`, and `surfaceMesh W M`: the cylindrical mesh of
  order `M` of a word `W`, having `M` cycles, `M` columns per end block, and the matching edges of
  `W` on its first cycle (`r = 0`).
* `PLetter := ℕ × Bool`, `IsPaired`, `wordVRel`,
  `wordIsOrientable`: paired polygonal boundary words and their combinatorial surface invariants.
* `WStep` (`rot`, `rev`, `rename`, `zip`, `cutPasteOpp`, `cutPasteSame`) and `WStepNoZip`
  (without `zip`, which is reversible): elementary polygonal cut-and-paste moves.
* `pairedWord_reaches_surfaceWord`: every nonempty paired word `U` with the same Euler
  characteristic and orientability as a nonempty `SurfaceWord` `W` reaches
  `surfaceWordToPairedWord W` by a finite sequence of `WStep` moves.
-/

namespace MinorDecomp

@[expose] public section

/-! ## 1. Surface words and cylindrical surface meshes -/

/-- One letter in a surface word: a handle (`ABA^R B^R`, Euler genus `+2`, `4` end blocks) or a
crosscap (`AA`, Euler genus `+1`, `2` end blocks, nonorientable). -/
inductive SurfaceLetter where
  | handle : SurfaceLetter
  | crosscap : SurfaceLetter
  deriving DecidableEq, Repr

/-- A surface word: a finite sequence of handle and crosscap letters. -/
abbrev SurfaceWord := List SurfaceLetter

namespace SurfaceWord

/-- Number of handles in a surface word. -/
def numHandles (W : SurfaceWord) : ℕ :=
  W.count .handle

/-- Number of crosscaps in a surface word. -/
def numCrosscaps (W : SurfaceWord) : ℕ :=
  W.count .crosscap

/-- Euler genus of the closed surface described by `W`: `2h + c`. -/
def eulerGenus (W : SurfaceWord) : ℕ :=
  2 * W.numHandles + W.numCrosscaps

/-- Euler characteristic of the closed surface described by `W`: `2 - (2h + c)`. -/
def eulerChar (W : SurfaceWord) : ℤ :=
  2 - (W.eulerGenus : ℤ)

/-- Whether the closed surface described by `W` is orientable (`c = 0`). -/
def isOrientable (W : SurfaceWord) : Bool :=
  W.numCrosscaps == 0

/-- Number of column blocks of size `M` on the first cycle of the cylindrical mesh of `W`:
`4` per handle and `2` per crosscap. -/
def blockCount (W : SurfaceWord) : ℕ :=
  4 * W.numHandles + 2 * W.numCrosscaps

end SurfaceWord

/-- Helper building the cycle-0 matching pairs of a surface word `W` with `M` columns per end block,
starting at column offset `off`.
* A crosscap (`A A`) uses `2 * M` columns and pairs `(off + j, off + M + j)` for `j < M`.
* A handle (`A B A^R B^R`) uses `4 * M` columns and pairs `(off + j, off + 3 * M - 1 - j)` and
  `(off + M + j, off + 4 * M - 1 - j)` for `j < M`. -/
def surfaceWordPairsAux : SurfaceWord → ℕ → ℕ → List (ℕ × ℕ)
  | [], _, _ => []
  | .crosscap :: rest, M, off =>
      (List.range M).map (fun j => (off + j, off + M + j)) ++
      surfaceWordPairsAux rest M (off + 2 * M)
  | .handle :: rest, M, off =>
      (List.range M).map (fun j => (off + j, off + 3 * M - 1 - j)) ++
      (List.range M).map (fun j => (off + M + j, off + 4 * M - 1 - j)) ++
      surfaceWordPairsAux rest M (off + 4 * M)

/-- The cycle-0 matching pairs of a surface word `W` with `M` columns per end block. -/
def surfaceWordPairs (W : SurfaceWord) (M : ℕ) : List (ℕ × ℕ) :=
  surfaceWordPairsAux W M 0

/-- The cylindrical mesh of order `M` of a surface word `W` (Lemma 10.9):
`M` cycles, `M` columns per end block (`W.blockCount * M` columns total), and the matching edges
`surfaceWordPairs W M` on its first cycle (`r = 0`). -/
def surfaceMesh (W : SurfaceWord) (M : ℕ) : Graph :=
  cylGridWithMatching M (W.blockCount * M) (surfaceWordPairs W M)

/-! ## 2. Paired polygonal boundary words -/

/-- A directed letter `(label, forward)` on a polygon boundary. -/
abbrev PLetter := ℕ × Bool

/-- The inverse of a directed letter. -/
def pInv (x : PLetter) : PLetter :=
  (x.1, !x.2)

/-- The formal inverse of a word of directed letters. -/
def wInv (w : List PLetter) : List PLetter :=
  w.reverse.map pInv

/-- Number of occurrences of label `c` (with either sign) in `U`. -/
def countLab (U : List PLetter) (c : ℕ) : ℕ :=
  U.countP (fun x => x.1 == c)

/-- A word of directed letters is *paired* when every label occurs `0` or `2` times. -/
def IsPaired (U : List PLetter) : Prop :=
  ∀ c : ℕ, countLab U c = 0 ∨ countLab U c = 2

/-- Elementary vertex-identification relation on corners `Fin U.length` of a paired word `U`.
Corner `i` precedes edge `U[i]`. For two distinct occurrences `i ≠ j` of the same label:
* equal signs identify `i ~ j` and `(i + 1) % L ~ (j + 1) % L`;
* opposite signs identify `i ~ (j + 1) % L` and `(i + 1) % L ~ j`. -/
def wordVRel (U : List PLetter) (a b : Fin U.length) : Prop :=
  ∃ i j : Fin U.length, i ≠ j ∧ U[i].1 = U[j].1 ∧
    let ni : Fin U.length := ⟨(i.1 + 1) % U.length, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩
    let nj : Fin U.length := ⟨(j.1 + 1) % U.length, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.2)⟩
    if U[i].2 = U[j].2 then
      (a = i ∧ b = j) ∨ (a = ni ∧ b = nj)
    else
      (a = i ∧ b = nj) ∨ (a = ni ∧ b = j)

/-- A paired word is orientable iff every paired label occurs with opposite signs. -/
def wordIsOrientable (U : List PLetter) : Prop :=
  ∀ i j : Fin U.length, i ≠ j → U[i].1 = U[j].1 → U[i].2 ≠ U[j].2

/-- Convert a `SurfaceWord` to its explicit paired polygonal word using consecutive labels starting
at `nextLab`. -/
def surfaceWordToPairedAux : SurfaceWord → ℕ → List PLetter
  | [], _ => []
  | .crosscap :: rest, k =>
      (k, true) :: (k, true) :: surfaceWordToPairedAux rest (k + 1)
  | .handle :: rest, k =>
      (k, true) :: (k + 1, true) :: (k, false) :: (k + 1, false) ::
        surfaceWordToPairedAux rest (k + 2)

/-- The canonical paired word associated to a `SurfaceWord` `W`. -/
def surfaceWordToPaired (W : SurfaceWord) : List PLetter :=
  surfaceWordToPairedAux W 0

/-- Canonical orientable word of `h` handles. -/
def canonicalHandles (h : ℕ) : List PLetter :=
  surfaceWordToPaired (List.replicate h .handle)

/-- Canonical nonorientable word of `g` crosscaps. -/
def canonicalCrosscaps (g : ℕ) : List PLetter :=
  surfaceWordToPaired (List.replicate g .crosscap)

/-! ## 3. Elementary polygonal moves (`WStepNoZip`, `WStep`) -/

/-- Reversible polygonal moves (no `zip`): cyclic rotation, full reversal, label/sign relabeling,
and opposite-sign or same-sign single-chord cut-and-paste. -/
inductive WStepNoZip : List PLetter → List PLetter → Prop
  | rot (U : List PLetter) (k : ℕ) : WStepNoZip U (U.rotate k)
  | rev (U : List PLetter) : WStepNoZip U (wInv U)
  | rename (U : List PLetter) (f : ℕ → ℕ) (σ : ℕ → Bool)
      (hf : ∀ x ∈ U, ∀ y ∈ U, f x.1 = f y.1 → x.1 = y.1) :
      WStepNoZip U (U.map fun x => (f x.1, xor x.2 (σ x.1)))
  | cutPasteOpp (P₁ P₂ Q₁ Q₂ : List PLetter) (a c : ℕ) (b : Bool)
      (ha : countLab (P₁ ++ P₂ ++ Q₁ ++ Q₂) a = 0)
      (hc : countLab (P₁ ++ (a, b) :: P₂ ++ Q₁ ++ (a, !b) :: Q₂) c = 0) :
      WStepNoZip (P₁ ++ (a, b) :: P₂ ++ Q₁ ++ (a, !b) :: Q₂)
        (P₁ ++ Q₂ ++ (c, false) :: Q₁ ++ P₂ ++ [(c, true)])
  | cutPasteSame (P₁ P₂ Q₁ Q₂ : List PLetter) (a c : ℕ) (b : Bool)
      (ha : countLab (P₁ ++ P₂ ++ Q₁ ++ Q₂) a = 0)
      (hc : countLab (P₁ ++ (a, b) :: P₂ ++ Q₁ ++ (a, b) :: Q₂) c = 0) :
      WStepNoZip (P₁ ++ (a, b) :: P₂ ++ Q₁ ++ (a, b) :: Q₂)
        (P₁ ++ wInv Q₁ ++ (c, true) :: wInv Q₂ ++ P₂ ++ [(c, true)])

/-- All polygonal moves: the reversible moves of `WStepNoZip` plus adjacent-pair cancellation
(`zip`). -/
inductive WStep : List PLetter → List PLetter → Prop
  | noZip {U V : List PLetter} (h : WStepNoZip U V) : WStep U V
  | zip (R : List PLetter) (a : ℕ) (b : Bool)
      (hR : R ≠ []) (ha : countLab R a = 0) :
      WStep ((a, b) :: (a, !b) :: R) R

/-- Reachability via reversible moves (no `zip`). -/
abbrev WReachNoZip := Relation.ReflTransGen WStepNoZip

/-- Reachability via all polygonal moves. -/
abbrev WReach := Relation.ReflTransGen WStep

end

/-! ## 4. Basic properties of surface words and `surfaceMesh` -/

public section

namespace SurfaceWord

theorem numHandles_cons_handle (W : SurfaceWord) :
    numHandles (.handle :: W) = W.numHandles + 1 := by
  simp [numHandles]

theorem numHandles_cons_crosscap (W : SurfaceWord) :
    numHandles (.crosscap :: W) = W.numHandles := by
  simp [numHandles]

theorem numCrosscaps_cons_handle (W : SurfaceWord) :
    numCrosscaps (.handle :: W) = W.numCrosscaps := by
  simp [numCrosscaps]

theorem numCrosscaps_cons_crosscap (W : SurfaceWord) :
    numCrosscaps (.crosscap :: W) = W.numCrosscaps + 1 := by
  simp [numCrosscaps]

theorem blockCount_cons_handle (W : SurfaceWord) :
    blockCount (.handle :: W) = W.blockCount + 4 := by
  simp [blockCount, numHandles_cons_handle, numCrosscaps_cons_handle]; omega

theorem blockCount_cons_crosscap (W : SurfaceWord) :
    blockCount (.crosscap :: W) = W.blockCount + 2 := by
  simp [blockCount, numHandles_cons_crosscap, numCrosscaps_cons_crosscap]; omega

theorem isOrientable_iff (W : SurfaceWord) : W.isOrientable = true ↔ W.numCrosscaps = 0 := by
  simp [isOrientable]

end SurfaceWord

/-! ## 5. Basic properties of `pInv`, `wInv`, `countLab`, `IsPaired` -/

theorem pInv_pInv (x : PLetter) : pInv (pInv x) = x := by
  rcases x with ⟨c, b⟩; simp [pInv]

theorem wInv_nil : wInv [] = [] := rfl

theorem wInv_append (u v : List PLetter) : wInv (u ++ v) = wInv v ++ wInv u := by
  simp [wInv, List.reverse_append, List.map_append]

theorem wInv_cons (x : PLetter) (u : List PLetter) : wInv (x :: u) = wInv u ++ [pInv x] := by
  simp [wInv]

theorem wInv_wInv (u : List PLetter) : wInv (wInv u) = u := by
  simp [wInv, List.map_reverse, Function.comp_def, pInv_pInv]

theorem wInv_length (u : List PLetter) : (wInv u).length = u.length := by
  simp [wInv]

theorem countLab_nil (c : ℕ) : countLab [] c = 0 := rfl

theorem countLab_cons (x : PLetter) (u : List PLetter) (c : ℕ) :
    countLab (x :: u) c = (if x.1 = c then 1 else 0) + countLab u c := by
  by_cases h : x.1 = c
  · simp [countLab, h]; omega
  · simp [countLab, h]

theorem countLab_append (u v : List PLetter) (c : ℕ) :
    countLab (u ++ v) c = countLab u c + countLab v c := by
  simp [countLab, List.countP_append]

theorem countLab_wInv (u : List PLetter) (c : ℕ) : countLab (wInv u) c = countLab u c := by
  induction u with
  | nil => rfl
  | cons x rest ih =>
    rw [wInv_cons, countLab_append, countLab_cons, countLab_cons, countLab_nil, ih]
    by_cases h : x.1 = c <;> simp [pInv, h] <;> omega

theorem countLab_eq_zero_iff {u : List PLetter} {c : ℕ} :
    countLab u c = 0 ↔ ∀ x ∈ u, x.1 ≠ c := by
  simp [countLab, List.countP_eq_zero]

theorem countLab_pos_of_mem {u : List PLetter} {x : PLetter} (hx : x ∈ u) :
    0 < countLab u x.1 := by
  by_contra h
  have h0 : countLab u x.1 = 0 := by omega
  exact countLab_eq_zero_iff.mp h0 x hx rfl

theorem exists_fresh_label (U : List PLetter) : ∃ c : ℕ, countLab U c = 0 := by
  let M := U.foldl (fun acc x => max acc (x.1 + 1)) 0
  have hlt : ∀ acc, ∀ x ∈ U, x.1 < U.foldl (fun a y => max a (y.1 + 1)) acc := by
    induction U with
    | nil => intro _ _ h; simp at h
    | cons y rest ih =>
      intro acc x hx
      simp only [List.foldl_cons]
      have hmono : ∀ (l : List PLetter) (a : ℕ), a ≤ l.foldl (fun s z => max s (z.1 + 1)) a := by
        intro l
        induction l with
        | nil => intro a; exact le_rfl
        | cons z zs ihz =>
          intro a; simp only [List.foldl_cons]
          exact le_trans (le_max_left _ _) (ihz _)
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
          (le_trans (le_max_right acc (x.1 + 1)) (hmono rest _))
      · exact ih _ x hrest
  refine ⟨M, countLab_eq_zero_iff.mpr fun x hx heq => ?_⟩
  have := hlt 0 x hx
  omega

private lemma list_map_eq_self {α : Type*} {L : List α} {f : α → α} (h : ∀ x ∈ L, f x = x) :
    L.map f = L := by
  conv_rhs => rw [← List.map_id L]
  exact List.map_congr_left h

/-- Reversibility of `WStepNoZip`: every `WStepNoZip` step can be undone by `WReachNoZip`. -/
theorem WStepNoZip.symm_reach {U V : List PLetter} (h : WStepNoZip U V) : WReachNoZip V U := by
  cases h with
  | rot U k =>
    rcases Nat.eq_zero_or_pos U.length with h0 | hpos
    · have hnil : U = [] := List.eq_nil_of_length_eq_zero h0
      subst hnil; simp; exact Relation.ReflTransGen.refl
    · let r := (U.length - k % U.length) % U.length
      have hback : (U.rotate k).rotate r = U := by
        rw [List.rotate_rotate]
        have hmod : (k + r) % U.length = 0 := by
          dsimp only [r]
          rw [Nat.add_mod, Nat.mod_mod]
          have hlt : k % U.length < U.length := Nat.mod_lt k hpos
          by_cases hk : k % U.length = 0
          · simp [hk]
          · have hsub : U.length - k % U.length < U.length := by omega
            rw [Nat.mod_eq_of_lt hsub, show k % U.length + (U.length - k % U.length) = U.length by omega,
              Nat.mod_self]
        rw [← List.rotate_mod, hmod, List.rotate_zero]
      conv_rhs => rw [← hback]
      exact Relation.ReflTransGen.single (WStepNoZip.rot (U.rotate k) r)
  | rev U =>
    have hback : wInv (wInv U) = U := wInv_wInv U
    conv_rhs => rw [← hback]
    exact Relation.ReflTransGen.single (WStepNoZip.rev (wInv U))
  | rename U f σ hf =>
    classical
    let g : ℕ → ℕ := fun z =>
      if hex : ∃ x ∈ U, f x.1 = z then hex.choose.1 else z
    let τ : ℕ → Bool := fun z => σ (g z)
    have hg : ∀ x ∈ U, g (f x.1) = x.1 := by
      intro x hx
      have hex : ∃ y ∈ U, f y.1 = f x.1 := ⟨x, hx, rfl⟩
      simp only [g, hex, ↓reduceDIte]
      exact hf _ hex.choose_spec.1 x hx hex.choose_spec.2
    have hginj : ∀ u ∈ U.map (fun x => (f x.1, xor x.2 (σ x.1))),
        ∀ v ∈ U.map (fun x => (f x.1, xor x.2 (σ x.1))), g u.1 = g v.1 → u.1 = v.1 := by
      intro u hu v hv hguv
      rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
      rcases List.mem_map.mp hv with ⟨y, hy, rfl⟩
      dsimp only at hguv ⊢
      rw [hg x hx, hg y hy] at hguv
      rw [hguv]
    have hback : (U.map (fun x => (f x.1, xor x.2 (σ x.1)))).map
        (fun x => (g x.1, xor x.2 (τ x.1))) = U := by
      rw [List.map_map]
      refine list_map_eq_self fun x hx => ?_
      rcases x with ⟨cx, bx⟩
      dsimp only [Function.comp_def, τ]
      rw [hg (cx, bx) hx]
      cases bx <;> cases σ cx <;> rfl
    conv_rhs => rw [← hback]
    exact Relation.ReflTransGen.single (WStepNoZip.rename _ g τ hginj)
  | cutPasteOpp P₁ P₂ Q₁ Q₂ a c b ha hc =>
    have hV_eq : P₁ ++ Q₂ ++ (c, false) :: Q₁ ++ P₂ ++ [(c, true)] =
        P₁ ++ (Q₂ ++ (c, false) :: Q₁ ++ P₂ ++ [(c, true)]) := by simp [List.append_assoc]
    have hrot1 : (P₁ ++ Q₂ ++ (c, false) :: Q₁ ++ P₂ ++ [(c, true)]).rotate P₁.length =
        Q₂ ++ (c, false) :: Q₁ ++ P₂ ++ (c, true) :: P₁ := by
      rw [hV_eq, List.rotate_append_length_eq]; simp [List.append_assoc]
    have hc_rest : countLab (Q₂ ++ Q₁ ++ P₂ ++ P₁) c = 0 := by
      simp only [countLab_append, countLab_cons] at hc ⊢
      omega
    have ha_V1 : countLab (Q₂ ++ (c, false) :: Q₁ ++ P₂ ++ (c, true) :: P₁) a = 0 := by
      have hca : c ≠ a := by
        intro h; subst h
        simp only [countLab_append, countLab_cons, ↓reduceIte] at hc; omega
      simp only [countLab_append, countLab_cons] at ha ⊢
      simp only [hca, ↓reduceIte]
      omega
    have hstep2 : WStepNoZip (Q₂ ++ (c, false) :: Q₁ ++ P₂ ++ (c, true) :: P₁)
        (Q₂ ++ P₁ ++ (a, false) :: P₂ ++ Q₁ ++ [(a, true)]) := by
      have h := WStepNoZip.cutPasteOpp Q₂ Q₁ P₂ P₁ c a false hc_rest (by simpa using ha_V1)
      simpa [List.append_assoc] using h
    have hrot2 : (Q₂ ++ P₁ ++ (a, false) :: P₂ ++ Q₁ ++ [(a, true)]).rotate Q₂.length =
        P₁ ++ (a, false) :: P₂ ++ Q₁ ++ (a, true) :: Q₂ := by
      have heq : Q₂ ++ P₁ ++ (a, false) :: P₂ ++ Q₁ ++ [(a, true)] =
          Q₂ ++ (P₁ ++ (a, false) :: P₂ ++ Q₁ ++ [(a, true)]) := by simp [List.append_assoc]
      rw [heq, List.rotate_append_length_eq]; simp [List.append_assoc]
    have hren : WReachNoZip (P₁ ++ (a, false) :: P₂ ++ Q₁ ++ (a, true) :: Q₂)
        (P₁ ++ (a, b) :: P₂ ++ Q₁ ++ (a, !b) :: Q₂) := by
      cases b
      · exact Relation.ReflTransGen.refl
      · let σ : ℕ → Bool := fun x => x == a
        have hmap : (P₁ ++ (a, false) :: P₂ ++ Q₁ ++ (a, true) :: Q₂).map
            (fun x => (x.1, xor x.2 (σ x.1))) =
            P₁ ++ (a, true) :: P₂ ++ Q₁ ++ (a, false) :: Q₂ := by
          have hfix : ∀ L : List PLetter, countLab L a = 0 →
              L.map (fun x => (x.1, xor x.2 (σ x.1))) = L := fun L hL => by
            refine list_map_eq_self fun x hx => ?_
            rcases x with ⟨cx, bx⟩
            have hne : cx ≠ a := countLab_eq_zero_iff.mp hL (cx, bx) hx
            cases bx <;> simp [σ, hne]
          simp only [countLab_append] at ha
          simp only [List.map_append, List.map_cons, hfix P₁ (by omega), hfix P₂ (by omega),
            hfix Q₁ (by omega), hfix Q₂ (by omega)]
          simp [σ]
        simp only [Bool.not_true]
        rw [← hmap]
        exact Relation.ReflTransGen.single (WStepNoZip.rename _ id σ fun _ _ _ _ h => h)
    refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single (WStepNoZip.rot _ P₁.length)) ?_
    rw [hrot1]
    refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single hstep2) ?_
    refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single (WStepNoZip.rot _ Q₂.length)) ?_
    rw [hrot2]
    exact hren
  | cutPasteSame P₁ P₂ Q₁ Q₂ a c b ha hc =>
    have hV_eq : P₁ ++ wInv Q₁ ++ (c, true) :: wInv Q₂ ++ P₂ ++ [(c, true)] =
        P₁ ++ (wInv Q₁ ++ (c, true) :: wInv Q₂ ++ P₂ ++ [(c, true)]) := by simp [List.append_assoc]
    have hrot1 : (P₁ ++ wInv Q₁ ++ (c, true) :: wInv Q₂ ++ P₂ ++ [(c, true)]).rotate P₁.length =
        wInv Q₁ ++ (c, true) :: wInv Q₂ ++ P₂ ++ (c, true) :: P₁ := by
      rw [hV_eq, List.rotate_append_length_eq]; simp [List.append_assoc]
    have hc_rest : countLab (wInv Q₁ ++ wInv Q₂ ++ P₂ ++ P₁) c = 0 := by
      simp only [countLab_append, countLab_cons, countLab_wInv] at hc ⊢
      omega
    have ha_V1 : countLab (wInv Q₁ ++ (c, true) :: wInv Q₂ ++ P₂ ++ (c, true) :: P₁) a = 0 := by
      have hca : c ≠ a := by
        intro h; subst h
        simp only [countLab_append, countLab_cons, ↓reduceIte] at hc; omega
      simp only [countLab_append, countLab_cons, countLab_wInv] at ha ⊢
      simp only [hca, ↓reduceIte]
      omega
    have hstep2 : WStepNoZip (wInv Q₁ ++ (c, true) :: wInv Q₂ ++ P₂ ++ (c, true) :: P₁)
        (wInv Q₁ ++ wInv P₂ ++ (a, true) :: wInv P₁ ++ wInv Q₂ ++ [(a, true)]) := by
      have h := WStepNoZip.cutPasteSame (wInv Q₁) (wInv Q₂) P₂ P₁ c a true hc_rest (by simpa using ha_V1)
      simpa [List.append_assoc] using h
    have hrev : wInv (wInv Q₁ ++ wInv P₂ ++ (a, true) :: wInv P₁ ++ wInv Q₂ ++ [(a, true)]) =
        ((a, false) :: Q₂) ++ (P₁ ++ (a, false) :: P₂ ++ Q₁) := by
      simp [wInv_append, wInv_cons, wInv_nil, wInv_wInv, pInv, List.append_assoc]
    have hrot2 : (((a, false) :: Q₂) ++ (P₁ ++ (a, false) :: P₂ ++ Q₁)).rotate (1 + Q₂.length) =
        P₁ ++ (a, false) :: P₂ ++ Q₁ ++ (a, false) :: Q₂ := by
      have hlen : ((a, false) :: Q₂).length = 1 + Q₂.length := by simp; omega
      rw [← hlen, List.rotate_append_length_eq]
    have hren : WReachNoZip (P₁ ++ (a, false) :: P₂ ++ Q₁ ++ (a, false) :: Q₂)
        (P₁ ++ (a, b) :: P₂ ++ Q₁ ++ (a, b) :: Q₂) := by
      cases b
      · exact Relation.ReflTransGen.refl
      · let σ : ℕ → Bool := fun x => x == a
        have hmap : (P₁ ++ (a, false) :: P₂ ++ Q₁ ++ (a, false) :: Q₂).map
            (fun x => (x.1, xor x.2 (σ x.1))) =
            P₁ ++ (a, true) :: P₂ ++ Q₁ ++ (a, true) :: Q₂ := by
          have hfix : ∀ L : List PLetter, countLab L a = 0 →
              L.map (fun x => (x.1, xor x.2 (σ x.1))) = L := fun L hL => by
            refine list_map_eq_self fun x hx => ?_
            rcases x with ⟨cx, bx⟩
            have hne : cx ≠ a := countLab_eq_zero_iff.mp hL (cx, bx) hx
            cases bx <;> simp [σ, hne]
          simp only [countLab_append] at ha
          simp only [List.map_append, List.map_cons, hfix P₁ (by omega), hfix P₂ (by omega),
            hfix Q₁ (by omega), hfix Q₂ (by omega)]
          simp [σ]
        rw [← hmap]
        exact Relation.ReflTransGen.single (WStepNoZip.rename _ id σ fun _ _ _ _ h => h)
    refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single (WStepNoZip.rot _ P₁.length)) ?_
    rw [hrot1]
    refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single hstep2) ?_
    refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single (WStepNoZip.rev _)) ?_
    rw [hrev]
    refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single (WStepNoZip.rot _ (1 + Q₂.length))) ?_
    rw [hrot2]
    exact hren

theorem WReachNoZip.symm {U V : List PLetter} (h : WReachNoZip U V) : WReachNoZip V U := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.trans hstep.symm_reach ih

theorem WReachNoZip.toWReach {U V : List PLetter} (h : WReachNoZip U V) : WReach U V := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (WStep.noZip hstep)

/-! ## 6. Invariance of `IsPaired` and `wordIsOrientable` under `WStep` -/

/-- Characterization of orientability via `countP` of signs for each label: in a paired word `U`,
`wordIsOrientable U` iff no label occurs twice with the same sign. -/
theorem wordIsOrientable_iff_no_same_sign {U : List PLetter} (hU : IsPaired U) :
    wordIsOrientable U ↔ ¬ ∃ (P Q S : List PLetter) (a : ℕ) (b : Bool),
      U = P ++ (a, b) :: Q ++ (a, b) :: S := by
  constructor
  · rintro hori ⟨P, Q, S, a, b, rfl⟩
    let i : Fin (P ++ (a, b) :: Q ++ (a, b) :: S).length := ⟨P.length, by simp⟩
    let j : Fin (P ++ (a, b) :: Q ++ (a, b) :: S).length := ⟨P.length + 1 + Q.length, by simp; omega⟩
    have hij : i ≠ j := fun h => by have := congrArg Fin.val h; dsimp [i, j] at this; omega
    have hi : (P ++ (a, b) :: Q ++ (a, b) :: S)[i] = (a, b) := by
      simp [i, List.append_assoc]
    have hj : (P ++ (a, b) :: Q ++ (a, b) :: S)[j] = (a, b) := by
      have : P ++ (a, b) :: Q ++ (a, b) :: S = (P ++ (a, b) :: Q) ++ (a, b) :: S := by
        simp [List.append_assoc]
      have hlen : (P ++ (a, b) :: Q).length = P.length + 1 + Q.length := by simp; omega
      change (P ++ (a, b) :: Q ++ (a, b) :: S)[P.length + 1 + Q.length]'(by simp; omega) = (a, b)
      simp only [this, ← hlen, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
    exact hori i j hij (by rw [hi, hj]) (by rw [hi, hj])
  · intro hno i j hij hlab hsign
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this j i hij.symm hlab.symm hsign.symm (by omega)
    let P := U.take i.1
    let Q := (U.drop (i.1 + 1)).take (j.1 - i.1 - 1)
    let S := U.drop (j.1 + 1)
    have hsplit : U = P ++ U[i] :: Q ++ U[j] :: S := by
      have h1 : U = U.take j.1 ++ U[j] :: U.drop (j.1 + 1) := by
        have h2 := List.take_append_drop (j.1 + 1) U
        rw [List.take_succ_eq_append_getElem j.2] at h2
        simpa [List.append_assoc] using h2.symm
      have h2 : U.take j.1 = P ++ U[i] :: Q := by
        have hi_lt : i.1 < (U.take j.1).length := by simp [List.length_take]; omega
        have h3 := List.take_append_drop (i.1 + 1) (U.take j.1)
        rw [List.take_succ_eq_append_getElem hi_lt] at h3
        have hget : (U.take j.1)[i.1]'hi_lt = U[i] := List.getElem_take
        have htk : (U.take j.1).take i.1 = P := by
          simp [P, List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
        have hdr : (U.take j.1).drop (i.1 + 1) = Q := by
          dsimp only [Q]
          rw [List.drop_take, Nat.sub_add_eq]
        rw [hget, htk, hdr] at h3
        simpa [List.append_assoc] using h3.symm
      rw [h2] at h1
      simpa [S, List.append_assoc] using h1
    have hji : U[j] = U[i] := Prod.ext hlab.symm hsign.symm
    rw [hji] at hsplit
    exact hno ⟨P, Q, S, U[i].1, U[i].2, by simpa only [Prod.mk.eta] using hsplit⟩

/-- Helper: splitting a list at the two occurrences of a label `a` with `countLab U a = 2`. -/
theorem split_paired_label {U : List PLetter} {a : ℕ} (h2 : countLab U a = 2) :
    ∃ (P Q S : List PLetter) (b₁ b₂ : Bool),
      U = P ++ (a, b₁) :: Q ++ (a, b₂) :: S ∧ countLab (P ++ Q ++ S) a = 0 := by
  induction U with
  | nil => simp [countLab] at h2
  | cons x rest ih =>
    rw [countLab_cons] at h2
    by_cases hxa : x.1 = a
    · simp only [hxa, ↓reduceIte] at h2
      have h1 : countLab rest a = 1 := by omega
      have haux : ∀ L : List PLetter, countLab L a = 1 →
          ∃ (Q S : List PLetter) (b₂ : Bool), L = Q ++ (a, b₂) :: S ∧ countLab (Q ++ S) a = 0 := by
        intro L
        induction L with
        | nil => intro h; simp [countLab] at h
        | cons y ys ihy =>
          intro h
          rw [countLab_cons] at h
          by_cases hya : y.1 = a
          · simp only [hya, ↓reduceIte] at h
            refine ⟨[], ys, y.2, ?_, by simpa using (show countLab ys a = 0 by omega)⟩
            simp [← hya]
          · simp only [hya, ↓reduceIte, Nat.zero_add] at h
            obtain ⟨Q, S, b₂, rfl, hQS⟩ := ihy h
            refine ⟨y :: Q, S, b₂, rfl, ?_⟩
            simp only [List.cons_append, countLab_cons, hya, ↓reduceIte, Nat.zero_add]
            exact hQS
      obtain ⟨Q, S, b₂, rfl, hQS⟩ := haux rest h1
      refine ⟨[], Q, S, x.2, b₂, ?_, by simpa using hQS⟩
      simp [← hxa]
    · simp only [hxa, ↓reduceIte, Nat.zero_add] at h2
      obtain ⟨P, Q, S, b₁, b₂, rfl, hPQS⟩ := ih h2
      refine ⟨x :: P, Q, S, b₁, b₂, rfl, ?_⟩
      simp only [List.cons_append, countLab_cons, hxa, ↓reduceIte, Nat.zero_add]
      exact hPQS

/-! ## 7. Surface words to normal forms without `zip` (`surfaceWord_to_nf_noZip`) -/

/-- `surfaceWordToPairedAux` uses only labels in `[k, k + SurfaceWord.eulerGenus W)`. -/
private lemma surfaceWordToPairedAux_labels (W : SurfaceWord) (k : ℕ) :
    ∀ x ∈ surfaceWordToPairedAux W k, k ≤ x.1 ∧ x.1 < k + SurfaceWord.eulerGenus W := by
  induction W generalizing k with
  | nil => intro x hx; simp [surfaceWordToPairedAux] at hx
  | cons a rest ih =>
    cases a
    · intro x hx
      have hge : SurfaceWord.eulerGenus (.handle :: rest) = SurfaceWord.eulerGenus rest + 2 := by
        simp [SurfaceWord.eulerGenus, SurfaceWord.numHandles_cons_handle,
          SurfaceWord.numCrosscaps_cons_handle]; omega
      rw [hge]
      simp only [surfaceWordToPairedAux, List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | rfl | hrest
      · exact ⟨le_rfl, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨le_rfl, by omega⟩
      · exact ⟨by omega, by omega⟩
      · have h := ih (k + 2) x hrest; omega
    · intro x hx
      have hge : SurfaceWord.eulerGenus (.crosscap :: rest) = SurfaceWord.eulerGenus rest + 1 := by
        simp [SurfaceWord.eulerGenus, SurfaceWord.numHandles_cons_crosscap,
          SurfaceWord.numCrosscaps_cons_crosscap]; omega
      rw [hge]
      simp only [surfaceWordToPairedAux, List.mem_cons] at hx
      rcases hx with rfl | rfl | hrest
      · exact ⟨le_rfl, by omega⟩
      · exact ⟨le_rfl, by omega⟩
      · have h := ih (k + 1) x hrest; omega

theorem surfaceWordToPaired_isPaired (W : SurfaceWord) : IsPaired (surfaceWordToPaired W) := by
  have haux : ∀ (W : SurfaceWord) (k : ℕ), IsPaired (surfaceWordToPairedAux W k) := by
    intro W
    induction W with
    | nil => intro k c; left; rfl
    | cons a rest ih =>
      intro k c
      cases a
      · simp only [surfaceWordToPairedAux, countLab_cons]
        have hnot : c < k + 2 → countLab (surfaceWordToPairedAux rest (k + 2)) c = 0 := fun hlt =>
          countLab_eq_zero_iff.mpr fun x hx heq => by
            have := surfaceWordToPairedAux_labels rest (k + 2) x hx; omega
        by_cases hc0 : k = c
        · subst hc0; rw [hnot (by omega)]; right; simp
        · by_cases hc1 : k + 1 = c
          · subst hc1; rw [hnot (by omega)]; right; simp
          · simp only [hc0, hc1, ↓reduceIte, Nat.zero_add]; exact ih (k + 2) c
      · simp only [surfaceWordToPairedAux, countLab_cons]
        have hnot : c < k + 1 → countLab (surfaceWordToPairedAux rest (k + 1)) c = 0 := fun hlt =>
          countLab_eq_zero_iff.mpr fun x hx heq => by
            have := surfaceWordToPairedAux_labels rest (k + 1) x hx; omega
        by_cases hc0 : k = c
        · subst hc0; rw [hnot (by omega)]; right; simp
        · simp only [hc0, ↓reduceIte, Nat.zero_add]; exact ih (k + 1) c
  exact haux W 0

/-- Helper: collecting a same-sign pair `(a, b) ... (a, b)` into an adjacent crosscap `[c, c]`
at the front without `zip`. -/
theorem collect_crosscap_noZip (P Q S : List PLetter) (a c : ℕ) (b : Bool)
    (ha : countLab (P ++ Q ++ S) a = 0)
    (hc : countLab (P ++ (a, b) :: Q ++ (a, b) :: S) c = 0) :
    WReachNoZip (P ++ (a, b) :: Q ++ (a, b) :: S) ((c, true) :: (c, true) :: wInv (S ++ P) ++ Q) := by
  have h1 : (P ++ (a, b) :: Q ++ (a, b) :: S).rotate P.length =
      [] ++ (a, b) :: Q ++ [] ++ (a, b) :: (S ++ P) := by
    have heq : P ++ (a, b) :: Q ++ (a, b) :: S = P ++ ((a, b) :: Q ++ (a, b) :: S) := by
      simp [List.append_assoc]
    rw [heq, List.rotate_append_length_eq]; simp [List.append_assoc]
  have ha' : countLab ([] ++ Q ++ [] ++ (S ++ P)) a = 0 := by
    simp only [countLab_append, countLab_nil] at ha ⊢; omega
  have hc' : countLab ([] ++ (a, b) :: Q ++ [] ++ (a, b) :: (S ++ P)) c = 0 := by
    simp only [countLab_append, countLab_cons, countLab_nil] at hc ⊢; omega
  have h2 : WStepNoZip ([] ++ (a, b) :: Q ++ [] ++ (a, b) :: (S ++ P))
      ([] ++ wInv [] ++ (c, true) :: wInv (S ++ P) ++ Q ++ [(c, true)]) :=
    WStepNoZip.cutPasteSame [] Q [] (S ++ P) a c b ha' hc'
  have hsimp : [] ++ wInv [] ++ (c, true) :: wInv (S ++ P) ++ Q ++ [(c, true)] =
      ((c, true) :: wInv (S ++ P) ++ Q) ++ [(c, true)] := by simp [wInv_nil, List.append_assoc]
  have h3 : (((c, true) :: wInv (S ++ P) ++ Q) ++ [(c, true)]).rotate
      ((c, true) :: wInv (S ++ P) ++ Q).length =
      (c, true) :: (c, true) :: wInv (S ++ P) ++ Q := by
    rw [List.rotate_append_length_eq]; simp
  refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single (WStepNoZip.rot _ P.length)) ?_
  rw [h1]
  refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single h2) ?_
  rw [hsimp]
  refine Relation.ReflTransGen.trans
    (Relation.ReflTransGen.single (WStepNoZip.rot _ ((c, true) :: wInv (S ++ P) ++ Q).length)) ?_
  rw [h3]

/-- Helper: extracting an interleaved opposite-sign pair `a A b B a⁻¹ C b⁻¹ D` into a handle
`[e, d, e⁻¹, d⁻¹] ++ A ++ D ++ C ++ B` without `zip` (3 `cutPasteOpp` moves). -/
theorem extract_handle_noZip (A B C D : List PLetter) (a b : ℕ) (sa sb : Bool)
    (ha : countLab (A ++ B ++ C ++ D) a = 0)
    (hb : countLab (A ++ B ++ C ++ D) b = 0)
    (hab : a ≠ b) :
    ∃ (e d : ℕ), countLab (A ++ D ++ C ++ B) e = 0 ∧ countLab (A ++ D ++ C ++ B) d = 0 ∧ e ≠ d ∧
      WReachNoZip ((a, sa) :: A ++ (b, sb) :: B ++ (a, !sa) :: C ++ (b, !sb) :: D)
        ((e, true) :: (d, true) :: (e, false) :: (d, false) :: A ++ D ++ C ++ B) := by
  -- Pick three fresh labels `c, d, e` above everything in `A, B, C, D, a, b`.
  obtain ⟨c, hc0⟩ := exists_fresh_label ((a, sa) :: (b, sb) :: A ++ B ++ C ++ D)
  obtain ⟨d, hd0⟩ := exists_fresh_label ((c, true) :: (a, sa) :: (b, sb) :: A ++ B ++ C ++ D)
  obtain ⟨e, he0⟩ := exists_fresh_label ((d, true) :: (c, true) :: (a, sa) :: (b, sb) :: A ++ B ++ C ++ D)
  have hca : c ≠ a := fun h => by
    have := countLab_eq_zero_iff.mp hc0 (a, sa) List.mem_cons_self; exact this h.symm
  have hcb : c ≠ b := fun h => by
    have := countLab_eq_zero_iff.mp hc0 (b, sb) (by simp); exact this h.symm
  have hda : d ≠ a := fun h => by
    have := countLab_eq_zero_iff.mp hd0 (a, sa) (by simp); exact this h.symm
  have hdb : d ≠ b := fun h => by
    have := countLab_eq_zero_iff.mp hd0 (b, sb) (by simp); exact this h.symm
  have hdc : d ≠ c := fun h => by
    have := countLab_eq_zero_iff.mp hd0 (c, true) (by simp); exact this h.symm
  have hea : e ≠ a := fun h => by
    have := countLab_eq_zero_iff.mp he0 (a, sa) (by simp); exact this h.symm
  have heb : e ≠ b := fun h => by
    have := countLab_eq_zero_iff.mp he0 (b, sb) (by simp); exact this h.symm
  have hec : e ≠ c := fun h => by
    have := countLab_eq_zero_iff.mp he0 (c, true) (by simp); exact this h.symm
  have hed : e ≠ d := fun h => by
    have := countLab_eq_zero_iff.mp he0 (d, true) (by simp); exact this h.symm
  have hcR : countLab (A ++ B ++ C ++ D) c = 0 := by
    simp only [countLab_cons, countLab_append] at hc0 ⊢; omega
  have hdR : countLab (A ++ B ++ C ++ D) d = 0 := by
    simp only [countLab_cons, countLab_append] at hd0 ⊢; omega
  have heR : countLab (A ++ B ++ C ++ D) e = 0 := by
    simp only [countLab_cons, countLab_append] at he0 ⊢; omega
  -- Step 1: `P₁ = (a, sa) :: A`, `P₂ = B`, `Q₁ = (a, !sa) :: C`, `Q₂ = D`, glue along `b` → `c`.
  have h1 : WStepNoZip
      (((a, sa) :: A) ++ (b, sb) :: B ++ ((a, !sa) :: C) ++ (b, !sb) :: D)
      (((a, sa) :: A) ++ D ++ (c, false) :: ((a, !sa) :: C) ++ B ++ [(c, true)]) := by
    refine WStepNoZip.cutPasteOpp ((a, sa) :: A) B ((a, !sa) :: C) D b c sb ?_ ?_
    · simp only [countLab_append, countLab_cons, hab, ↓reduceIte] at hb ⊢; omega
    · simp only [countLab_append, countLab_cons, hca.symm, hcb.symm, ↓reduceIte] at hcR ⊢; omega
  -- Rotate by `1 + A.length + D.length + 1 + C.length + B.length` (moving `[(c, true)]` to front):
  let X := A ++ D
  let Y := C ++ B
  have hs1 : (((a, sa) :: A) ++ D ++ (c, false) :: ((a, !sa) :: C) ++ B ++ [(c, true)]) =
      ((a, sa) :: X ++ (c, false) :: (a, !sa) :: Y) ++ [(c, true)] := by
    simp [X, Y, List.append_assoc]
  have hr1 : (((a, sa) :: X ++ (c, false) :: (a, !sa) :: Y) ++ [(c, true)]).rotate
      ((a, sa) :: X ++ (c, false) :: (a, !sa) :: Y).length =
      [] ++ (c, true) :: [(a, sa)] ++ X ++ (c, false) :: ((a, !sa) :: Y) := by
    rw [List.rotate_append_length_eq]; simp [List.append_assoc]
  -- Step 2: `P₁ = []`, `P₂ = [(a, sa)]`, `Q₁ = X`, `Q₂ = (a, !sa) :: Y`, glue along `c` → `d`.
  have h2 : WStepNoZip
      ([] ++ (c, true) :: [(a, sa)] ++ X ++ (c, false) :: ((a, !sa) :: Y))
      ([] ++ ((a, !sa) :: Y) ++ (d, false) :: X ++ [(a, sa)] ++ [(d, true)]) := by
    refine WStepNoZip.cutPasteOpp [] [(a, sa)] X ((a, !sa) :: Y) c d true ?_ ?_
    · simp only [X, Y, countLab_append, countLab_cons, countLab_nil, hca.symm, ↓reduceIte] at hcR ⊢
      omega
    · simp only [X, Y, countLab_append, countLab_cons, countLab_nil, hda.symm, hdc.symm, ↓reduceIte] at hdR ⊢
      omega
  have hs2 : ([] ++ ((a, !sa) :: Y) ++ (d, false) :: X ++ [(a, sa)] ++ [(d, true)]) =
      ((a, !sa) :: Y ++ (d, false) :: X ++ [(a, sa)]) ++ [(d, true)] := by
    simp [List.append_assoc]
  have hr2 : (((a, !sa) :: Y ++ (d, false) :: X ++ [(a, sa)]) ++ [(d, true)]).rotate
      ((a, !sa) :: Y ++ (d, false) :: X ++ [(a, sa)]).length =
      [(d, true)] ++ (a, !sa) :: Y ++ ((d, false) :: X) ++ (a, !(!sa)) :: [] := by
    rw [List.rotate_append_length_eq]; simp [Bool.not_not, List.append_assoc]
  -- Step 3: `P₁ = [(d, true)]`, `P₂ = Y`, `Q₁ = (d, false) :: X`, `Q₂ = []`, glue along `(a, !sa)` → `e`.
  have h3 : WStepNoZip
      ([(d, true)] ++ (a, !sa) :: Y ++ ((d, false) :: X) ++ (a, !(!sa)) :: [])
      ([(d, true)] ++ [] ++ (e, false) :: ((d, false) :: X) ++ Y ++ [(e, true)]) := by
    refine WStepNoZip.cutPasteOpp [(d, true)] Y ((d, false) :: X) [] a e (!sa) ?_ ?_
    · simp only [X, Y, countLab_append, countLab_cons, countLab_nil, hda, ↓reduceIte] at ha ⊢
      omega
    · simp only [X, Y, countLab_append, countLab_cons, countLab_nil, hea.symm, hed.symm, ↓reduceIte] at heR ⊢
      omega
  have hs3 : ([(d, true)] ++ [] ++ (e, false) :: ((d, false) :: X) ++ Y ++ [(e, true)]) =
      ((d, true) :: (e, false) :: (d, false) :: X ++ Y) ++ [(e, true)] := by
    simp [List.append_assoc]
  have hr3 : (((d, true) :: (e, false) :: (d, false) :: X ++ Y) ++ [(e, true)]).rotate
      ((d, true) :: (e, false) :: (d, false) :: X ++ Y).length =
      (e, true) :: (d, true) :: (e, false) :: (d, false) :: A ++ D ++ C ++ B := by
    rw [List.rotate_append_length_eq]; simp [X, Y, List.append_assoc]
  refine ⟨e, d, ?_, ?_, hed, ?_⟩
  · simp only [countLab_append] at heR ⊢; omega
  · simp only [countLab_append] at hdR ⊢; omega
  · have h1' : WStepNoZip
        ((a, sa) :: A ++ (b, sb) :: B ++ (a, !sa) :: C ++ (b, !sb) :: D)
        (((a, sa) :: X ++ (c, false) :: (a, !sa) :: Y) ++ [(c, true)]) := by
      simpa [X, Y, List.append_assoc] using h1
    refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single h1') ?_
    refine Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single (WStepNoZip.rot _ ((a, sa) :: X ++ (c, false) :: (a, !sa) :: Y).length)) ?_
    rw [hr1]
    refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single h2) ?_
    rw [hs2]
    refine Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single (WStepNoZip.rot _ ((a, !sa) :: Y ++ (d, false) :: X ++ [(a, sa)]).length)) ?_
    rw [hr2]
    refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single h3) ?_
    rw [hs3]
    refine Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single (WStepNoZip.rot _ ((d, true) :: (e, false) :: (d, false) :: X ++ Y).length)) ?_
    rw [hr3]

/-- Helper: moving an adjacent handle + crosscap `[a, b, a⁻¹, b⁻¹, c, c] ++ Y` to 3 adjacent
crosscaps `[g, g, e, e, f, f] ++ wInv Y` without `zip` (4 `cutPasteSame` moves). -/
theorem dyck_adj_noZip (Y : List PLetter) (a b c : ℕ) (sa sb sc : Bool)
    (ha : countLab Y a = 0) (hb : countLab Y b = 0) (hc : countLab Y c = 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ (e f g : ℕ),
      countLab Y e = 0 ∧ countLab Y f = 0 ∧ countLab Y g = 0 ∧
      e ≠ f ∧ e ≠ g ∧ f ≠ g ∧
      WReachNoZip
        ((a, sa) :: (b, sb) :: (a, !sa) :: (b, !sb) :: (c, sc) :: (c, sc) :: Y)
        ((g, true) :: (g, true) :: (e, true) :: (e, true) :: (f, true) :: (f, true) :: wInv Y) := by
  obtain ⟨d, hd0⟩ := exists_fresh_label ((a, sa) :: (b, sb) :: (c, sc) :: Y)
  obtain ⟨e, he0⟩ := exists_fresh_label ((d, true) :: (a, sa) :: (b, sb) :: (c, sc) :: Y)
  obtain ⟨f, hf0⟩ := exists_fresh_label ((e, true) :: (d, true) :: (a, sa) :: (b, sb) :: (c, sc) :: Y)
  obtain ⟨g, hg0⟩ := exists_fresh_label ((f, true) :: (e, true) :: (d, true) :: (a, sa) :: (b, sb) :: (c, sc) :: Y)
  have hda : d ≠ a := fun h => countLab_eq_zero_iff.mp hd0 (a, sa) (by simp) h.symm
  have hdb : d ≠ b := fun h => countLab_eq_zero_iff.mp hd0 (b, sb) (by simp) h.symm
  have hdc : d ≠ c := fun h => countLab_eq_zero_iff.mp hd0 (c, sc) (by simp) h.symm
  have hdY : countLab Y d = 0 := by simp only [countLab_cons] at hd0; omega
  have hea : e ≠ a := fun h => countLab_eq_zero_iff.mp he0 (a, sa) (by simp) h.symm
  have heb : e ≠ b := fun h => countLab_eq_zero_iff.mp he0 (b, sb) (by simp) h.symm
  have hec : e ≠ c := fun h => countLab_eq_zero_iff.mp he0 (c, sc) (by simp) h.symm
  have hed : e ≠ d := fun h => countLab_eq_zero_iff.mp he0 (d, true) (by simp) h.symm
  have heY : countLab Y e = 0 := by simp only [countLab_cons] at he0; omega
  have hfa : f ≠ a := fun h => countLab_eq_zero_iff.mp hf0 (a, sa) (by simp) h.symm
  have hfb : f ≠ b := fun h => countLab_eq_zero_iff.mp hf0 (b, sb) (by simp) h.symm
  have hfc : f ≠ c := fun h => countLab_eq_zero_iff.mp hf0 (c, sc) (by simp) h.symm
  have hfd : f ≠ d := fun h => countLab_eq_zero_iff.mp hf0 (d, true) (by simp) h.symm
  have hfe : f ≠ e := fun h => countLab_eq_zero_iff.mp hf0 (e, true) (by simp) h.symm
  have hfY : countLab Y f = 0 := by simp only [countLab_cons] at hf0; omega
  have hga : g ≠ a := fun h => countLab_eq_zero_iff.mp hg0 (a, sa) (by simp) h.symm
  have hgb : g ≠ b := fun h => countLab_eq_zero_iff.mp hg0 (b, sb) (by simp) h.symm
  have hgc : g ≠ c := fun h => countLab_eq_zero_iff.mp hg0 (c, sc) (by simp) h.symm
  have hgd : g ≠ d := fun h => countLab_eq_zero_iff.mp hg0 (d, true) (by simp) h.symm
  have hge : g ≠ e := fun h => countLab_eq_zero_iff.mp hg0 (e, true) (by simp) h.symm
  have hgf : g ≠ f := fun h => countLab_eq_zero_iff.mp hg0 (f, true) (by simp) h.symm
  have hgY : countLab Y g = 0 := by simp only [countLab_cons] at hg0; omega
  have hr1 : ((a, sa) :: (b, sb) :: (a, !sa) :: (b, !sb) :: (c, sc) :: (c, sc) :: Y).rotate 3 =
      [(b, !sb)] ++ (c, sc) :: [] ++ [] ++ (c, sc) :: (Y ++ [(a, sa), (b, sb), (a, !sa)]) := by
    have heq : (a, sa) :: (b, sb) :: (a, !sa) :: (b, !sb) :: (c, sc) :: (c, sc) :: Y =
        [(a, sa), (b, sb), (a, !sa)] ++ ((b, !sb) :: (c, sc) :: (c, sc) :: Y) := rfl
    rw [heq]
    have hlen : ([(a, sa), (b, sb), (a, !sa)] : List PLetter).length = 3 := rfl
    rw [← hlen, List.rotate_append_length_eq]; simp [List.append_assoc]
  have hs1 : WStepNoZip
      ([(b, !sb)] ++ (c, sc) :: [] ++ [] ++ (c, sc) :: (Y ++ [(a, sa), (b, sb), (a, !sa)]))
      ([(b, !sb)] ++ wInv [] ++ (d, true) :: wInv (Y ++ [(a, sa), (b, sb), (a, !sa)]) ++ [] ++ [(d, true)]) := by
    refine WStepNoZip.cutPasteSame [(b, !sb)] [] [] (Y ++ [(a, sa), (b, sb), (a, !sa)]) c d sc ?_ ?_
    · simp only [countLab_append, countLab_cons, countLab_nil, hac, hbc, ↓reduceIte] at hc ⊢; omega
    · simp only [countLab_append, countLab_cons, countLab_nil, hda.symm, hdb.symm, hdc.symm, ↓reduceIte] at hdY ⊢
      omega
  have heq1 : ([(b, !sb)] ++ wInv [] ++ (d, true) :: wInv (Y ++ [(a, sa), (b, sb), (a, !sa)]) ++ [] ++ [(d, true)]) =
      [] ++ (b, !sb) :: [(d, true), (a, sa)] ++ (b, !sb) :: ((a, !sa) :: wInv Y ++ [(d, true)]) := by
    simp [wInv_nil, wInv_append, wInv_cons, pInv, Bool.not_not, List.append_assoc]
  have hs2 := collect_crosscap_noZip [] [(d, true), (a, sa)] ((a, !sa) :: wInv Y ++ [(d, true)]) b e (!sb)
    (by simp only [countLab_append, countLab_cons, countLab_nil, countLab_wInv, hab, hdb, ↓reduceIte] at hb ⊢; omega)
    (by simp only [countLab_append, countLab_cons, countLab_nil, countLab_wInv, hea.symm, heb.symm, hed.symm, ↓reduceIte] at heY ⊢; omega)
  have heq2 : ((e, true) :: (e, true) :: wInv (((a, !sa) :: wInv Y ++ [(d, true)]) ++ []) ++ [(d, true), (a, sa)]) =
      ((e, true) :: (e, true) :: (d, false) :: Y) ++ (a, sa) :: [(d, true)] ++ (a, sa) :: [] := by
    simp [wInv_append, wInv_cons, wInv_nil, wInv_wInv, pInv, List.append_assoc]
  have hs3 := collect_crosscap_noZip ((e, true) :: (e, true) :: (d, false) :: Y) [(d, true)] [] a f sa
    (by simp only [countLab_append, countLab_cons, countLab_nil, hea, hda, ↓reduceIte] at ha ⊢; omega)
    (by simp only [countLab_append, countLab_cons, countLab_nil, hfa.symm, hfd.symm, hfe.symm, ↓reduceIte] at hfY ⊢; omega)
  have heq3 : ((f, true) :: (f, true) :: wInv ([] ++ ((e, true) :: (e, true) :: (d, false) :: Y)) ++ [(d, true)]) =
      ((f, true) :: (f, true) :: wInv Y ++ [(d, true), (e, false), (e, false)]) ++ [(d, true)] := by
    simp [wInv_cons, pInv, List.append_assoc]
  have hr3 : (((f, true) :: (f, true) :: wInv Y ++ [(d, true), (e, false), (e, false)]) ++ [(d, true)]).rotate
      ((f, true) :: (f, true) :: wInv Y ++ [(d, true), (e, false), (e, false)]).length =
      [] ++ (d, true) :: ((f, true) :: (f, true) :: wInv Y) ++ (d, true) :: [(e, false), (e, false)] := by
    rw [List.rotate_append_length_eq]; simp
  have hs4 := collect_crosscap_noZip [] ((f, true) :: (f, true) :: wInv Y) [(e, false), (e, false)] d g true
    (by simp only [countLab_append, countLab_cons, countLab_nil, countLab_wInv, hfd, hed, ↓reduceIte] at hdY ⊢; omega)
    (by simp only [countLab_append, countLab_cons, countLab_nil, countLab_wInv, hgd.symm, hge.symm, hgf.symm, ↓reduceIte] at hgY ⊢; omega)
  have heq4 : ((g, true) :: (g, true) :: wInv ([(e, false), (e, false)] ++ []) ++ ((f, true) :: (f, true) :: wInv Y)) =
      (g, true) :: (g, true) :: (e, true) :: (e, true) :: (f, true) :: (f, true) :: wInv Y := by
    simp [wInv_cons, wInv_nil, pInv]
  refine ⟨e, f, g, heY, hfY, hgY, hfe.symm, hge.symm, hgf.symm, ?_⟩
  refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single (WStepNoZip.rot _ 3)) ?_
  rw [hr1]
  refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single hs1) ?_
  rw [heq1]
  refine Relation.ReflTransGen.trans hs2 ?_
  rw [heq2]
  refine Relation.ReflTransGen.trans hs3 ?_
  rw [heq3]
  refine Relation.ReflTransGen.trans
    (Relation.ReflTransGen.single (WStepNoZip.rot _
      ((f, true) :: (f, true) :: wInv Y ++ [(d, true), (e, false), (e, false)]).length)) ?_
  rw [hr3]
  refine Relation.ReflTransGen.trans hs4 ?_
  rw [heq4]

/-- Helper: `ruleA` in `WReachNoZip` — swap `u₁` and `u₂` and `v₁` and `v₂` around an opposite-sign
pair `(a, b), (a, !b)` (one `cutPasteOpp` plus rotate and rename). -/
theorem ruleA_noZip (a : ℕ) (b : Bool) (u₁ u₂ v₁ v₂ : List PLetter)
    (h1 : countLab u₁ a = 0) (h2 : countLab u₂ a = 0)
    (h3 : countLab v₁ a = 0) (h4 : countLab v₂ a = 0) :
    WReachNoZip (u₁ ++ (a, b) :: u₂ ++ v₁ ++ (a, !b) :: v₂)
      (u₂ ++ (a, b) :: u₁ ++ v₂ ++ (a, !b) :: v₁) := by
  obtain ⟨c, hc0⟩ := exists_fresh_label ((a, b) :: u₁ ++ u₂ ++ v₁ ++ v₂)
  have hca : c ≠ a := fun h => countLab_eq_zero_iff.mp hc0 (a, b) List.mem_cons_self h.symm
  have hcR : countLab (u₁ ++ u₂ ++ v₁ ++ v₂) c = 0 := by
    simp only [countLab_cons, countLab_append] at hc0 ⊢; omega
  have h1s : WStepNoZip (u₁ ++ (a, b) :: u₂ ++ v₁ ++ (a, !b) :: v₂)
      (u₁ ++ v₂ ++ (c, false) :: v₁ ++ u₂ ++ [(c, true)]) := by
    refine WStepNoZip.cutPasteOpp u₁ u₂ v₁ v₂ a c b ?_ ?_
    · simp only [countLab_append] at h1 h2 h3 h4 ⊢; omega
    · simp only [countLab_append, countLab_cons, hca.symm, ↓reduceIte] at hcR ⊢; omega
  have hrot : (u₁ ++ v₂ ++ (c, false) :: v₁ ++ u₂ ++ [(c, true)]).rotate
      (u₁ ++ v₂ ++ (c, false) :: v₁).length =
      u₂ ++ (c, true) :: u₁ ++ v₂ ++ (c, false) :: v₁ := by
    have heq : u₁ ++ v₂ ++ (c, false) :: v₁ ++ u₂ ++ [(c, true)] =
        (u₁ ++ v₂ ++ (c, false) :: v₁) ++ (u₂ ++ [(c, true)]) := by simp [List.append_assoc]
    rw [heq, List.rotate_append_length_eq]; simp [List.append_assoc]
  -- Rename `c` back to `a` and adjust sign to `b` (`xor true (!b) = b`, `xor false (!b) = !b`).
  let f : ℕ → ℕ := fun z => if z = c then a else z
  let σ : ℕ → Bool := fun z => if z = c then !b else false
  have hfix : ∀ L : List PLetter, countLab L c = 0 →
      L.map (fun x => (f x.1, xor x.2 (σ x.1))) = L := fun L hL => by
    refine list_map_eq_self fun x hx => ?_
    rcases x with ⟨cx, bx⟩
    have hne : cx ≠ c := countLab_eq_zero_iff.mp hL (cx, bx) hx
    cases bx <;> simp [f, σ, hne]
  have hfinj : ∀ x ∈ (u₂ ++ (c, true) :: u₁ ++ v₂ ++ (c, false) :: v₁),
      ∀ y ∈ (u₂ ++ (c, true) :: u₁ ++ v₂ ++ (c, false) :: v₁), f x.1 = f y.1 → x.1 = y.1 := by
    have hnoa : ∀ z ∈ u₁ ++ u₂ ++ v₁ ++ v₂, z.1 ≠ a := countLab_eq_zero_iff.mp (by
      simp only [countLab_append]; omega)
    intro x hx y hy heq
    have hx' : x.1 = c ∨ x ∈ u₁ ++ u₂ ++ v₁ ++ v₂ := by
      simp only [List.mem_append, List.mem_cons, or_assoc] at hx ⊢
      rcases hx with h | rfl | h | h | rfl | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    have hy' : y.1 = c ∨ y ∈ u₁ ++ u₂ ++ v₁ ++ v₂ := by
      simp only [List.mem_append, List.mem_cons, or_assoc] at hy ⊢
      rcases hy with h | rfl | h | h | rfl | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    dsimp only [f] at heq
    split_ifs at heq with hxc hyc
    · exact hxc.trans hyc.symm
    · exfalso; rcases hy' with h | h; exact hyc h; exact hnoa y h heq.symm
    · exfalso; rcases hx' with h | h; exact hxc h; exact hnoa x h heq
    · exact heq
  have hmap : (u₂ ++ (c, true) :: u₁ ++ v₂ ++ (c, false) :: v₁).map
      (fun x => (f x.1, xor x.2 (σ x.1))) =
      u₂ ++ (a, b) :: u₁ ++ v₂ ++ (a, !b) :: v₁ := by
    simp only [countLab_append] at hcR
    simp only [List.map_append, List.map_cons, hfix u₁ (by omega), hfix u₂ (by omega),
      hfix v₁ (by omega), hfix v₂ (by omega)]
    cases b <;> simp [f, σ]
  refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single h1s) ?_
  refine Relation.ReflTransGen.trans
    (Relation.ReflTransGen.single (WStepNoZip.rot _ (u₁ ++ v₂ ++ (c, false) :: v₁).length)) ?_
  rw [hrot, ← hmap]
  exact Relation.ReflTransGen.single (WStepNoZip.rename _ f σ hfinj)

/-- Helper: `ruleB` in `WReachNoZip` — same-sign variant of `ruleA_noZip` (one `cutPasteSame`
plus rotate and rename). -/
theorem ruleB_noZip (a : ℕ) (b : Bool) (u₁ u₂ v₁ v₂ : List PLetter)
    (h1 : countLab u₁ a = 0) (h2 : countLab u₂ a = 0)
    (h3 : countLab v₁ a = 0) (h4 : countLab v₂ a = 0) :
    WReachNoZip (u₁ ++ (a, b) :: u₂ ++ v₁ ++ (a, b) :: v₂)
      (u₂ ++ (a, b) :: u₁ ++ wInv v₁ ++ (a, b) :: wInv v₂) := by
  obtain ⟨c, hc0⟩ := exists_fresh_label ((a, b) :: u₁ ++ u₂ ++ v₁ ++ v₂)
  have hca : c ≠ a := fun h => countLab_eq_zero_iff.mp hc0 (a, b) List.mem_cons_self h.symm
  have hcR : countLab (u₁ ++ u₂ ++ v₁ ++ v₂) c = 0 := by
    simp only [countLab_cons, countLab_append] at hc0 ⊢; omega
  have h1s : WStepNoZip (u₁ ++ (a, b) :: u₂ ++ v₁ ++ (a, b) :: v₂)
      (u₁ ++ wInv v₁ ++ (c, true) :: wInv v₂ ++ u₂ ++ [(c, true)]) := by
    refine WStepNoZip.cutPasteSame u₁ u₂ v₁ v₂ a c b ?_ ?_
    · simp only [countLab_append] at h1 h2 h3 h4 ⊢; omega
    · simp only [countLab_append, countLab_cons, hca.symm, ↓reduceIte] at hcR ⊢; omega
  have hrot : (u₁ ++ wInv v₁ ++ (c, true) :: wInv v₂ ++ u₂ ++ [(c, true)]).rotate
      (u₁ ++ wInv v₁ ++ (c, true) :: wInv v₂).length =
      u₂ ++ (c, true) :: u₁ ++ wInv v₁ ++ (c, true) :: wInv v₂ := by
    have heq : u₁ ++ wInv v₁ ++ (c, true) :: wInv v₂ ++ u₂ ++ [(c, true)] =
        (u₁ ++ wInv v₁ ++ (c, true) :: wInv v₂) ++ (u₂ ++ [(c, true)]) := by simp [List.append_assoc]
    rw [heq, List.rotate_append_length_eq]; simp [List.append_assoc]
  let f : ℕ → ℕ := fun z => if z = c then a else z
  let σ : ℕ → Bool := fun z => if z = c then !b else false
  have hfix : ∀ L : List PLetter, countLab L c = 0 →
      L.map (fun x => (f x.1, xor x.2 (σ x.1))) = L := fun L hL => by
    refine list_map_eq_self fun x hx => ?_
    rcases x with ⟨cx, bx⟩
    have hne : cx ≠ c := countLab_eq_zero_iff.mp hL (cx, bx) hx
    cases bx <;> simp [f, σ, hne]
  have hfinj : ∀ x ∈ (u₂ ++ (c, true) :: u₁ ++ wInv v₁ ++ (c, true) :: wInv v₂),
      ∀ y ∈ (u₂ ++ (c, true) :: u₁ ++ wInv v₁ ++ (c, true) :: wInv v₂), f x.1 = f y.1 → x.1 = y.1 := by
    have hnoa : ∀ z ∈ u₁ ++ u₂ ++ wInv v₁ ++ wInv v₂, z.1 ≠ a := countLab_eq_zero_iff.mp (by
      simp only [countLab_append, countLab_wInv]; omega)
    intro x hx y hy heq
    have hx' : x.1 = c ∨ x ∈ u₁ ++ u₂ ++ wInv v₁ ++ wInv v₂ := by
      simp only [List.mem_append, List.mem_cons, or_assoc] at hx ⊢
      rcases hx with h | rfl | h | h | rfl | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    have hy' : y.1 = c ∨ y ∈ u₁ ++ u₂ ++ wInv v₁ ++ wInv v₂ := by
      simp only [List.mem_append, List.mem_cons, or_assoc] at hy ⊢
      rcases hy with h | rfl | h | h | rfl | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    dsimp only [f] at heq
    split_ifs at heq with hxc hyc
    · exact hxc.trans hyc.symm
    · exfalso; rcases hy' with h | h; exact hyc h; exact hnoa y h heq.symm
    · exfalso; rcases hx' with h | h; exact hxc h; exact hnoa x h heq
    · exact heq
  have hmap : (u₂ ++ (c, true) :: u₁ ++ wInv v₁ ++ (c, true) :: wInv v₂).map
      (fun x => (f x.1, xor x.2 (σ x.1))) =
      u₂ ++ (a, b) :: u₁ ++ wInv v₁ ++ (a, b) :: wInv v₂ := by
    simp only [countLab_append] at hcR
    simp only [List.map_append, List.map_cons, hfix u₁ (by omega), hfix u₂ (by omega),
      hfix (wInv v₁) (by rw [countLab_wInv]; omega),
      hfix (wInv v₂) (by rw [countLab_wInv]; omega)]
    cases b <;> simp [f, σ]
  refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single h1s) ?_
  refine Relation.ReflTransGen.trans
    (Relation.ReflTransGen.single (WStepNoZip.rot _ (u₁ ++ wInv v₁ ++ (c, true) :: wInv v₂).length)) ?_
  rw [hrot, ← hmap]
  exact Relation.ReflTransGen.single (WStepNoZip.rename _ f σ hfinj)

/-- Helper: cyclic rotation `A ++ B ↦ B ++ A` in `WReachNoZip`. -/
theorem rot_append_noZip (A B : List PLetter) : WReachNoZip (A ++ B) (B ++ A) := by
  have h : (A ++ B).rotate A.length = B ++ A := List.rotate_append_length_eq A B
  rw [← h]
  exact Relation.ReflTransGen.single (WStepNoZip.rot (A ++ B) A.length)

/-- Helper: flipping the sign of a single label `a` in `WReachNoZip`. -/
theorem flipLabel_noZip (U : List PLetter) (a : ℕ) :
    WReachNoZip U (U.map fun x => (x.1, xor x.2 (x.1 == a))) :=
  Relation.ReflTransGen.single (WStepNoZip.rename U id (fun z => z == a) fun _ _ _ _ h => h)

private lemma map_flipLabel_of_countLab_zero {L : List PLetter} {a : ℕ} (h : countLab L a = 0) :
    L.map (fun x => (x.1, xor x.2 (x.1 == a))) = L := by
  refine list_map_eq_self fun x hx => ?_
  rcases x with ⟨cx, bx⟩
  have hne : cx ≠ a := countLab_eq_zero_iff.mp h (cx, bx) hx
  cases bx <;> simp [hne]

/-- Sliding a crosscap `[y, y]` past any split `A ++ B`: `A ++ B ++ [y, y] ⇝ B ++ A ++ [y, y]`
without `zip` (`WordSlide.slide_cap`). -/
theorem slide_cap_noZip (y : PLetter) (A B : List PLetter)
    (hA : countLab A y.1 = 0) (hB : countLab B y.1 = 0) :
    WReachNoZip (A ++ B ++ [y, y]) (B ++ A ++ [y, y]) := by
  have hA' : countLab (wInv A) y.1 = 0 := by rw [countLab_wInv]; exact hA
  have hB' : countLab (wInv B) y.1 = 0 := by rw [countLab_wInv]; exact hB
  have c0 : WReachNoZip (A ++ B ++ [y, y]) (y :: A ++ B ++ [y]) := by
    have h := rot_append_noZip (A ++ B ++ [y]) [y]
    simpa [List.append_assoc] using h
  have c1 : WReachNoZip (y :: A ++ B ++ [y]) (A ++ y :: wInv B ++ [y]) := by
    have h := ruleB_noZip y.1 y.2 [] A B [] rfl hA hB rfl
    simpa [wInv_nil, List.append_assoc] using h
  have c2 : WReachNoZip (A ++ y :: wInv B ++ [y]) (y :: wInv B ++ y :: A) := by
    have h := rot_append_noZip A (y :: wInv B ++ [y])
    simpa [List.append_assoc] using h
  have c3 : WReachNoZip (y :: wInv B ++ y :: A) (wInv B ++ y :: y :: wInv A) := by
    have h := ruleB_noZip y.1 y.2 [] (wInv B) [] A rfl hB' rfl hA
    simpa [wInv_nil, List.append_assoc] using h
  have c4 : WReachNoZip (wInv B ++ y :: y :: wInv A) (y :: y :: wInv A ++ wInv B) := by
    have h := rot_append_noZip (wInv B) (y :: y :: wInv A)
    simpa [List.append_assoc] using h
  have c5 : WReachNoZip (y :: y :: wInv A ++ wInv B) (B ++ A ++ [pInv y, pInv y]) := by
    have h : wInv (y :: y :: wInv A ++ wInv B) = B ++ A ++ [pInv y, pInv y] := by
      simp [wInv_append, wInv_cons, wInv_wInv, List.append_assoc]
    rw [← h]
    exact Relation.ReflTransGen.single (WStepNoZip.rev _)
  have c6 : WReachNoZip (B ++ A ++ [pInv y, pInv y]) (B ++ A ++ [y, y]) := by
    have h : (B ++ A ++ [pInv y, pInv y]).map (fun x => (x.1, xor x.2 (x.1 == y.1))) =
        B ++ A ++ [y, y] := by
      simp only [List.map_append, map_flipLabel_of_countLab_zero hB,
        map_flipLabel_of_countLab_zero hA, List.map_cons, List.map_nil, pInv]
      rcases y with ⟨c, b⟩; cases b <;> simp
    rw [← h]
    exact flipLabel_noZip _ y.1
  exact c0.trans (c1.trans (c2.trans (c3.trans (c4.trans (c5.trans c6)))))

/-- Sliding a handle `[u, v, pInv u, pInv v]` past any split `A ++ B` without `zip`
(`WordSlide.slide_hnd`). -/
theorem slide_hnd_noZip (u v : PLetter) (huv : u.1 ≠ v.1) (A B : List PLetter)
    (hAu : countLab A u.1 = 0) (hBu : countLab B u.1 = 0)
    (hAv : countLab A v.1 = 0) (hBv : countLab B v.1 = 0) :
    WReachNoZip (A ++ B ++ [u, v, pInv u, pInv v]) (B ++ A ++ [u, v, pInv u, pInv v]) := by
  have hvu : v.1 ≠ u.1 := huv.symm
  have n1 : countLab [pInv v] u.1 = 0 := by simp [countLab_cons, countLab_nil, pInv, hvu]
  have n2 : countLab [v] u.1 = 0 := by simp [countLab_cons, countLab_nil, hvu]
  have n3 : countLab [u] v.1 = 0 := by simp [countLab_cons, countLab_nil, huv]
  have n4 : countLab [pInv u] v.1 = 0 := by simp [countLab_cons, countLab_nil, pInv, huv]
  have c0 : WReachNoZip (A ++ B ++ [u, v, pInv u, pInv v]) (B ++ u :: v :: pInv u :: pInv v :: A) := by
    have h := rot_append_noZip A (B ++ [u, v, pInv u, pInv v])
    simpa [List.append_assoc] using h
  have c1 : WReachNoZip (B ++ u :: v :: pInv u :: pInv v :: A)
      (u :: B ++ pInv v :: A ++ pInv u :: [v]) := by
    have h := ruleA_noZip u.1 u.2 B [] [v] (pInv v :: A) hBu rfl n2
      (by simp [countLab_cons, pInv, hvu, hAu])
    simpa [pInv, List.append_assoc] using h
  have c2 : WReachNoZip (u :: B ++ pInv v :: A ++ pInv u :: [v])
      (pInv u :: v :: u :: B ++ pInv v :: A) := by
    have h := rot_append_noZip (u :: B ++ pInv v :: A) [pInv u, v]
    simpa [List.append_assoc] using h
  have c3 : WReachNoZip (pInv u :: v :: u :: B ++ pInv v :: A)
      (u :: v :: pInv u :: A ++ pInv v :: B) := by
    have h := ruleA_noZip v.1 v.2 [pInv u] [u] B A n4 n3 hBv hAv
    simpa [pInv, List.append_assoc] using h
  have c4 : WReachNoZip (u :: v :: pInv u :: A ++ pInv v :: B)
      (pInv v :: B ++ u :: v :: pInv u :: A) := by
    have h := rot_append_noZip (u :: v :: pInv u :: A) (pInv v :: B)
    simpa [List.append_assoc] using h
  have c5 : WReachNoZip (pInv v :: B ++ u :: v :: pInv u :: A)
      (u :: pInv v :: B ++ A ++ pInv u :: [v]) := by
    have h := ruleA_noZip u.1 u.2 (pInv v :: B) [] [v] A
      (by simp [countLab_cons, pInv, hvu, hBu]) rfl n2 hAu
    simpa [pInv, List.append_assoc] using h
  have c6 : WReachNoZip (u :: pInv v :: B ++ A ++ pInv u :: [v])
      (B ++ A ++ [pInv u, v, u, pInv v]) := by
    have h := rot_append_noZip [u, pInv v] (B ++ A ++ [pInv u, v])
    simpa [List.append_assoc] using h
  have c7 : WReachNoZip (B ++ A ++ [pInv u, v, u, pInv v])
      (B ++ A ++ [u, v, pInv u, pInv v]) := by
    have h : (B ++ A ++ [pInv u, v, u, pInv v]).map (fun x => (x.1, xor x.2 (x.1 == u.1))) =
        B ++ A ++ [u, v, pInv u, pInv v] := by
      simp only [List.map_append, map_flipLabel_of_countLab_zero hBu,
        map_flipLabel_of_countLab_zero hAu, List.map_cons, List.map_nil, pInv]
      rcases u with ⟨cu, bu⟩; rcases v with ⟨cv, bv⟩
      dsimp only at huv hvu
      cases bu <;> cases bv <;> simp [hvu]
    rw [← h]
    exact flipLabel_noZip _ u.1
  exact c0.trans (c1.trans (c2.trans (c3.trans (c4.trans (c5.trans (c6.trans c7))))))

/-- Disjointness of label sets of two words. -/
def DisjLab (U V : List PLetter) : Prop :=
  ∀ x ∈ U, countLab V x.1 = 0

theorem DisjLab.symm {U V : List PLetter} (h : DisjLab U V) : DisjLab V U := by
  intro y hy
  refine countLab_eq_zero_iff.mpr fun x hx heq => ?_
  exact countLab_eq_zero_iff.mp (h x hx) y hy heq.symm

theorem DisjLab.append_right {U V₁ V₂ : List PLetter} (h1 : DisjLab U V₁) (h2 : DisjLab U V₂) :
    DisjLab U (V₁ ++ V₂) := fun x hx => by
  rw [countLab_append, h1 x hx, h2 x hx]

theorem DisjLab.wInv_right {U V : List PLetter} (h : DisjLab U V) : DisjLab U (wInv V) := fun x hx => by
  rw [countLab_wInv]; exact h x hx

theorem DisjLab.wInv_left {U V : List PLetter} (h : DisjLab U V) : DisjLab (wInv U) V :=
  (h.symm.wInv_right).symm

/-- A product of disjoint handles and crosscaps (`h` handles and `c` crosscaps, in any order). -/
inductive SurfaceBlocks : ℕ → ℕ → List PLetter → Prop
  | nil : SurfaceBlocks 0 0 []
  | cons_hnd {h c : ℕ} {H : List PLetter} (u v : PLetter) (huv : u.1 ≠ v.1)
      (hdisj : DisjLab [u, v, pInv u, pInv v] H) :
      SurfaceBlocks h c H → SurfaceBlocks (h + 1) c ([u, v, pInv u, pInv v] ++ H)
  | cons_cap {h c : ℕ} {H : List PLetter} (y : PLetter)
      (hdisj : DisjLab [y, y] H) :
      SurfaceBlocks h c H → SurfaceBlocks h (c + 1) ([y, y] ++ H)

theorem SurfaceBlocks.append {h₁ c₁ h₂ c₂ : ℕ} {H₁ H₂ : List PLetter}
    (hB₁ : SurfaceBlocks h₁ c₁ H₁) (hB₂ : SurfaceBlocks h₂ c₂ H₂) (hdisj : DisjLab H₁ H₂) :
    SurfaceBlocks (h₁ + h₂) (c₁ + c₂) (H₁ ++ H₂) := by
  induction hB₁ with
  | nil => simpa using hB₂
  | @cons_hnd h c H u v huv hd _ ih =>
    have h1 : DisjLab [u, v, pInv u, pInv v] H₂ := fun x hx =>
      hdisj x (List.mem_append_left H hx)
    have h2 : DisjLab H H₂ := fun x hx => hdisj x (List.mem_append_right _ hx)
    have hr := SurfaceBlocks.cons_hnd u v huv (hd.append_right h1) (ih h2)
    simpa [Nat.add_assoc, Nat.add_comm, List.append_assoc] using hr
  | @cons_cap h c H y hd _ ih =>
    have h1 : DisjLab [y, y] H₂ := fun x hx => hdisj x (List.mem_append_left H hx)
    have h2 : DisjLab H H₂ := fun x hx => hdisj x (List.mem_append_right _ hx)
    have hr := SurfaceBlocks.cons_cap y (hd.append_right h1) (ih h2)
    simpa [Nat.add_assoc, Nat.add_comm, List.append_assoc] using hr

theorem SurfaceBlocks.wInv_blocks {h c : ℕ} {H : List PLetter} (hB : SurfaceBlocks h c H) :
    SurfaceBlocks h c (wInv H) := by
  induction hB with
  | nil => exact SurfaceBlocks.nil
  | @cons_hnd h c H u v huv hd _ ih =>
    have hw : wInv ([u, v, pInv u, pInv v] ++ H) = wInv H ++ [v, u, pInv v, pInv u] := by
      simp [wInv_append, wInv_cons, wInv_nil, pInv_pInv, List.append_assoc]
    rw [hw]
    have h1 : SurfaceBlocks 1 0 [v, u, pInv v, pInv u] := by
      have := SurfaceBlocks.cons_hnd v u huv.symm (fun _ _ => rfl) SurfaceBlocks.nil
      simpa using this
    have hdisj : DisjLab (wInv H) [v, u, pInv v, pInv u] := by
      intro x hx
      have hd' := hd.symm.wInv_left x hx
      simp only [countLab_cons, countLab_nil, pInv] at hd' ⊢
      omega
    simpa [Nat.add_zero] using ih.append h1 hdisj
  | @cons_cap h c H y hd _ ih =>
    have hw : wInv ([y, y] ++ H) = wInv H ++ [pInv y, pInv y] := by
      simp [wInv_append, wInv_cons, wInv_nil, List.append_assoc]
    rw [hw]
    have h1 : SurfaceBlocks 0 1 [pInv y, pInv y] := by
      have := SurfaceBlocks.cons_cap (pInv y) (fun _ _ => rfl) SurfaceBlocks.nil
      simpa using this
    have hdisj : DisjLab (wInv H) [pInv y, pInv y] := by
      intro x hx
      have hd' := hd.symm.wInv_left x hx
      simp only [countLab_cons, countLab_nil, pInv] at hd' ⊢
      omega
    simpa [Nat.add_zero] using ih.append h1 hdisj

/-- Sliding any `SurfaceBlocks` `H` past `A ++ B`: `A ++ B ++ H ⇝ B ++ A ++ H` without `zip`. -/
theorem slide_blocks_noZip {h c : ℕ} {H A B : List PLetter} (hB : SurfaceBlocks h c H)
    (hA : DisjLab H A) (hB' : DisjLab H B) :
    WReachNoZip (A ++ B ++ H) (B ++ A ++ H) := by
  induction hB generalizing A B with
  | nil =>
    simpa using rot_append_noZip A B
  | @cons_hnd h c H u v huv hd _ ih =>
    have hAu : countLab A u.1 = 0 := hA u (by simp)
    have hBu : countLab B u.1 = 0 := hB' u (by simp)
    have hAv : countLab A v.1 = 0 := hA v (by simp)
    have hBv : countLab B v.1 = 0 := hB' v (by simp)
    have hHA : DisjLab H A := fun x hx => hA x (List.mem_append_right _ hx)
    have hHB : DisjLab H B := fun x hx => hB' x (List.mem_append_right _ hx)
    let U := [u, v, pInv u, pInv v]
    have hHU : DisjLab H U := hd.symm
    have s1 : WReachNoZip (A ++ B ++ (U ++ H)) ((H ++ A) ++ B ++ U) := by
      have h := rot_append_noZip (A ++ B ++ U) H
      simpa [List.append_assoc] using h
    have s2 : WReachNoZip ((H ++ A) ++ B ++ U) (B ++ (H ++ A) ++ U) :=
      slide_hnd_noZip u v huv (H ++ A) B
        (by rw [countLab_append, hd u (by simp), hAu]) hBu
        (by rw [countLab_append, hd v (by simp), hAv]) hBv
    have s3 : WReachNoZip (B ++ (H ++ A) ++ U) ((A ++ U) ++ B ++ H) := by
      have h := rot_append_noZip (B ++ H) (A ++ U)
      simpa [List.append_assoc] using h
    have s4 : WReachNoZip ((A ++ U) ++ B ++ H) (B ++ A ++ (U ++ H)) := by
      have h := ih (hHA.append_right hHU) hHB
      simpa [List.append_assoc] using h
    exact s1.trans (s2.trans (s3.trans s4))
  | @cons_cap h c H y hd _ ih =>
    have hAy : countLab A y.1 = 0 := hA y (by simp)
    have hBy : countLab B y.1 = 0 := hB' y (by simp)
    have hHA : DisjLab H A := fun x hx => hA x (List.mem_append_right _ hx)
    have hHB : DisjLab H B := fun x hx => hB' x (List.mem_append_right _ hx)
    let U := [y, y]
    have hHU : DisjLab H U := hd.symm
    have s1 : WReachNoZip (A ++ B ++ (U ++ H)) ((H ++ A) ++ B ++ U) := by
      have h := rot_append_noZip (A ++ B ++ U) H
      simpa [List.append_assoc] using h
    have s2 : WReachNoZip ((H ++ A) ++ B ++ U) (B ++ (H ++ A) ++ U) :=
      slide_cap_noZip y (H ++ A) B (by rw [countLab_append, hd y (by simp), hAy]) hBy
    have s3 : WReachNoZip (B ++ (H ++ A) ++ U) ((A ++ U) ++ B ++ H) := by
      have h := rot_append_noZip (B ++ H) (A ++ U)
      simpa [List.append_assoc] using h
    have s4 : WReachNoZip ((A ++ U) ++ B ++ H) (B ++ A ++ (U ++ H)) := by
      have h := ih (hHA.append_right hHU) hHB
      simpa [List.append_assoc] using h
    exact s1.trans (s2.trans (s3.trans s4))

/-- Every `SurfaceWord` `W` produces a `SurfaceBlocks W.numHandles W.numCrosscaps (surfaceWordToPaired W)`. -/
theorem surfaceWordToPaired_blocks (W : SurfaceWord) :
    SurfaceBlocks W.numHandles W.numCrosscaps (surfaceWordToPaired W) := by
  have haux : ∀ (W : SurfaceWord) (k : ℕ),
      SurfaceBlocks W.numHandles W.numCrosscaps (surfaceWordToPairedAux W k) := by
    intro W
    induction W with
    | nil => intro k; exact SurfaceBlocks.nil
    | cons a rest ih =>
      intro k
      cases a
      · rw [SurfaceWord.numHandles_cons_handle, SurfaceWord.numCrosscaps_cons_handle]
        have hdisj : DisjLab [(k, true), (k + 1, true), pInv (k, true), pInv (k + 1, true)]
            (surfaceWordToPairedAux rest (k + 2)) := by
          intro x hx
          refine countLab_eq_zero_iff.mpr fun y hy heq => ?_
          have hlab := surfaceWordToPairedAux_labels rest (k + 2) y hy
          simp only [List.mem_cons, List.not_mem_nil, or_false, pInv] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> omega
        exact SurfaceBlocks.cons_hnd (k, true) (k + 1, true) (by omega) hdisj (ih (k + 2))
      · rw [SurfaceWord.numHandles_cons_crosscap, SurfaceWord.numCrosscaps_cons_crosscap]
        have hdisj : DisjLab [(k, true), (k, true)] (surfaceWordToPairedAux rest (k + 1)) := by
          intro x hx
          refine countLab_eq_zero_iff.mpr fun y hy heq => ?_
          have hlab := surfaceWordToPairedAux_labels rest (k + 1) y hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> omega
        exact SurfaceBlocks.cons_cap (k, true) hdisj (ih (k + 1))
  exact haux W 0

/-- When `SurfaceBlocks h c H`, `H` can be renamed to `canonicalHandles h` if `c = 0`, or to
`canonicalCrosscaps (2 * h + c)` if `0 < c`, using ONLY `WReachNoZip`! -/
theorem surfaceBlocks_to_canonical_noZip :
    ∀ (h c : ℕ) (H : List PLetter), SurfaceBlocks h c H →
      (c = 0 → WReachNoZip H (canonicalHandles h)) ∧
      (0 < c → WReachNoZip H (canonicalCrosscaps (2 * h + c))) := by
  -- Helper: rename a pure-handle product `SurfaceBlocks h 0 H` to `canonicalHandles h`,
  -- and rename a pure-crosscap product `SurfaceBlocks 0 c H` to `canonicalCrosscaps c`.
  have hren_hnd : ∀ (h k : ℕ) (H : List PLetter), SurfaceBlocks h 0 H →
      ∃ (f : ℕ → ℕ) (σ : ℕ → Bool),
        (∀ x ∈ H, ∀ y ∈ H, f x.1 = f y.1 → x.1 = y.1) ∧
        (∀ x ∈ H, k ≤ f x.1 ∧ f x.1 < k + 2 * h) ∧
        H.map (fun x => (f x.1, xor x.2 (σ x.1))) =
          surfaceWordToPairedAux (List.replicate h .handle) k := by
    intro h
    induction h with
    | zero =>
      intro k H hB
      cases hB
      exact ⟨id, fun _ => false, fun _ h => by simp at h, fun _ h => by simp at h, rfl⟩
    | succ h ih =>
      intro k H hB
      cases hB with
      | @cons_hnd _ _ H' u v huv hdisj hB' =>
        obtain ⟨f', σ', hfinj', hfbd', hmap'⟩ := ih (k + 2) H' hB'
        let f : ℕ → ℕ := fun z => if z = u.1 then k else if z = v.1 then k + 1 else f' z
        let σ : ℕ → Bool := fun z => if z = u.1 then !u.2 else if z = v.1 then !v.2 else σ' z
        have hnotH' : ∀ y ∈ H', y.1 ≠ u.1 ∧ y.1 ≠ v.1 := fun y hy =>
          ⟨countLab_eq_zero_iff.mp (hdisj u (by simp)) y hy,
           countLab_eq_zero_iff.mp (hdisj v (by simp)) y hy⟩
        have hfixH' : H'.map (fun x => (f x.1, xor x.2 (σ x.1))) =
            H'.map (fun x => (f' x.1, xor x.2 (σ' x.1))) := by
          refine List.map_congr_left fun y hy => ?_
          obtain ⟨h1, h2⟩ := hnotH' y hy
          simp [f, σ, h1, h2]
        refine ⟨f, σ, ?_, ?_, ?_⟩
        · intro x hx y hy heq
          have hx' : x.1 = u.1 ∨ x.1 = v.1 ∨ x ∈ H' := by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, pInv] at hx
            rcases hx with (rfl | rfl | rfl | rfl) | h
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr h)
          have hy' : y.1 = u.1 ∨ y.1 = v.1 ∨ y ∈ H' := by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, pInv] at hy
            rcases hy with (rfl | rfl | rfl | rfl) | h
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr h)
          dsimp only [f] at heq
          by_cases hxu : x.1 = u.1
          · rw [if_pos hxu] at heq
            by_cases hyu : y.1 = u.1
            · exact hxu.trans hyu.symm
            · rw [if_neg hyu] at heq
              by_cases hyv : y.1 = v.1
              · rw [if_pos hyv] at heq; omega
              · rw [if_neg hyv] at heq
                rcases hy' with h | h | h
                · exact absurd h hyu
                · exact absurd h hyv
                · have := hfbd' y h; omega
          · rw [if_neg hxu] at heq
            by_cases hxv : x.1 = v.1
            · rw [if_pos hxv] at heq
              by_cases hyu : y.1 = u.1
              · rw [if_pos hyu] at heq; omega
              · rw [if_neg hyu] at heq
                by_cases hyv : y.1 = v.1
                · exact hxv.trans hyv.symm
                · rw [if_neg hyv] at heq
                  rcases hy' with h | h | h
                  · exact absurd h hyu
                  · exact absurd h hyv
                  · have := hfbd' y h; omega
            · rw [if_neg hxv] at heq
              rcases hx' with h1 | h1 | hxH
              · exact absurd h1 hxu
              · exact absurd h1 hxv
              · have hbx := hfbd' x hxH
                by_cases hyu : y.1 = u.1
                · rw [if_pos hyu] at heq; omega
                · rw [if_neg hyu] at heq
                  by_cases hyv : y.1 = v.1
                  · rw [if_pos hyv] at heq; omega
                  · rw [if_neg hyv] at heq
                    rcases hy' with h2 | h2 | hyH
                    · exact absurd h2 hyu
                    · exact absurd h2 hyv
                    · exact hfinj' x hxH y hyH heq
        · intro x hx
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, pInv] at hx
          rcases hx with (rfl | rfl | rfl | rfl) | hxH
          · simp only [f, ↓reduceIte]; omega
          · simp only [f, huv.symm, ↓reduceIte]; omega
          · simp only [f, ↓reduceIte]; omega
          · simp only [f, huv.symm, ↓reduceIte]; omega
          · obtain ⟨h1, h2⟩ := hnotH' x hxH
            have hb := hfbd' x hxH
            simp only [f, h1, h2, ↓reduceIte]; omega
        · rw [List.map_append, hfixH', hmap']
          simp only [List.replicate_succ, surfaceWordToPairedAux, List.map_cons, List.map_nil,
            List.cons_append, List.nil_append, pInv]
          rcases u with ⟨cu, bu⟩; rcases v with ⟨cv, bv⟩
          dsimp only at huv
          cases bu <;> cases bv <;> simp only [f, σ, huv, huv.symm, ↓reduceIte, Bool.not_true,
            Bool.not_false, Bool.xor_true, Bool.xor_false]
  have hren_cap : ∀ (c k : ℕ) (H : List PLetter), SurfaceBlocks 0 c H →
      ∃ (f : ℕ → ℕ) (σ : ℕ → Bool),
        (∀ x ∈ H, ∀ y ∈ H, f x.1 = f y.1 → x.1 = y.1) ∧
        (∀ x ∈ H, k ≤ f x.1 ∧ f x.1 < k + c) ∧
        H.map (fun x => (f x.1, xor x.2 (σ x.1))) =
          surfaceWordToPairedAux (List.replicate c .crosscap) k := by
    intro c
    induction c with
    | zero =>
      intro k H hB
      cases hB
      exact ⟨id, fun _ => false, fun _ h => by simp at h, fun _ h => by simp at h, rfl⟩
    | succ c ih =>
      intro k H hB
      cases hB with
      | @cons_cap _ _ H' y hdisj hB' =>
        obtain ⟨f', σ', hfinj', hfbd', hmap'⟩ := ih (k + 1) H' hB'
        let f : ℕ → ℕ := fun z => if z = y.1 then k else f' z
        let σ : ℕ → Bool := fun z => if z = y.1 then !y.2 else σ' z
        have hnotH' : ∀ z ∈ H', z.1 ≠ y.1 := fun z hz =>
          countLab_eq_zero_iff.mp (hdisj y (by simp)) z hz
        have hfixH' : H'.map (fun x => (f x.1, xor x.2 (σ x.1))) =
            H'.map (fun x => (f' x.1, xor x.2 (σ' x.1))) := by
          refine List.map_congr_left fun z hz => ?_
          simp [f, σ, hnotH' z hz]
        refine ⟨f, σ, ?_, ?_, ?_⟩
        · intro x hx z hz heq
          have hx' : x.1 = y.1 ∨ x ∈ H' := by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with (rfl | rfl) | h
            · exact Or.inl rfl
            · exact Or.inl rfl
            · exact Or.inr h
          have hz' : z.1 = y.1 ∨ z ∈ H' := by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with (rfl | rfl) | h
            · exact Or.inl rfl
            · exact Or.inl rfl
            · exact Or.inr h
          dsimp only [f] at heq
          by_cases hxy : x.1 = y.1
          · simp only [hxy, ↓reduceIte] at heq
            by_cases hzy : z.1 = y.1
            · exact hxy.trans hzy.symm
            · simp only [hzy, ↓reduceIte] at heq
              rcases hz' with h | h
              · exact absurd h hzy
              · have := hfbd' z h; omega
          · simp only [hxy, ↓reduceIte] at heq
            rcases hx' with h1 | hxH
            · exact absurd h1 hxy
            · have hbx := hfbd' x hxH
              by_cases hzy : z.1 = y.1
              · simp only [hzy, ↓reduceIte] at heq; omega
              · simp only [hzy, ↓reduceIte] at heq
                rcases hz' with h2 | hzH
                · exact absurd h2 hzy
                · exact hfinj' x hxH z hzH heq
        · intro x hx
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with (rfl | rfl) | hxH
          · simp only [f, ↓reduceIte]; omega
          · simp only [f, ↓reduceIte]; omega
          · have hb := hfbd' x hxH; simp only [f, hnotH' x hxH, ↓reduceIte]; omega
        · rw [List.map_append, hfixH', hmap']
          simp only [List.replicate_succ, surfaceWordToPairedAux, List.map_cons, List.map_nil,
            List.cons_append, List.nil_append]
          rcases y with ⟨cy, by_⟩
          cases by_ <;> simp only [f, σ, ↓reduceIte, Bool.not_true, Bool.not_false,
            Bool.xor_true, Bool.xor_false]
  -- Helper: extract one handle from `SurfaceBlocks (h + 1) c H` as a split `H = A ++ [u, v, u⁻¹, v⁻¹] ++ B`.
  have hsplit_hnd : ∀ (h c : ℕ) (H : List PLetter), SurfaceBlocks (h + 1) c H →
      ∃ (u v : PLetter) (A B : List PLetter),
        u.1 ≠ v.1 ∧ H = A ++ [u, v, pInv u, pInv v] ++ B ∧
        DisjLab [u, v, pInv u, pInv v] (A ++ B) ∧ SurfaceBlocks h c (A ++ B) := by
    intro h c H hB
    generalize hh1 : h + 1 = h' at hB
    induction hB generalizing h with
    | nil => omega
    | @cons_hnd h0 c0 H0 u v huv hdisj hB0 _ =>
      have hh : h0 = h := by omega
      subst hh
      exact ⟨u, v, [], H0, huv, by simp, by simpa using hdisj, by simpa using hB0⟩
    | @cons_cap h0 c0 H0 y hdisj hB0 ih =>
      obtain ⟨u, v, A, B, huv, hH0, hduv, hAB⟩ := ih h hh1
      refine ⟨u, v, [y, y] ++ A, B, huv, by rw [hH0]; simp [List.append_assoc], ?_, ?_⟩
      · intro x hx
        have h1 : countLab [y, y] x.1 = 0 :=
          hdisj.symm x (by rw [hH0]; exact List.mem_append_left B (List.mem_append_right A hx))
        rw [List.append_assoc, countLab_append, h1, Nat.zero_add]
        exact hduv x hx
      · have hd' : DisjLab [y, y] (A ++ B) := fun x hx => by
          have := hdisj x hx
          rw [hH0, countLab_append, countLab_append] at this
          rw [countLab_append]; omega
        simpa [List.append_assoc] using SurfaceBlocks.cons_cap y hd' hAB
  -- Helper: extract one crosscap from `SurfaceBlocks h (c + 1) H` as a split `H = A ++ [y, y] ++ B`.
  have hsplit_cap : ∀ (h c : ℕ) (H : List PLetter), SurfaceBlocks h (c + 1) H →
      ∃ (y : PLetter) (A B : List PLetter),
        H = A ++ [y, y] ++ B ∧ DisjLab [y, y] (A ++ B) ∧ SurfaceBlocks h c (A ++ B) := by
    intro h c H hB
    generalize hc1 : c + 1 = c' at hB
    induction hB generalizing c with
    | nil => omega
    | @cons_hnd h0 c0 H0 u v huv hdisj hB0 ih =>
      obtain ⟨y, A, B, hH0, hdy, hAB⟩ := ih c hc1
      refine ⟨y, [u, v, pInv u, pInv v] ++ A, B, by rw [hH0]; simp [List.append_assoc], ?_, ?_⟩
      · intro x hx
        have h1 : countLab [u, v, pInv u, pInv v] x.1 = 0 :=
          hdisj.symm x (by rw [hH0]; exact List.mem_append_left B (List.mem_append_right A hx))
        rw [List.append_assoc, countLab_append, h1, Nat.zero_add]
        exact hdy x hx
      · have hd' : DisjLab [u, v, pInv u, pInv v] (A ++ B) := fun x hx => by
          have := hdisj x hx
          rw [hH0, countLab_append, countLab_append] at this
          rw [countLab_append]; omega
        simpa [List.append_assoc] using SurfaceBlocks.cons_hnd u v huv hd' hAB
    | @cons_cap h0 c0 H0 y hdisj hB0 _ =>
      have hc : c0 = c := by omega
      subst hc
      exact ⟨y, [], H0, by simp, by simpa using hdisj, by simpa using hB0⟩
  -- Helper: reduce `SurfaceBlocks h (c + 1) H` to `SurfaceBlocks 0 (2 * h + (c + 1)) H'` via `WReachNoZip`.
  have hreduce : ∀ (h c : ℕ) (H : List PLetter), SurfaceBlocks h (c + 1) H →
      ∃ H', SurfaceBlocks 0 (2 * h + (c + 1)) H' ∧ WReachNoZip H H' := by
    intro h
    induction h with
    | zero =>
      intro c H hB
      exact ⟨H, by simpa using hB, Relation.ReflTransGen.refl⟩
    | succ h ih =>
      intro c H hB
      obtain ⟨u, v, A, B, huv, rfl, hduv, hAB⟩ := hsplit_hnd h (c + 1) H hB
      let U := [u, v, pInv u, pInv v]
      have hAu : countLab A u.1 = 0 := by
        have := hduv u (by simp); rw [countLab_append] at this; omega
      have hBu : countLab B u.1 = 0 := by
        have := hduv u (by simp); rw [countLab_append] at this; omega
      have hAv : countLab A v.1 = 0 := by
        have := hduv v (by simp); rw [countLab_append] at this; omega
      have hBv : countLab B v.1 = 0 := by
        have := hduv v (by simp); rw [countLab_append] at this; omega
      -- Move `U` to the front while preserving `A ++ B`:
      -- `A ++ U ++ B ⇝ B ++ A ++ U ⇝ A ++ B ++ U ⇝ U ++ (A ++ B)`.
      have hm1 : WReachNoZip (A ++ U ++ B) (B ++ A ++ U) := by
        have r1 := rot_append_noZip (A ++ U) B
        have r2 := rot_append_noZip B (A ++ U)
        -- Actually `rot_append_noZip (A ++ U) B` gives `B ++ A ++ U` directly!
        simpa [List.append_assoc] using r1
      have hm2 : WReachNoZip (B ++ A ++ U) (A ++ B ++ U) :=
        slide_hnd_noZip u v huv B A hBu hAu hBv hAv
      have hm3 : WReachNoZip (A ++ B ++ U) (U ++ (A ++ B)) :=
        rot_append_noZip (A ++ B) U
      -- Now extract a crosscap `[y, y]` from `A ++ B = P ++ [y, y] ++ Q` (`SurfaceBlocks h c (P ++ Q)`).
      obtain ⟨y, P, Q, hAB_eq, hdy, hPQ⟩ := hsplit_cap h c (A ++ B) hAB
      have hUy : countLab U y.1 = 0 := by
        have := hduv.symm y (by rw [hAB_eq]; simp)
        exact this
      have hPy : countLab P y.1 = 0 := by
        have := hdy y (by simp); rw [countLab_append] at this; omega
      have hQy : countLab Q y.1 = 0 := by
        have := hdy y (by simp); rw [countLab_append] at this; omega
      -- Move `[y, y]` immediately after `U` while preserving `P ++ Q`:
      -- `U ++ (P ++ [y, y] ++ Q) ⇝ (Q ++ U) ++ P ++ [y, y] ⇝ P ++ (Q ++ U) ++ [y, y] ⇝ U ++ [y, y] ++ (P ++ Q)`.
      have hm4 : WReachNoZip (U ++ (P ++ [y, y] ++ Q)) ((Q ++ U) ++ P ++ [y, y]) := by
        have h := rot_append_noZip (U ++ P ++ [y, y]) Q
        simpa [List.append_assoc] using h
      have hm5 : WReachNoZip ((Q ++ U) ++ P ++ [y, y]) (P ++ (Q ++ U) ++ [y, y]) :=
        slide_cap_noZip y (Q ++ U) P (by rw [countLab_append, hQy, hUy]) hPy
      have hm6 : WReachNoZip (P ++ (Q ++ U) ++ [y, y]) (U ++ [y, y] ++ (P ++ Q)) := by
        have h := rot_append_noZip (P ++ Q) (U ++ [y, y])
        simpa [List.append_assoc] using h
      -- Apply `dyck_adj_noZip` to `U ++ [y, y] ++ (P ++ Q)`:
      have hPQ_u : countLab (P ++ Q) u.1 = 0 := by
        have := hduv u (by simp); rw [hAB_eq, countLab_append, countLab_append] at this
        rw [countLab_append]; omega
      have hPQ_v : countLab (P ++ Q) v.1 = 0 := by
        have := hduv v (by simp); rw [hAB_eq, countLab_append, countLab_append] at this
        rw [countLab_append]; omega
      have hPQ_y : countLab (P ++ Q) y.1 = 0 := hdy y (by simp)
      have huy : u.1 ≠ y.1 := fun h => by
        have := hduv u (by simp); rw [hAB_eq, countLab_append, countLab_append, countLab_cons, h] at this
        simp at this
      have hvy : v.1 ≠ y.1 := fun h => by
        have := hduv v (by simp); rw [hAB_eq, countLab_append, countLab_append, countLab_cons, h] at this
        simp at this
      obtain ⟨e, f, g, hePQ, hfPQ, hgPQ, hef, heg, hfg, hdyck⟩ :=
        dyck_adj_noZip (P ++ Q) u.1 v.1 y.1 u.2 v.2 y.2 hPQ_u hPQ_v hPQ_y huv huy hvy
      have hblocks3 : SurfaceBlocks h ((c + 2) + 1)
          ((g, true) :: (g, true) :: (e, true) :: (e, true) :: (f, true) :: (f, true) :: wInv (P ++ Q)) := by
        have hb0 : SurfaceBlocks h c (wInv (P ++ Q)) := hPQ.wInv_blocks
        have hd_f : DisjLab [(f, true), (f, true)] (wInv (P ++ Q)) := fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> rw [countLab_wInv] <;> exact hfPQ
        have hb1 := SurfaceBlocks.cons_cap (f, true) hd_f hb0
        have hd_e : DisjLab [(e, true), (e, true)] ([(f, true), (f, true)] ++ wInv (P ++ Q)) := fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;>
            simp [countLab_append, countLab_cons, countLab_nil, countLab_wInv, hef.symm, hePQ]
        have hb2 := SurfaceBlocks.cons_cap (e, true) hd_e hb1
        have hd_g : DisjLab [(g, true), (g, true)]
            ([(e, true), (e, true)] ++ ([(f, true), (f, true)] ++ wInv (P ++ Q))) := fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;>
            simp [countLab_append, countLab_cons, countLab_nil, countLab_wInv, heg, hfg, hgPQ]
        have hb3 := SurfaceBlocks.cons_cap (g, true) hd_g hb2
        simpa [List.append_assoc] using hb3
      obtain ⟨H', hB', hreach'⟩ := ih (c + 2) _ hblocks3
      refine ⟨H', ?_, ?_⟩
      · have heq : 2 * (h + 1) + (c + 1) = 2 * h + (c + 2 + 1) := by omega
        rwa [heq]
      · refine hm1.trans (hm2.trans (hm3.trans ?_))
        rw [hAB_eq]
        refine hm4.trans (hm5.trans (hm6.trans ?_))
        have hdyck' : WReachNoZip (U ++ [y, y] ++ (P ++ Q))
            ((g, true) :: (g, true) :: (e, true) :: (e, true) :: (f, true) :: (f, true) :: wInv (P ++ Q)) := by
          simpa [U, pInv, List.append_assoc] using hdyck
        exact hdyck'.trans hreach'
  intro h c H hB
  constructor
  · rintro rfl
    obtain ⟨f, σ, hfinj, _, hmap⟩ := hren_hnd h 0 H hB
    unfold canonicalHandles surfaceWordToPaired
    rw [← hmap]
    exact Relation.ReflTransGen.single (WStepNoZip.rename H f σ hfinj)
  · intro hcpos
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    obtain ⟨H', hB', hreach⟩ := hreduce h c' H hB
    obtain ⟨f, σ, hfinj, _, hmap⟩ := hren_cap (2 * h + (c' + 1)) 0 H' hB'
    refine hreach.trans ?_
    unfold canonicalCrosscaps surfaceWordToPaired
    rw [← hmap]
    exact Relation.ReflTransGen.single (WStepNoZip.rename H' f σ hfinj)

/-- Every nonempty `SurfaceWord` `W` reduces without `zip` (`WReachNoZip`, hence reversibly!) to
`canonicalHandles W.numHandles` if orientable, or `canonicalCrosscaps W.eulerGenus` if
nonorientable. -/
theorem surfaceWord_to_nf_noZip (W : SurfaceWord) :
    (W.isOrientable = true → WReachNoZip (surfaceWordToPaired W) (canonicalHandles W.numHandles)) ∧
    (W.isOrientable = false → WReachNoZip (surfaceWordToPaired W) (canonicalCrosscaps W.eulerGenus)) := by
  have hB := surfaceWordToPaired_blocks W
  have hcanon := surfaceBlocks_to_canonical_noZip W.numHandles W.numCrosscaps (surfaceWordToPaired W) hB
  constructor
  · intro hori
    exact hcanon.1 ((SurfaceWord.isOrientable_iff W).mp hori)
  · intro hno
    have hcpos : 0 < W.numCrosscaps := by
      have hne : W.numCrosscaps ≠ 0 := fun h => by
        have := (SurfaceWord.isOrientable_iff W).mpr h
        rw [hno] at this; cases this
      omega
    exact hcanon.2 hcpos

/-- **Main normalization theorem for paired polygonal words:** every nonempty paired word `U`
reaches via `WReach` one of the three canonical forms:
1. the 2-letter sphere word `[(0, true), (0, false)]`,
2. `canonicalHandles h` for some `h ≥ 1`, or
3. `canonicalCrosscaps g` for some `g ≥ 1`. -/
theorem pairedWord_reaches_canonical {U : List PLetter} (hU : IsPaired U) (hne : U ≠ []) :
    WReach U [(0, true), (0, false)] ∨
    (∃ h : ℕ, 1 ≤ h ∧ WReach U (canonicalHandles h)) ∨
    (∃ g : ℕ, 1 ≤ g ∧ WReach U (canonicalCrosscaps g)) := by
  suffices hmain : ∀ (n : ℕ) (R H : List PLetter) (h c : ℕ),
      R.length ≤ n → IsPaired R → SurfaceBlocks h c H → DisjLab R H → (R ≠ [] ∨ 1 ≤ h + c) →
      WReach (R ++ H) [(0, true), (0, false)] ∨
      (∃ h' : ℕ, 1 ≤ h' ∧ WReach (R ++ H) (canonicalHandles h')) ∨
      (∃ g' : ℕ, 1 ≤ g' ∧ WReach (R ++ H) (canonicalCrosscaps g')) by
    simpa using hmain U.length U [] 0 0 le_rfl hU SurfaceBlocks.nil (fun _ _ => rfl) (Or.inl hne)
  intro n
  induction n with
  | zero =>
    intro R H h c hlen _ hB _ hne'
    have hRnil : R = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hRnil
    have hpos : 1 ≤ h + c := hne'.resolve_left (fun h => h rfl)
    simp only [List.nil_append]
    by_cases hc0 : c = 0
    · right; left
      exact ⟨h, by omega, ((surfaceBlocks_to_canonical_noZip h c H hB).1 hc0).toWReach⟩
    · right; right
      exact ⟨2 * h + c, by omega, ((surfaceBlocks_to_canonical_noZip h c H hB).2 (by omega)).toWReach⟩
  | succ n ih =>
    intro R H h c hlen hR hB hdisj hne'
    rcases eq_or_ne R [] with rfl | hRne
    · have hpos : 1 ≤ h + c := hne'.resolve_left (fun h => h rfl)
      simp only [List.nil_append]
      by_cases hc0 : c = 0
      · right; left
        exact ⟨h, by omega, ((surfaceBlocks_to_canonical_noZip h c H hB).1 hc0).toWReach⟩
      · right; right
        exact ⟨2 * h + c, by omega, ((surfaceBlocks_to_canonical_noZip h c H hB).2 (by omega)).toWReach⟩
    · -- `R` is nonempty and paired!
      by_cases hori : wordIsOrientable R
      · -- Case 2: Every pair in `R` has opposite signs!
        -- Pick a pair `(a, b) ... (a, !b)` in `R` minimizing the length of the gap `Q`.
        have hexPair : ∃ k : ℕ, ∃ (P Q S : List PLetter) (a : ℕ) (b : Bool),
            Q.length = k ∧ R = P ++ (a, b) :: Q ++ (a, !b) :: S ∧ countLab (P ++ Q ++ S) a = 0 := by
          cases hRcons : R with
          | nil => exact absurd hRcons hRne
          | cons x xs =>
            have h2 : countLab R x.1 = 2 := by
              rcases hR x.1 with h0 | h2
              · exfalso; exact countLab_eq_zero_iff.mp h0 x (by rw [hRcons]; exact List.mem_cons_self) rfl
              · exact h2
            obtain ⟨P, Q, S, b₁, b₂, hsplit, hPQS⟩ := split_paired_label h2
            have hbne : b₂ = !b₁ := by
              by_contra hne_b
              have heq_b : b₂ = b₁ := by cases b₁ <;> cases b₂ <;> simp_all
              rw [heq_b] at hsplit
              exact (wordIsOrientable_iff_no_same_sign hR).mp hori ⟨P, Q, S, x.1, b₁, hsplit⟩
            rw [hbne] at hsplit
            exact ⟨Q.length, P, Q, S, x.1, b₁, rfl, by rwa [← hRcons], hPQS⟩
        classical
        let k := Nat.find hexPair
        obtain ⟨P, Q, S, a, b, hQlen, hR_eq, haPQS⟩ := Nat.find_spec hexPair
        have hmin : ∀ (P' Q' S' : List PLetter) (d : ℕ) (sd : Bool),
            R = P' ++ (d, sd) :: Q' ++ (d, !sd) :: S' → countLab (P' ++ Q' ++ S') d = 0 →
            k ≤ Q'.length := fun P' Q' S' d sd hsp hd =>
          Nat.find_min' hexPair ⟨P', Q', S', d, sd, rfl, hsp, hd⟩
        have hHP : DisjLab H P := fun x hx => by
          have := hdisj.symm x hx
          rw [hR_eq] at this
          simp only [countLab_append, countLab_cons] at this ⊢; omega
        have hHrest : DisjLab H ((a, b) :: Q ++ (a, !b) :: S) := fun x hx => by
          have := hdisj.symm x hx
          rw [hR_eq] at this
          simp only [countLab_append, countLab_cons] at this ⊢; omega
        have hslideP : WReachNoZip (R ++ H) (((a, b) :: Q ++ (a, !b) :: S ++ P) ++ H) := by
          rw [hR_eq]
          have h1 := slide_blocks_noZip hB hHP hHrest
          simpa [List.append_assoc] using h1
        cases Q with
        | nil =>
          by_cases hrem : S ++ P ++ H = []
          · left
            have hrem' : ((a, b) :: [] ++ (a, !b) :: S ++ P) ++ H = [(a, b), (a, !b)] := by
              have hl := congrArg List.length hrem
              simp only [List.length_append, List.length_nil] at hl
              have hSP : S ++ P = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_append]; omega)
              have hHnil : H = [] := List.eq_nil_of_length_eq_zero (by omega)
              simp [hSP, hHnil]
            refine hslideP.toWReach.trans ?_
            rw [hrem']
            let f : ℕ → ℕ := fun _ => 0
            let σ : ℕ → Bool := fun _ => !b
            have hmap : ([(a, b), (a, !b)] : List PLetter).map (fun x => (f x.1, xor x.2 (σ x.1))) =
                [(0, true), (0, false)] := by
              cases b <;> simp [f, σ]
            rw [← hmap]
            exact Relation.ReflTransGen.single (WStep.noZip (WStepNoZip.rename _ f σ fun x hx y hy _ => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rfl))
          · -- `S ++ P ++ H ≠ []`: apply `WStep.zip`!
            have ha_rem : countLab (S ++ P ++ H) a = 0 := by
              have haH : countLab H a = 0 := hdisj (a, b) (by rw [hR_eq]; simp)
              simp only [countLab_append] at haPQS ⊢; omega
            have hzip : WStep (((a, b) :: [] ++ (a, !b) :: S ++ P) ++ H) ((S ++ P) ++ H) := by
              have h := WStep.zip (S ++ P ++ H) a b hrem ha_rem
              simpa [List.append_assoc] using h
            have hR'_paired : IsPaired (S ++ P) := by
              intro d
              have hd := hR d
              rw [hR_eq] at hd
              simp only [countLab_append, countLab_cons, countLab_nil] at hd haPQS ⊢
              by_cases hda : d = a
              · subst hda; left; omega
              · have hne : a ≠ d := fun h => hda h.symm
                simp only [hne, ↓reduceIte] at hd; omega
            have hR'_len : (S ++ P).length ≤ n := by
              have hl := congrArg List.length hR_eq; simp at hl ⊢; omega
            have hR'_disj : DisjLab (S ++ P) H := fun x hx =>
              hdisj x (by rw [hR_eq]; simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
            have hR'_ne : S ++ P ≠ [] ∨ 1 ≤ h + c := by
              by_cases hSP : S ++ P = []
              · right
                have hHne : H ≠ [] := fun h0 => hrem (by simp [hSP, h0])
                by_contra h0
                have hh0 : h = 0 := by omega
                have hc0 : c = 0 := by omega
                subst hh0; subst hc0; cases hB; exact hHne rfl
              · exact Or.inl hSP
            have hstep : WReach (R ++ H) ((S ++ P) ++ H) :=
              hslideP.toWReach.trans (Relation.ReflTransGen.single hzip)
            rcases ih (S ++ P) H h c hR'_len hR'_paired hB hR'_disj hR'_ne with h1 | ⟨h', hh', h2⟩ | ⟨g', hg', h3⟩
            · exact Or.inl (hstep.trans h1)
            · exact Or.inr (Or.inl ⟨h', hh', hstep.trans h2⟩)
            · exact Or.inr (Or.inr ⟨g', hg', hstep.trans h3⟩)
        | cons d Q' =>
          -- Subcase 2b: `Q = d :: Q'` is nonempty; `d`'s partner cannot be in `Q'` by minimality of `k`!
          have hda : d.1 ≠ a := fun h => by
            have := countLab_eq_zero_iff.mp haPQS d (by simp)
            exact this h
          have hd_cnt : countLab R d.1 = 2 := by
            rcases hR d.1 with h0 | h2
            · exfalso; exact countLab_eq_zero_iff.mp h0 d (by rw [hR_eq]; simp) rfl
            · exact h2
          -- Count of `d.1` in `Q'` must be `0`, otherwise `d`'s two occurrences are both inside `Q = d :: Q'`,
          -- giving a strictly shorter gap `< k`!
          have hd_Q' : countLab Q' d.1 = 0 := by
            by_contra hpos
            have hge1 : 1 ≤ countLab Q' d.1 := by omega
            have hcnt_dQ' : countLab (d :: Q') d.1 = 2 := by
              have hle : countLab (d :: Q') d.1 ≤ countLab R d.1 := by
                rw [hR_eq]; simp only [countLab_append, countLab_cons]; omega
              rw [countLab_cons] at hle ⊢; simp only [↓reduceIte] at hle ⊢; omega
            obtain ⟨U₁, U₂, U₃, sd₁, sd₂, hsp_d, hdU⟩ := split_paired_label hcnt_dQ'
            have hsd : sd₂ = !sd₁ := by
              by_contra hne_s
              have heq_s : sd₂ = sd₁ := by cases sd₁ <;> cases sd₂ <;> simp_all
              rw [heq_s] at hsp_d
              exact (wordIsOrientable_iff_no_same_sign hR).mp hori
                ⟨P ++ [(a, b)] ++ U₁, U₂, U₃ ++ (a, !b) :: S, d.1, sd₁, by
                  rw [hR_eq, hsp_d]; simp [List.append_assoc]⟩
            rw [hsd] at hsp_d
            have hR_d : R = (P ++ [(a, b)] ++ U₁) ++ (d.1, sd₁) :: U₂ ++ (d.1, !sd₁) :: (U₃ ++ (a, !b) :: S) := by
              rw [hR_eq, hsp_d]; simp [List.append_assoc]
            have hd_rest : countLab ((P ++ [(a, b)] ++ U₁) ++ U₂ ++ (U₃ ++ (a, !b) :: S)) d.1 = 0 := by
              have h1 := hd_cnt
              rw [hR_d] at h1
              simp only [countLab_append, countLab_cons, ↓reduceIte] at h1 ⊢; omega
            have hle_k := hmin _ U₂ _ d.1 sd₁ hR_d hd_rest
            have hl := congrArg List.length hsp_d
            simp only [List.length_cons, List.length_append] at hl hQlen
            omega
          -- Therefore `countLab (S ++ P) d.1 = 1`!
          have hd_SP : countLab (S ++ P) d.1 = 1 := by
            have h1 := hd_cnt
            rw [hR_eq] at h1
            simp only [countLab_append, countLab_cons, hda.symm, ↓reduceIte] at h1
            rw [countLab_append]; omega
          -- Split `S ++ P = D₁ ++ (d.1, sd₂) :: D₂` with `countLab (D₁ ++ D₂) d.1 = 0`.
          have hsplit1 : ∀ L : List PLetter, countLab L d.1 = 1 →
              ∃ (D₁ D₂ : List PLetter) (sd₂ : Bool), L = D₁ ++ (d.1, sd₂) :: D₂ ∧ countLab (D₁ ++ D₂) d.1 = 0 := by
            intro L
            induction L with
            | nil => intro h; simp [countLab] at h
            | cons z zs ihz =>
              intro h; rw [countLab_cons] at h
              by_cases hzd : z.1 = d.1
              · simp only [hzd, ↓reduceIte] at h
                exact ⟨[], zs, z.2, by simp [← hzd], by simpa using (show countLab zs d.1 = 0 by omega)⟩
              · simp only [hzd, ↓reduceIte, Nat.zero_add] at h
                obtain ⟨D₁, D₂, sd₂, rfl, hD⟩ := ihz h
                exact ⟨z :: D₁, D₂, sd₂, rfl, by simp [countLab_cons, hzd, hD]⟩
          obtain ⟨D₁, D₂, sd₂, hSP_eq, hdD⟩ := hsplit1 (S ++ P) hd_SP
          -- Show `sd₂ = !d.2` since `R` is orientable (and `S ++ P` is a rotation of `R`'s pieces).
          have hsd₂ : sd₂ = !d.2 := by
            by_contra hne_s
            have heq_s : sd₂ = d.2 := by cases hd2 : d.2 <;> cases sd₂ <;> simp_all
            rw [heq_s] at hSP_eq
            have hmem : (d.1, d.2) ∈ S ++ P := by rw [hSP_eq]; simp
            rcases List.mem_append.mp hmem with hS | hP
            · obtain ⟨S₁, S₂, rfl⟩ := List.append_of_mem hS
              exact (wordIsOrientable_iff_no_same_sign hR).mp hori
                ⟨P ++ [(a, b)], Q' ++ [(a, !b)] ++ S₁, S₂, d.1, d.2, by
                  rw [hR_eq]; simp [List.append_assoc]⟩
            · obtain ⟨P₁, P₂, rfl⟩ := List.append_of_mem hP
              exact (wordIsOrientable_iff_no_same_sign hR).mp hori
                ⟨P₁, P₂ ++ [(a, b)], Q' ++ (a, !b) :: S, d.1, d.2, by
                  rw [hR_eq]; simp [List.append_assoc]⟩
          rw [hsd₂] at hSP_eq
          have ha_rest : countLab ([] ++ Q' ++ D₁ ++ (D₂ ++ H)) a = 0 := by
            have haH : countLab H a = 0 := hdisj (a, b) (by rw [hR_eq]; simp)
            have haSP : countLab (S ++ P) a = 0 := by
              simp only [countLab_append] at haPQS ⊢; omega
            rw [hSP_eq] at haSP
            simp only [List.nil_append, countLab_append, countLab_cons, hda, ↓reduceIte] at haPQS haSP ⊢
            omega
          have hd_rest : countLab ([] ++ Q' ++ D₁ ++ (D₂ ++ H)) d.1 = 0 := by
            have hdH : countLab H d.1 = 0 := hdisj d (by rw [hR_eq]; simp)
            simp only [List.nil_append, countLab_append] at hdD ⊢; omega
          obtain ⟨e, f, he_out, hf_out, hef, hextract⟩ :=
            extract_handle_noZip [] Q' D₁ (D₂ ++ H) a d.1 b d.2 ha_rest hd_rest hda.symm
          -- `hextract` produces `[e, f, e⁻¹, f⁻¹] ++ D₂ ++ H ++ D₁ ++ Q'`.
          -- Move `[e, f, e⁻¹, f⁻¹]` next to `H`:
          -- 1. rotate `[e, f, e⁻¹, f⁻¹]` to end → `D₂ ++ (H ++ D₁ ++ Q') ++ [e, f, e⁻¹, f⁻¹]`
          -- 2. `slide_hnd_noZip` with `A = D₂`, `B = H ++ D₁ ++ Q'` → `(H ++ D₁ ++ Q') ++ D₂ ++ [e, f, e⁻¹, f⁻¹]`
          -- 3. rotate `H` to end → `(D₁ ++ Q' ++ D₂) ++ ([e, f, e⁻¹, f⁻¹] ++ H)`!
          let U := [(e, true), (f, true), pInv (e, true), pInv (f, true)]
          have hm1 : WReachNoZip (U ++ D₂ ++ H ++ D₁ ++ Q') (D₂ ++ (H ++ D₁ ++ Q') ++ U) := by
            have h := rot_append_noZip U (D₂ ++ H ++ D₁ ++ Q')
            simpa [List.append_assoc] using h
          have he_D2 : countLab D₂ e = 0 := by simp only [countLab_append] at he_out; omega
          have he_HD1Q : countLab (H ++ D₁ ++ Q') e = 0 := by
            simp only [countLab_append] at he_out ⊢; omega
          have hf_D2 : countLab D₂ f = 0 := by simp only [countLab_append] at hf_out; omega
          have hf_HD1Q : countLab (H ++ D₁ ++ Q') f = 0 := by
            simp only [countLab_append] at hf_out ⊢; omega
          have hm2 : WReachNoZip (D₂ ++ (H ++ D₁ ++ Q') ++ U) ((H ++ D₁ ++ Q') ++ D₂ ++ U) :=
            slide_hnd_noZip (e, true) (f, true) hef D₂ (H ++ D₁ ++ Q') he_D2 he_HD1Q hf_D2 hf_HD1Q
          have hm3 : WReachNoZip ((H ++ D₁ ++ Q') ++ D₂ ++ U) ((D₁ ++ Q' ++ D₂) ++ (U ++ H)) := by
            have h := rot_append_noZip H (D₁ ++ Q' ++ D₂ ++ U)
            simpa [List.append_assoc] using h
          have hstep : WReach (R ++ H) ((D₁ ++ Q' ++ D₂) ++ (U ++ H)) := by
            refine (WReachNoZip.toWReach hslideP).trans ?_
            have hrewrite : ((a, b) :: (d :: Q') ++ (a, !b) :: S ++ P) ++ H =
                (a, b) :: [] ++ (d.1, d.2) :: Q' ++ (a, !b) :: D₁ ++ (d.1, !d.2) :: (D₂ ++ H) := by
              have hSP' : S ++ P = D₁ ++ (d.1, !d.2) :: D₂ := hSP_eq
              simp only [List.append_assoc, List.cons_append, List.nil_append]
              rw [show S ++ (P ++ H) = (S ++ P) ++ H by simp [List.append_assoc], hSP']
              simp [List.append_assoc]
            rw [hrewrite]
            have hex' : WReachNoZip ((a, b) :: [] ++ (d.1, d.2) :: Q' ++ (a, !b) :: D₁ ++ (d.1, !d.2) :: (D₂ ++ H))
                (U ++ D₂ ++ H ++ D₁ ++ Q') := by
              simpa [U, pInv, List.append_assoc] using hextract
            exact WReachNoZip.toWReach (hex'.trans (hm1.trans (hm2.trans hm3)))
          have hR'_paired : IsPaired (D₁ ++ Q' ++ D₂) := by
            intro z
            have hz := hR z
            rw [hR_eq] at hz
            have hSPz : countLab S z + countLab P z =
                countLab D₁ z + (if d.1 = z then 1 else 0) + countLab D₂ z := by
              have := congrArg (fun L => countLab L z) hSP_eq
              simp only [countLab_append, countLab_cons] at this; omega
            simp only [countLab_append, countLab_cons] at hz haPQS hdD hd_Q' ⊢
            by_cases hza : z = a
            · subst hza
              have hSPa : countLab S z + countLab P z = 0 := by omega
              rw [hSPa] at hSPz
              left; omega
            · by_cases hzd : z = d.1
              · subst hzd; left; omega
              · have h1 : a ≠ z := fun h => hza h.symm
                have h2 : d.1 ≠ z := fun h => hzd h.symm
                simp only [h1, h2, ↓reduceIte] at hz hSPz
                omega
          have hR'_len : (D₁ ++ Q' ++ D₂).length ≤ n := by
            have hl1 := congrArg List.length hR_eq
            have hl2 := congrArg List.length hSP_eq
            simp at hl1 hl2 ⊢; omega
          have hdisjUH : DisjLab U H := fun x hx => by
            simp only [U, List.mem_cons, List.not_mem_nil, or_false, pInv] at hx
            simp only [countLab_append] at he_out hf_out
            rcases hx with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
          have hB' : SurfaceBlocks (h + 1) c (U ++ H) :=
            SurfaceBlocks.cons_hnd (e, true) (f, true) hef hdisjUH hB
          have hR'_disj : DisjLab (D₁ ++ Q' ++ D₂) (U ++ H) := fun x hx => by
            rw [countLab_append]
            have hxH : countLab H x.1 = 0 := by
              have hxR : x ∈ R := by
                rw [hR_eq]
                rcases List.mem_append.mp hx with h12 | hD2
                · rcases List.mem_append.mp h12 with hD1 | hQ
                  · have hSPx : x ∈ S ++ P := by rw [hSP_eq]; exact List.mem_append_left _ hD1
                    rcases List.mem_append.mp hSPx with hS | hP
                    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hS)
                    · exact List.mem_append_left _ (List.mem_append_left _ hP)
                  · exact List.mem_append_left _ (List.mem_append_right _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hQ)))
                · have hSPx : x ∈ S ++ P := by
                    rw [hSP_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hD2)
                  rcases List.mem_append.mp hSPx with hS | hP
                  · exact List.mem_append_right _ (List.mem_cons_of_mem _ hS)
                  · exact List.mem_append_left _ (List.mem_append_left _ hP)
              exact hdisj x hxR
            have hx_in_out : x ∈ [] ++ (D₂ ++ H) ++ D₁ ++ Q' := by
              rcases List.mem_append.mp hx with h12 | hD2
              · rcases List.mem_append.mp h12 with hD1 | hQ
                · exact List.mem_append_left _ (List.mem_append_right _ hD1)
                · exact List.mem_append_right _ hQ
              · exact List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_right _ (List.mem_append_left _ hD2)))
            have hne_e : x.1 ≠ e := countLab_eq_zero_iff.mp he_out x hx_in_out
            have hne_f : x.1 ≠ f := countLab_eq_zero_iff.mp hf_out x hx_in_out
            have hxU : countLab U x.1 = 0 := by
              simp [U, countLab_cons, countLab_nil, pInv, hne_e.symm, hne_f.symm]
            omega
          rcases ih (D₁ ++ Q' ++ D₂) (U ++ H) (h + 1) c hR'_len hR'_paired hB' hR'_disj (Or.inr (by omega)) with
            h1 | ⟨h', hh', h2⟩ | ⟨g', hg', h3⟩
          · exact Or.inl (hstep.trans h1)
          · exact Or.inr (Or.inl ⟨h', hh', hstep.trans h2⟩)
          · exact Or.inr (Or.inr ⟨g', hg', hstep.trans h3⟩)
      · -- Case 1: `R` has a same-sign pair `(a, b) ... (a, b)`!
        have hexSame : ∃ (P Q S : List PLetter) (a : ℕ) (b : Bool),
            R = P ++ (a, b) :: Q ++ (a, b) :: S := by
          by_contra hno
          exact hori ((wordIsOrientable_iff_no_same_sign hR).mpr hno)
        obtain ⟨P, Q, S, a, b, hR_eq⟩ := hexSame
        have ha_cnt : countLab R a = 2 := by
          rcases hR a with h0 | h2
          · exfalso; exact countLab_eq_zero_iff.mp h0 (a, b) (by rw [hR_eq]; simp) rfl
          · exact h2
        have haPQS : countLab (P ++ Q ++ S) a = 0 := by
          rw [hR_eq] at ha_cnt
          simp only [countLab_append, countLab_cons, ↓reduceIte] at ha_cnt ⊢; omega
        have haH : countLab H a = 0 := hdisj (a, b) (by rw [hR_eq]; simp)
        have hHP : DisjLab H P := fun x hx => by
          have := hdisj.symm x hx; rw [hR_eq] at this
          simp only [countLab_append, countLab_cons] at this ⊢; omega
        have hHrest : DisjLab H ((a, b) :: Q ++ (a, b) :: S) := fun x hx => by
          have := hdisj.symm x hx; rw [hR_eq] at this
          simp only [countLab_append, countLab_cons] at this ⊢; omega
        have s1 : WReachNoZip (R ++ H) (((a, b) :: Q) ++ ((a, b) :: S ++ P ++ H)) := by
          rw [hR_eq]
          simpa [List.append_assoc] using slide_blocks_noZip hB hHP hHrest
        -- Rotate `(a, b) :: Q` to back: `(a, b) :: (S ++ P ++ H) ++ (a, b) :: Q`.
        have s2 : WReachNoZip (((a, b) :: Q) ++ ((a, b) :: S ++ P ++ H))
            ([] ++ (a, b) :: (S ++ P ++ H) ++ [] ++ (a, b) :: Q) := by
          simpa [List.append_assoc] using rot_append_noZip ((a, b) :: Q) ((a, b) :: S ++ P ++ H)
        -- Apply `ruleB_noZip`: `⇝ (S ++ P ++ H) ++ (a, b) :: (a, b) :: wInv Q`.
        have haSPH : countLab (S ++ P ++ H) a = 0 := by
          simp only [countLab_append] at haPQS ⊢; omega
        have haQ : countLab Q a = 0 := by
          simp only [countLab_append] at haPQS; omega
        have s3 : WReachNoZip ([] ++ (a, b) :: (S ++ P ++ H) ++ [] ++ (a, b) :: Q)
            ((S ++ P ++ H) ++ [(a, b), (a, b)] ++ wInv Q) := by
          have h := ruleB_noZip a b [] (S ++ P ++ H) [] Q rfl haSPH rfl haQ
          simpa [wInv_nil, List.append_assoc] using h
        -- Rotate `wInv Q` to front: `(wInv Q ++ S ++ P) ++ (H ++ [(a, b), (a, b)])`!
        have s4 : WReachNoZip ((S ++ P ++ H) ++ [(a, b), (a, b)] ++ wInv Q)
            ((wInv Q ++ S ++ P) ++ (H ++ [(a, b), (a, b)])) := by
          have h := rot_append_noZip (S ++ P ++ H ++ [(a, b), (a, b)]) (wInv Q)
          simpa [List.append_assoc] using h
        have hstep : WReach (R ++ H) ((wInv Q ++ S ++ P) ++ (H ++ [(a, b), (a, b)])) :=
          WReachNoZip.toWReach (s1.trans (s2.trans (s3.trans s4)))
        have hR'_paired : IsPaired (wInv Q ++ S ++ P) := by
          intro d
          have hd := hR d
          rw [hR_eq] at hd
          simp only [countLab_append, countLab_cons, countLab_wInv] at hd haPQS ⊢
          by_cases hda : d = a
          · subst hda; left; omega
          · have hne : a ≠ d := fun h => hda h.symm
            simp only [hne, ↓reduceIte] at hd; omega
        have hR'_len : (wInv Q ++ S ++ P).length ≤ n := by
          have hl := congrArg List.length hR_eq; simp [wInv_length] at hl ⊢; omega
        have hcap : SurfaceBlocks 0 1 [(a, b), (a, b)] := by
          simpa using SurfaceBlocks.cons_cap (a, b) (fun _ _ => rfl) SurfaceBlocks.nil
        have hdisjHa : DisjLab H [(a, b), (a, b)] := fun x hx => by
          have hne : x.1 ≠ a := countLab_eq_zero_iff.mp haH x hx
          simp [countLab_cons, countLab_nil, hne.symm]
        have hB' : SurfaceBlocks h (c + 1) (H ++ [(a, b), (a, b)]) := by
          simpa [Nat.add_zero] using hB.append hcap hdisjHa
        have hR'_disj : DisjLab (wInv Q ++ S ++ P) (H ++ [(a, b), (a, b)]) := fun x hx => by
          rw [countLab_append]
          have hxa : x.1 ≠ a := by
            have h1 : countLab (wInv Q ++ S ++ P) a = 0 := by
              simp only [countLab_append, countLab_wInv] at haPQS ⊢; omega
            exact countLab_eq_zero_iff.mp h1 x hx
          have hxH : countLab H x.1 = 0 := by
            have h1 : countLab (wInv Q ++ S ++ P) x.1 > 0 := countLab_pos_of_mem hx
            have h2 : countLab R x.1 > 0 := by
              rw [hR_eq]; simp only [countLab_append, countLab_cons, countLab_wInv] at h1 ⊢; omega
            have hex : ∃ y ∈ R, y.1 = x.1 := by
              by_contra hno; push Not at hno
              have := countLab_eq_zero_iff.mpr hno; omega
            obtain ⟨y, hy, hyx⟩ := hex
            rw [← hyx]; exact hdisj y hy
          simp [countLab_cons, countLab_nil, hxa.symm, hxH]
        rcases ih (wInv Q ++ S ++ P) (H ++ [(a, b), (a, b)]) h (c + 1) hR'_len hR'_paired hB' hR'_disj
            (Or.inr (by omega)) with h1 | ⟨h', hh', h2⟩ | ⟨g', hg', h3⟩
        · exact Or.inl (hstep.trans h1)
        · exact Or.inr (Or.inl ⟨h', hh', hstep.trans h2⟩)
        · exact Or.inr (Or.inr ⟨g', hg', hstep.trans h3⟩)

end

end MinorDecomp
