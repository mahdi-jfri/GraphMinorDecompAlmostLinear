module

public import MinorDecomp.Nest.Lemma108Draw
public import MinorDecomp.Nest.Lemma108Contract
public import MinorDecomp.Nest.Lemma108ChoiceMath
import MinorDecomp.Wram.FastArithHook

/-!
# The input of Lemma 10.7 in the split (a step of `splitEntry`, the mathematics)

`exists_drawn` (`Lemma108Draw.lean`) hands Lemma 10.7 an input built from a planar choice `pc`: the
cylinder with its radial paths read from radial path `shift` on, the restriction cycle `cropC`, the
block radial paths `blk`, the paths of the group and the guards, the radial path pairs of the
guards, and the chosen gap radial paths of each opening. This file names that input
(`SplitInput.in107`), proves that it meets the hypotheses of Lemma 10.7 (`in107_pre`), and writes
each part of its words as a function of plain words: the words `πw` of the matching, the words `sw`
of the group and the words `gw` of the guards. The program of this step computes these functions.
-/

namespace MinorDecomp

@[expose] public section

/-! ## The parts as functions of words -/

/-- The block radial paths: the red ends of the group in order, then its blue ends in reverse order,
as rotated radial path indices. Here `sw` are the words of the group. -/
def l108BlkW (πw sw : List ℕ) (t r : ℕ) : List ℕ :=
  List.ofFn fun i : Fin (2 * r) =>
    if i.1 < r then sw.getD i.1 0 - sw.getD 0 0
    else t / 2 + πw.getD (sw.getD (2 * r - 1 - i.1) 0) 0 - sw.getD 0 0

/-- The radial path pairs of the guards `gw`, flattened: the rotated red end and blue end of each
guard. Here `s0` is the first word of the group. -/
def l108GPairW (πw gw : List ℕ) (t s0 : ℕ) : List ℕ :=
  gw.flatMap fun g => [(g + t - s0) % t, t / 2 + πw.getD g 0 - s0]

/-- The rotated red legs of gap `o`. -/
def l108RedLegW (t x s0 o : ℕ) : List ℕ :=
  (List.range x).map fun i => if o = 0 then t / 2 - x + i - (x + s0) else i + t - (x + s0)

/-- The rotated blue legs of gap `o`. -/
def l108BlueLegW (t x s0 o : ℕ) : List ℕ :=
  (List.range x).map fun j =>
    if o = 0 then t / 2 + j - (x + s0) else t / 2 + (t / 2 - x + j) - (x + s0)

/-- The lower end of gap `o`: the last red end of the group for gap `0`, its first blue end for
gap `1`. -/
def l108GapLo (πw sw : List ℕ) (t r o : ℕ) : ℕ :=
  if o = 0 then sw.getD (r - 1) 0 - sw.getD 0 0
  else t / 2 + πw.getD (sw.getD 0 0) 0 - sw.getD 0 0

/-- The upper end of gap `o`: the last blue end of the group for gap `0`, and `t` for gap `1`. -/
def l108GapHi (πw sw : List ℕ) (t r o : ℕ) : ℕ :=
  if o = 0 then t / 2 + πw.getD (sw.getD (r - 1) 0) 0 - sw.getD 0 0 else t

/-- A candidate of gap `o`: a red leg, a blue leg or an end of a guard. -/
abbrev L108GapCand (πw sw gw : List ℕ) (t x o k : ℕ) : Prop :=
  k ∈ l108RedLegW t x (sw.getD 0 0) o ∨ k ∈ l108BlueLegW t x (sw.getD 0 0) o ∨
    k ∈ l108GPairW πw gw t (sw.getD 0 0)

/-- The chosen gap radial paths of gap `o` in order: the candidates strictly between the two ends.
-/
def l108GapW (πw sw gw : List ℕ) (t x r o : ℕ) : List ℕ :=
  (List.range t).filter fun k => decide (L108GapCand πw sw gw t x o k ∧
    l108GapLo πw sw t r o < k ∧ k < l108GapHi πw sw t r o)

namespace SplitInput

variable {p B x M : ℕ} {I : SplitInput p B x M} {r : ℕ} (pc : I.PlanarChoice r)

namespace PlanarChoice

/-- The words of the group. -/
abbrev sw : List ℕ := List.ofFn fun j : Fin r => (pc.sel j).1

/-- The words of the guards. -/
abbrev gw : List ℕ := pc.guards.map Fin.val

theorem sw_getD (j : ℕ) (hj : j < r) : pc.sw.getD j 0 = (pc.sel ⟨j, hj⟩).1 := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

theorem sw_getD0 : pc.sw.getD 0 0 = pc.sel0 := pc.sw_getD 0 pc.hr

theorem piw_getD (g : Fin I.u) : (l108PiWords I.π).getD g.1 0 = (I.π g).1 :=
  l108PiWords_getD I.π g.1 g.2

/-- The block radial paths as words. -/
theorem blk_words :
    List.ofFn (fun i => (pc.blk i).1) = l108BlkW (l108PiWords I.π) pc.sw I.t r := by
  apply List.ext_getElem
  · simp [l108BlkW, BandKind.blocks]
  · intro i h1 h2
    have hi : i < 2 * r := by simpa [l108BlkW] using h2
    simp only [List.getElem_ofFn, l108BlkW]
    rw [pc.sw_getD0]
    by_cases h : i < r
    · simp only [h, ↓reduceIte]
      rw [pc.blk_val_of_lt ⟨i, by simpa [BandKind.blocks] using hi⟩ h, pc.sw_getD i h]
    · simp only [h, ↓reduceIte]
      rw [pc.blk_val_of_ge ⟨i, by simpa [BandKind.blocks] using hi⟩ (show r ≤ i by wr_omega),
        pc.sw_getD (2 * r - 1 - i) (by wr_omega), piw_getD]

/-- The radial path pairs of the guards: the rotated red and blue ends of each guard. -/
theorem guardPairs_eq : pc.guardPairs = pc.guards.map fun g =>
    ((I.qRot pc.shift (Fin.castAdd I.u g)).1, (I.qRot pc.shift (Fin.natAdd I.u (I.π g))).1) := by
  unfold guardPairs
  simp only [List.map_map]
  apply List.map_congr_left
  intro g _
  have hu : I.u = M * x / 32 := rfl
  have := (I.π g).2
  simp only [Function.comp_apply]
  rw [List.getD_eq_getElem _ _ (by rw [I.qPairs_length]; exact g.2), I.qPairs_getElem,
    gapIndex_of_lt _ (by wr_omega), gapIndex_of_lt _ (by wr_omega)]
  rfl

/-- The radial path pairs of the guards as words. -/
theorem guardPairs_words :
    pc.guardPairs.flatMap (fun q => [q.1, q.2]) =
      l108GPairW (l108PiWords I.π) pc.gw I.t pc.sel0 := by
  rw [pc.guardPairs_eq, l108GPairW, gw, List.flatMap_map, List.flatMap_map]
  congr 1
  funext g
  dsimp only
  have ht := I.t_eq; have := pc.sel0_lt; have := g.2
  rw [pc.blue_val g, piw_getD g]
  congr 1
  rcases pc.guard_red_val g with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
  · rw [Nat.mod_eq_of_lt (by wr_omega)]
  · rw [show g.1 + I.t - pc.sel0 = g.1 - pc.sel0 + I.t by wr_omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by wr_omega)]

/-- A radial path index lies in gap `o` exactly when it lies strictly between the two ends of the
gap. -/
theorem inGap_iff (o : Fin BandKind.planar.openings) {n : ℕ} (hn : n < I.t) :
    BandKind.planar.InGap r pc.blk o.1 n ↔
      l108GapLo (l108PiWords I.π) pc.sw I.t r o.1 < n ∧
        n < l108GapHi (l108PiWords I.π) pc.sw I.t r o.1 := by
  have hr := pc.hr
  have hl0 := pc.sw_getD0
  have hl1 := pc.sw_getD (r - 1) (by wr_omega)
  match o with
  | ⟨0, _⟩ =>
    simp only [l108GapLo, l108GapHi, ↓reduceIte]
    rw [hl0, hl1, piw_getD (pc.sel _)]
    constructor
    · intro h
      simp only [BandKind.InGap, ↓reduceIte] at h
      have h1 := h.1 ⟨r - 1, by simp [BandKind.blocks]; wr_omega⟩ (by simp; wr_omega)
      have h2 := h.2 ⟨r, by simp [BandKind.blocks]; wr_omega⟩ (le_refl _)
      rw [pc.blk_val_of_lt _ (by simp; wr_omega)] at h1
      rw [pc.blk_val_of_ge _ (le_refl _)] at h2
      refine ⟨h1, ?_⟩
      have e : (⟨2 * r - 1 - r, by wr_omega⟩ : Fin r) = ⟨r - 1, by wr_omega⟩ := Fin.ext (by simp; wr_omega)
      simp only [e] at h2
      exact h2
    · rintro ⟨h1, h2⟩
      exact pc.inGap0_of h1 h2
  | ⟨1, _⟩ =>
    simp only [l108GapLo, l108GapHi, one_ne_zero, ↓reduceIte]
    rw [hl0, sel0, piw_getD (pc.sel _)]
    constructor
    · intro h
      simp only [BandKind.InGap, one_ne_zero, ↓reduceIte] at h
      have h1 := h ⟨2 * r - 1, by simp [BandKind.blocks]; wr_omega⟩
      rw [pc.blk_val_of_ge _ (by simp; wr_omega)] at h1
      have e : (⟨2 * r - 1 - (2 * r - 1), by wr_omega⟩ : Fin r) = ⟨0, hr⟩ := Fin.ext (by simp)
      simp only [e] at h1
      exact ⟨h1, hn⟩
    · rintro ⟨h1, _⟩
      exact pc.inGap1_of h1

/-- The chosen gap radial paths of gap `o` are its candidates strictly between the two ends. -/
theorem mem_gapSet_iff (o : Fin BandKind.planar.openings) (k : Fin I.t) :
    k ∈ pc.gapSet o ↔ L108GapCand (l108PiWords I.π) pc.sw pc.gw I.t x o.1 k.1 ∧
      l108GapLo (l108PiWords I.π) pc.sw I.t r o.1 < k.1 ∧
        k.1 < l108GapHi (l108PiWords I.π) pc.sw I.t r o.1 := by
  rw [pc.mem_gapSet, ← pc.inGap_iff o k.2]
  refine and_congr_left' (or_congr ?_ (or_congr ?_ ?_))
  · rw [pc.sw_getD0]
    match o with
    | ⟨0, _⟩ =>
      simp only [l108RedLegW, List.mem_map, List.mem_range, ↓reduceIte]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.1, i.2, (pc.redLeg_rot_val0 i).symm⟩
      · rintro ⟨a, ha, e⟩
        exact ⟨⟨a, ha⟩, Fin.ext (by rw [pc.redLeg_rot_val0]; exact e.symm)⟩
    | ⟨1, _⟩ =>
      simp only [l108RedLegW, List.mem_map, List.mem_range, one_ne_zero, ↓reduceIte]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.1, i.2, (pc.redLeg_rot_val1 i).symm⟩
      · rintro ⟨a, ha, e⟩
        exact ⟨⟨a, ha⟩, Fin.ext (by rw [pc.redLeg_rot_val1]; exact e.symm)⟩
  · rw [pc.sw_getD0]
    match o with
    | ⟨0, _⟩ =>
      simp only [l108BlueLegW, List.mem_map, List.mem_range, ↓reduceIte]
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨j.1, j.2, (pc.blueLeg_rot_val0 j).symm⟩
      · rintro ⟨a, ha, e⟩
        exact ⟨⟨a, ha⟩, Fin.ext (by rw [pc.blueLeg_rot_val0]; exact e.symm)⟩
    | ⟨1, _⟩ =>
      simp only [l108BlueLegW, List.mem_map, List.mem_range, one_ne_zero, ↓reduceIte]
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨j.1, j.2, (pc.blueLeg_rot_val1 j).symm⟩
      · rintro ⟨a, ha, e⟩
        exact ⟨⟨a, ha⟩, Fin.ext (by rw [pc.blueLeg_rot_val1]; exact e.symm)⟩
  · rw [pc.sw_getD0, ← pc.guardPairs_words, pc.guardPairs_eq]
    simp only [List.flatMap_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
      Fin.ext_iff]

/-- The chosen gap radial paths of gap `o` as words. -/
theorem gap_words (o : Fin BandKind.planar.openings) :
    List.ofFn (fun k => (pc.gap o k).1) = l108GapW (l108PiWords I.π) pc.sw pc.gw I.t x r o.1 := by
  have hs1 : (List.ofFn fun k => (pc.gap o k).1).Pairwise (· < ·) :=
    List.pairwise_ofFn.mpr fun _ _ hij => pc.gap_strictMono o hij
  have hs2 : (l108GapW (l108PiWords I.π) pc.sw pc.gw I.t x r o.1).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  have hmem : ∀ n, n ∈ List.ofFn (fun k => (pc.gap o k).1) ↔
      n ∈ l108GapW (l108PiWords I.π) pc.sw pc.gw I.t x r o.1 := by
    intro n
    simp only [List.mem_ofFn, l108GapW, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨(pc.gap o k).2, (pc.mem_gapSet_iff o _).mp (pc.gap_mem o k)⟩
    · rintro ⟨hn, h⟩
      obtain ⟨k, hk⟩ := pc.exists_gap_of_mem ((pc.mem_gapSet_iff o ⟨n, hn⟩).mpr h)
      exact ⟨k, by rw [hk]⟩
  exact List.Perm.eq_of_pairwise' (hs1.imp le_of_lt) (hs2.imp le_of_lt)
    ((List.perm_ext_iff_of_nodup (hs1.imp ne_of_lt) (hs2.imp ne_of_lt)).mpr hmem)

/-- **The input of Lemma 10.7 in the split**: the cylinder with the radial paths read
from radial path `shift` on, the restriction cycle `cropC`, the band of the group with its block
radial paths, the guards with their radial path pairs, and the chosen gap radial paths of each
opening. -/
noncomputable def in107 : Lemma107PlanarInput where
  p := p
  n := x
  S := I.S
  R := I.cyl.R
  T := I.cyl.T
  hR := I.cyl.hR
  arcChoice := I.cyl.arcChoice
  s := I.t
  C := I.cyl.C
  hN := I.cyl.hN
  K := I.t
  P := I.rotRay pc.shift
  c := I.cropC.1
  r := r
  blk := pc.blk
  L := pc.bandL
  Gd := pc.guardPaths
  gpairs := pc.guardPairs
  nG := pc.nG
  gap := pc.gap

/-- The words of the input of Lemma 10.7: each part as a function of the words of the matching,
the group and the guards, besides the rotated cylinder and the paths of `Q`. -/
theorem in107_enc : pc.in107.enc = encParts
    [encodeCylinder I.cyl.T I.cyl.hR I.cyl.arcChoice I.cyl.hN (I.rotRay pc.shift),
      (Transaction.mk (pc.sw.map fun a => I.Q.paths.getD a ⟨[], []⟩)).encode,
      (Transaction.mk (pc.gw.map fun a => I.Q.paths.getD a ⟨[], []⟩)).encode,
      l108GPairW (l108PiWords I.π) pc.gw I.t pc.sel0,
      l108BlkW (l108PiWords I.π) pc.sw I.t r,
      l108GapW (l108PiWords I.π) pc.sw pc.gw I.t x r 0,
      l108GapW (l108PiWords I.π) pc.sw pc.gw I.t x r 1] := by
  have h0 := pc.gap_words ⟨0, by decide⟩
  have h1 := pc.gap_words ⟨1, by decide⟩
  simp only at h0 h1
  rw [← pc.guardPairs_words, ← pc.blk_words, ← h0, ← h1]
  rfl

/-- **The input meets the hypotheses of Lemma 10.7** for `M = m(p, B)` and the width
`r = max (D p, p) x` (the hypotheses that `exists_drawn` checks). -/
theorem in107_pre {D : ℕ → ℕ} (hM : M = lemma108M D p B) (hr : r = max (D p) p * x) :
    pc.in107.Pre D := by
  subst hr
  have hu := I.u_ge_band hM
  have hx := I.x_ge
  have hDx : D p * x ≤ max (D p) p * x := Nat.mul_le_mul_right x (le_max_left _ _)
  have hc : I.cropC.1 + D p * x < I.t := by
    have := I.t_eq; have := I.u_ge
    show 6 * I.u + 13 + D p * x < I.t
    wr_omega
  exact ⟨I.hp, by show 10 ≤ x; wr_omega, I.hS, I.hKp, I.cyl.hCyl, I.cyl.ht_pos, I.cropC.2,
    I.rotRay_isRays pc.shift, hc, hDx, pc.blk_strictMono, pc.bandL_length,
    pc.linkage107 I.cropC I.crop0_lt_cropC, pc.guardPairs_outside, pc.gap_strictMono,
    pc.gap_inGap⟩

end PlanarChoice

end SplitInput

end

end MinorDecomp
