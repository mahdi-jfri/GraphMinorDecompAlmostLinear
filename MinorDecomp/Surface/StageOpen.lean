module

public import MinorDecomp.Surface.StageHit
public import MinorDecomp.Surface.LetterAlgo
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage `0` of Lemma 10.1 as a program

Step 1 of the program of Lemma 10.1 (`lem:r5g-local`, Section 10) of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026) opens the wall disk that Lemma 13.1 returns. The words of Lemma 13.1
(`lemma131Words`) hold the apices, the cell `i₀` of the sphere rendition, the working society, its
cylinder and the sphere rendition. The program `surfOpen` cuts the cylinder to its first `s₀` cycles
and radial paths and writes the words of stage `0` (`stageWords`) with their header. Its spec is
`openSpec`, and the facts it returns are those of `Lemma131Out.stage` (`Surface/Open.lean`).

* `Lemma131Out.open_rows`: the rows of the wall meet the kept cells.
* `openWords`, `openWriteSpec`, `openWrite`, `openWrite_meets`: the copy of the parts of the words
  of Lemma 13.1 into the words of stage `0`, and the header.
* `openBud`, `openSpec`, `surfOpen`, `surfOpen_meets`: the program and its time.
-/

@[expose] public section

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Stage `0` from the words of Lemma 13.1 -/

namespace Lemma131Out

variable {p : ℕ} {G : Graph} {σ hW : ℕ} {hσ : 0 < σ} {W : Wall G hW hW} {Z : Finset ℕ}
  {R_sph : SurfaceRendition} {Γ : List (Fin R_sph.map.F)} {f_e f_ext : Fin R_sph.map.F}
  {S_w : Society} {R_w : Rendition} {hR_w : R_w.IsRendition S_w} {hCyl_w : R_w.IsCylindrical}
  {T_w : TracedMap S_w R_w} {vs : List ℕ} {es : List (Fin G.m)} {C_w : Fin σ → Cycle}
  {hN_w : T_w.IsNest hR_w C_w} {P_w : Fin σ → Path} {rows : Fin (3 * σ + 4) → Fin hW}
  {i₀ : Fin R_sph.cells.length}

/-- The facts of the first stage on the outputs of Lemma 13.1 (Lemma 10.1, step 1): every
minor of the graph of the working disk is a minor of `G`, and more than `3σ + 3` distinct rows of
the wall each meet a terminal of an non-vortex cell of the sphere rendition other than `i₀`. -/
theorem open_rows (h : Lemma131Out p hσ W Z R_sph Γ f_e f_ext S_w R_w hR_w hCyl_w T_w vs es C_w
    hN_w P_w rows i₀) (h4 : 4 ≤ σ) :
    (∀ K : Graph, K.HasMinor h.disk.S.graph → K.HasMinor G) ∧ Function.Injective rows ∧
      ∀ m, ∃ d ∈ (R_sph.cells.eraseIdx i₀).map Cell.data, d.1.length ≤ 3 ∧
        ∃ v ∈ d.1, v ∈ W.rowVerts (rows m).1 := by
  refine ⟨fun K ⟨Mm, hMm⟩ => h.emb.minor_of_child K hMm,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun m => ?_⟩
  have h4' := h.four_le h4
  have hrows := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨v, -, hvrow, c, hc, -, -, hcord, hvc⟩ := hrows m
  refine ⟨c.data, List.mem_map.mpr ⟨c, ?_, rfl⟩, hcord, v, hvc, hvrow⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
  refine List.mem_eraseIdx_iff_getElem.mpr ⟨k, hk, fun hki => ?_, rfl⟩
  have : R_sph.cells[k].ports.length ≤ 3 := hcord
  obtain rfl : (⟨k, hk⟩ : Fin R_sph.cells.length) = i₀ := Fin.ext hki
  have h4'' : 4 ≤ R_sph.cells[k].ports.length := h4'
  wr_omega

end Lemma131Out

/-- The parts of the words of Lemma 13.1. -/
def lemma131Parts (Zl : List ℕ) (i₀ : ℕ) (vs es cyl : List ℕ) (R_sph : SurfaceRendition) :
    List (List ℕ) :=
  [Zl, [i₀], vs, es, cyl, R_sph.map.encode] ++ R_sph.cells.map Cell.encode

/-- There are six parts before the cells. -/
theorem lemma131Parts_length (Zl : List ℕ) (i₀ : ℕ) (vs es cyl : List ℕ)
    (R_sph : SurfaceRendition) :
    (lemma131Parts Zl i₀ vs es cyl R_sph).length = R_sph.cells.length + 6 := by
  simp [lemma131Parts]

/-- Part `i` of a list of parts, read from its slice in `encParts`. -/
theorem encParts_part' (ls : List (List ℕ)) {i j : ℕ} (hi : i < ls.length) (hj : j = i + 1) :
    ((encParts ls).drop (partStart ls i)).take (partStart ls j - partStart ls i) =
      ls.getD i [] := by
  subst hj; exact encParts_part ls hi

/-- A slice copied into fresh memory. -/
theorem slice_fresh (A : List ℕ) (i m : ℕ) :
    (List.replicate m 0).take 0 ++ ((A.drop i).take m ++ (List.replicate m 0).drop (0 + m)) =
      (A.drop i).take m := by
  simp

/-- The time and memory of `surfOpen` for words of Lemma 13.1 of length `L`. -/
def openBud (L : ℕ) : ℕ := 400 * L + 1000

/-- Logical index of `openSpec`: the graph `G`, `p`, `σ`, the wall `W` of height `hW`, the mesh
order `M`, the size `s₀` of stage `0`, the words `out` of Lemma 13.1, and the free memory `rem`. -/
structure OpenIdx where
  G : Graph
  p : ℕ
  σ : ℕ
  hW : ℕ
  W : Wall G hW hW
  M : ℕ
  s₀ : ℕ
  out : List ℕ
  rem : ℕ

/-- Spec of the opening of the wall disk (Lemma 10.1, step 1): from the words of
Lemma 13.1, write the words of stage `0` with `s₀` cycles and radial paths, and the header of the
stage. -/
noncomputable def openSpec (w : ℕ) : Spec OpenIdx where
  pre := fun x args => ⨆ (oP : ℕ) (hp : ℕ),
    ⌜args = [x.s₀, oP, hp] ∧ IsLemma131Answer x.G x.p x.σ x.W x.out ∧ 10 ≤ x.σ ∧ x.s₀ < x.σ ∧
      0 < x.s₀ ∧ oP + x.out.length < 2 ^ w ∧ hp + openBud x.out.length + x.rem < 2 ^ w⌝ *
    Assn.list oP x.out * Assn.free hp (openBud x.out.length + x.rem) *
    $ (openBud x.out.length : ℤ)
  post := fun x args v => ⨆ (oP : ℕ) (hp : ℕ) (y : ℕ) (WD : WorkDisk x.σ) (t0 : Fin x.σ)
      (keep : List (List ℕ × List ℕ × List ℕ))
      (St : Stage x.G WD t0 x.M keep 0 x.s₀ (x.p.choose 2)) (Al : List ℕ),
    ⌜args = [x.s₀, oP, hp] ∧ St.IsListed ∧ Al.Nodup ∧ Al.toFinset = St.A ∧ t0.1 = x.s₀ ∧
      (∀ K : Graph, K.HasMinor WD.S.graph → K.HasMinor x.G) ∧
      (∃ rows : Fin (3 * x.σ + 4) → Fin x.hW, Function.Injective rows ∧
        ∀ m, ∃ d ∈ keep, d.1.length ≤ 3 ∧ ∃ v ∈ d.1, v ∈ x.W.rowVerts (rows m).1) ∧
      hp + 7 ≤ y ∧
      v = y + (stageWords Al St.R.words St.emb.vList St.emb.eList St.cylWords).length ∧
      v ≤ hp + openBud x.out.length⌝ *
    Assn.list oP x.out *
    (hp ↦ y) * (hp + 1 ↦ Al.length) * (hp + 2 ↦ St.R.words.length) * (hp + 3 ↦ St.i₀.1) *
    (hp + 4 ↦ St.emb.vList.length) * (hp + 5 ↦ St.emb.eList.length) *
    (hp + 6 ↦ St.cylWords.length) *
    Assn.list y (stageWords Al St.R.words St.emb.vList St.emb.eList St.cylWords) *
    Assn.free v x.rem

/-- The words of stage `0` from the parts `ls` of the words of Lemma 13.1 and the words `rw` of the
cut cylinder: part `0` (the apices), then part `5`, the number of the parts after it and those
parts (the sphere rendition), then parts `2` and `3` (the embedding), then `rw`. -/
def openWords (ls : List (List ℕ)) (rw : List ℕ) : List ℕ :=
  stageWords (ls.getD 0 [])
    (ls.getD 5 [] ++ (ls.length - 6) :: ((ls.drop 6).take (ls.length - 6)).flatten)
    (ls.getD 2 []) (ls.getD 3 []) rw

/-- The time of `openWrite`. -/
def openWriteCost (ls : List (List ℕ)) (rw : List ℕ) : ℕ :=
  22 * (encParts ls).length + 17 * rw.length + 500

/-- Spec of `openWrite`, with index `(ls, rw, i, rem)`: from the words `encParts ls` and `rw`,
write `openWords ls rw` at `y` and the header of stage `0` at `hp, …, hp + 6`. The free memory
`rem` after the words is left to the caller. -/
noncomputable def openWriteSpec (w : ℕ) : Spec (List (List ℕ) × List ℕ × ℕ × ℕ) where
  pre := fun (ls, rw, i, rem) args => ⨆ (o : ℕ) (vr : ℕ) (y : ℕ) (hp : ℕ),
    ⌜args = [o, ls.length, partStart ls 0, partStart ls 1, partStart ls 2, partStart ls 3,
        partStart ls 4, partStart ls 5, partStart ls 6, partStart ls ls.length, i, vr,
        rw.length, y, hp] ∧ 6 ≤ ls.length ∧ 1 < 2 ^ w ∧ o + (encParts ls).length < 2 ^ w ∧
      vr + rw.length < 2 ^ w ∧ i < 2 ^ w ∧ hp + 7 < 2 ^ w ∧
      y + (openWords ls rw).length + rem < 2 ^ w⌝ *
    Assn.list o (encParts ls) * Assn.list vr rw * (hp ↦ 0) * (hp + 1 ↦ 0) * (hp + 2 ↦ 0) *
    (hp + 3 ↦ 0) * (hp + 4 ↦ 0) * (hp + 5 ↦ 0) * (hp + 6 ↦ 0) *
    Assn.free y ((openWords ls rw).length + rem) * $ (openWriteCost ls rw : ℤ)
  post := fun (ls, rw, i, rem) args v => ⨆ (o : ℕ) (vr : ℕ) (y : ℕ) (hp : ℕ),
    ⌜args = [o, ls.length, partStart ls 0, partStart ls 1, partStart ls 2, partStart ls 3,
        partStart ls 4, partStart ls 5, partStart ls 6, partStart ls ls.length, i, vr,
        rw.length, y, hp] ∧ v = y + (openWords ls rw).length⌝ *
    Assn.list o (encParts ls) * Assn.list vr rw * (hp ↦ y) *
    (hp + 1 ↦ partStart ls 1 - partStart ls 0) *
    (hp + 2 ↦ partStart ls 6 - partStart ls 5 + 1 + (partStart ls ls.length - partStart ls 6)) *
    (hp + 3 ↦ i) * (hp + 4 ↦ partStart ls 3 - partStart ls 2) *
    (hp + 5 ↦ partStart ls 4 - partStart ls 3) * (hp + 6 ↦ rw.length) *
    Assn.list y (openWords ls rw) * Assn.free v rem

/-- Write the words of stage `0` at `y` (Lemma 10.1, step 1): the apices, the sphere
rendition, the embedding and the cut cylinder `vr`, copied out of the words of Lemma 13.1 at `o`,
whose parts start at `s0, …, s6` and end at `en`. Then write the header of stage `0` at `hp`. -/
wram_def openWrite (sliceP copyP : ℕ)
    (o, np, s0, s1, s2, s3, s4, s5, s6, en, i0, vr, cl, y, hp) {
  t := sliceP(o, s0, y, 0, s1 - s0)
  t := sliceP(o, s5, y + (s1 - s0), 0, s6 - s5)
  mem[y + (s1 - s0) + (s6 - s5)] := np - 6
  t := sliceP(o, s6, y + (s1 - s0) + (s6 - s5) + 1, 0, en - s6)
  t := sliceP(o, s2, y + (s1 - s0) + (s6 - s5) + 1 + (en - s6), 0, s3 - s2)
  t := sliceP(o, s3, y + (s1 - s0) + (s6 - s5) + 1 + (en - s6) + (s3 - s2), 0, s4 - s3)
  t := copyP(vr, y + (s1 - s0) + (s6 - s5) + 1 + (en - s6) + (s3 - s2) + (s4 - s3), cl)
  mem[hp] := y
  mem[hp + 1] := s1 - s0
  mem[hp + 2] := (s6 - s5) + 1 + (en - s6)
  mem[hp + 3] := i0
  mem[hp + 4] := s3 - s2
  mem[hp + 5] := s4 - s3
  mem[hp + 6] := cl
  v := y + (s1 - s0) + ((s6 - s5) + 1 + (en - s6)) + (s3 - s2) + (s4 - s3) + cl
  return v
}

/-- The opening of the wall disk (Lemma 10.1, step 1). The words of Lemma 13.1 are at
`o` as parts: the apices, the cell `i₀`, the vertices and the edges of the working society, the
working cylinder, the map of the sphere rendition and its cells. The program cuts the cylinder to
its first `z = s₀` cycles and radial paths, writes the words of stage `0` at `y`, and the header of
the stage at `hp`. -/
wram_def surfOpen (sliceP restrP writeP : ℕ) (z, o, hp) {
  np := mem[o]
  s0 := mem[o + 1]
  s1 := mem[o + 2]
  s2 := mem[o + 3]
  s3 := mem[o + 4]
  s4 := mem[o + 5]
  s5 := mem[o + 6]
  s6 := mem[o + 7]
  en := mem[o + 1 + np]
  i0 := mem[o + s1]
  cP := hp + 7
  t := sliceP(o, s4, cP, 0, s5 - s4)
  hq := cP + (s5 - s4)
  vr := restrP(cP, z, z, hq)
  k2 := mem[vr]
  cl := mem[vr + k2 + 1]
  y := hq + 2 * (s5 - s4)
  v := writeP(o, np, s0, s1, s2, s3, s4, s5, s6, en, i0, vr, cl, y, hp)
  return v
}

private theorem getElem_of_getD {l : List ℕ} {i v : ℕ} (h : l.getD i 0 = v) (hi : i < l.length) :
    l[i] = v := by
  rw [← List.getD_eq_getElem l 0 hi]; exact h

private theorem getElem_of_getD' {l : List ℕ} {i j v : ℕ} (hij : i = j) (h : l.getD j 0 = v)
    (hi : i < l.length) : l[i] = v := by
  subst hij; rw [← List.getD_eq_getElem l 0 hi]; exact h

private theorem free_cut (h n r h' : ℕ) (e : h + n = h') :
    Assn.free h (n + r) = Assn.free h n * Assn.free h' r := by
  subst e; exact Assn.free_add' h n r

private theorem free_rem (a R r : ℕ) (h : r ≤ R) :
    Assn.free a R = Assn.free a r * Assn.free (a + r) (R - r) := by
  rw [← Assn.free_add']; congr 1; wr_omega

private theorem free_one (a : ℕ) : Assn.free a 1 = (a ↦ 0) := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, Assn.free_succ, Assn.free_zero, mul_one]

local instance {a n : ℕ} : Affine (Assn.block a n) := ⟨Assn.noDebt_block a n⟩

set_option maxHeartbeats 2000000 in
/-- `openWrite` meets `openWriteSpec`. -/
theorem openWrite_meets {w : ℕ} {prog : Program} {f sliceP copyP : ℕ}
    (hproc : prog.procs[f]? = some (openWrite sliceP copyP))
    (hslice : Meets w prog sliceP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15))
    (hcopy : Meets w prog copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w prog f (openWriteSpec w) := by
  sep_enter ⟨ls, rw, i, rem⟩ with h6 hw ho hvr hi hhp hy
  -- the starts of the parts
  have hPL : partStart ls ls.length = (encParts ls).length := partStart_length ls
  have h01 : partStart ls 0 ≤ partStart ls 1 := partStart_mono ls (by wr_omega)
  have h12 : partStart ls 1 ≤ partStart ls 2 := partStart_mono ls (by wr_omega)
  have h23 : partStart ls 2 ≤ partStart ls 3 := partStart_mono ls (by wr_omega)
  have h34 : partStart ls 3 ≤ partStart ls 4 := partStart_mono ls (by wr_omega)
  have h45 : partStart ls 4 ≤ partStart ls 5 := partStart_mono ls (by wr_omega)
  have h56 : partStart ls 5 ≤ partStart ls 6 := partStart_mono ls (by wr_omega)
  have h6L : partStart ls 6 ≤ partStart ls ls.length := partStart_mono ls h6
  have hA0 : (ls.getD 0 []).length = partStart ls 1 - partStart ls 0 := by
    have : partStart ls 1 = partStart ls 0 + (ls.getD 0 []).length :=
      partStart_succ ls (by wr_omega)
    wr_omega
  have hA2 : (ls.getD 2 []).length = partStart ls 3 - partStart ls 2 := by
    have : partStart ls 3 = partStart ls 2 + (ls.getD 2 []).length :=
      partStart_succ ls (by wr_omega)
    wr_omega
  have hA3 : (ls.getD 3 []).length = partStart ls 4 - partStart ls 3 := by
    have : partStart ls 4 = partStart ls 3 + (ls.getD 3 []).length :=
      partStart_succ ls (by wr_omega)
    wr_omega
  have hA5 : (ls.getD 5 []).length = partStart ls 6 - partStart ls 5 := by
    have : partStart ls 6 = partStart ls 5 + (ls.getD 5 []).length :=
      partStart_succ ls (by wr_omega)
    wr_omega
  have hA6 : ((ls.drop 6).take (ls.length - 6)).flatten.length =
      partStart ls ls.length - partStart ls 6 := by
    have h := congrArg List.length (encParts_slice ls h6)
    rw [List.length_take, List.length_drop, ← hPL, Nat.min_def] at h
    split at h <;> wr_omega
  have hOW : (openWords ls rw).length = (partStart ls 1 - partStart ls 0) +
      ((partStart ls 6 - partStart ls 5) + 1 + (partStart ls ls.length - partStart ls 6)) +
      (partStart ls 3 - partStart ls 2) + (partStart ls 4 - partStart ls 3) + rw.length := by
    simp only [openWords, stageWords, List.length_append, List.length_cons, hA0, hA2, hA3, hA5,
      hA6]
    wr_omega
  -- the free memory
  have hfree : Assn.free y ((openWords ls rw).length + rem) =
      Assn.list y (List.replicate (partStart ls 1 - partStart ls 0) 0) *
      (Assn.list (y + (partStart ls 1 - partStart ls 0))
        (List.replicate (partStart ls 6 - partStart ls 5) 0) *
      ((y + (partStart ls 1 - partStart ls 0) + (partStart ls 6 - partStart ls 5) ↦ 0) *
      (Assn.list (y + (partStart ls 1 - partStart ls 0) + (partStart ls 6 - partStart ls 5) + 1)
        (List.replicate (partStart ls ls.length - partStart ls 6) 0) *
      (Assn.list (y + (partStart ls 1 - partStart ls 0) + (partStart ls 6 - partStart ls 5) + 1 +
          (partStart ls ls.length - partStart ls 6))
        (List.replicate (partStart ls 3 - partStart ls 2) 0) *
      (Assn.list (y + (partStart ls 1 - partStart ls 0) + (partStart ls 6 - partStart ls 5) + 1 +
          (partStart ls ls.length - partStart ls 6) + (partStart ls 3 - partStart ls 2))
        (List.replicate (partStart ls 4 - partStart ls 3) 0) *
      (Assn.list (y + (partStart ls 1 - partStart ls 0) + (partStart ls 6 - partStart ls 5) + 1 +
          (partStart ls ls.length - partStart ls 6) + (partStart ls 3 - partStart ls 2) +
          (partStart ls 4 - partStart ls 3))
        (List.replicate rw.length 0) *
      Assn.free (y + (partStart ls 1 - partStart ls 0) + (partStart ls 6 - partStart ls 5) + 1 +
          (partStart ls ls.length - partStart ls 6) + (partStart ls 3 - partStart ls 2) +
          (partStart ls 4 - partStart ls 3) + rw.length) rem)))))) := by
    rw [hOW, show partStart ls 1 - partStart ls 0 +
        (partStart ls 6 - partStart ls 5 + 1 + (partStart ls ls.length - partStart ls 6)) +
        (partStart ls 3 - partStart ls 2) + (partStart ls 4 - partStart ls 3) + rw.length + rem =
        (partStart ls 1 - partStart ls 0) + ((partStart ls 6 - partStart ls 5) + (1 +
        ((partStart ls ls.length - partStart ls 6) + ((partStart ls 3 - partStart ls 2) +
        ((partStart ls 4 - partStart ls 3) + (rw.length + rem)))))) by wr_omega]
    rw [free_cut _ (partStart ls 1 - partStart ls 0) _ _ rfl, free_cut _ (partStart ls 6 -
      partStart ls 5) _ _ rfl, free_cut _ 1 _ _ rfl, free_cut _ (partStart ls ls.length -
      partStart ls 6) _ _ rfl, free_cut _ (partStart ls 3 - partStart ls 2) _ _ rfl,
      free_cut _ (partStart ls 4 - partStart ls 3) _ _ rfl, free_cut _ rw.length _ _ rfl,
      free_one]
    rfl
  sep_apply hfree
  have hr0 : (List.replicate (partStart ls 1 - partStart ls 0) 0).length =
      partStart ls 1 - partStart ls 0 := List.length_replicate
  have hr5 : (List.replicate (partStart ls 6 - partStart ls 5) 0).length =
      partStart ls 6 - partStart ls 5 := List.length_replicate
  have hr6 : (List.replicate (partStart ls ls.length - partStart ls 6) 0).length =
      partStart ls ls.length - partStart ls 6 := List.length_replicate
  have hr2 : (List.replicate (partStart ls 3 - partStart ls 2) 0).length =
      partStart ls 3 - partStart ls 2 := List.length_replicate
  have hr3 : (List.replicate (partStart ls 4 - partStart ls 3) 0).length =
      partStart ls 4 - partStart ls 3 := List.length_replicate
  have hrc : (List.replicate rw.length 0).length = rw.length := List.length_replicate
  -- the parts
  sep_step from ((encParts ls), List.replicate (partStart ls 1 - partStart ls 0) 0,
    partStart ls 0, 0, partStart ls 1 - partStart ls 0)
  rw [slice_fresh, encParts_part' ls (i := 0) (j := 1) (by wr_omega) rfl]
  sep_step from ((encParts ls), List.replicate (partStart ls 6 - partStart ls 5) 0,
    partStart ls 5, 0, partStart ls 6 - partStart ls 5)
  rw [slice_fresh, encParts_part' ls (i := 5) (j := 6) (by wr_omega) rfl]
  sep_step
  sep_step from ((encParts ls), List.replicate (partStart ls ls.length - partStart ls 6) 0,
    partStart ls 6, 0, partStart ls ls.length - partStart ls 6)
  rw [slice_fresh, encParts_slice ls h6]
  sep_step from ((encParts ls), List.replicate (partStart ls 3 - partStart ls 2) 0,
    partStart ls 2, 0, partStart ls 3 - partStart ls 2)
  rw [slice_fresh, encParts_part' ls (i := 2) (j := 3) (by wr_omega) rfl]
  sep_step from ((encParts ls), List.replicate (partStart ls 4 - partStart ls 3) 0,
    partStart ls 3, 0, partStart ls 4 - partStart ls 3)
  rw [slice_fresh, encParts_part' ls (i := 3) (j := 4) (by wr_omega) rfl]
  sep_step from (rw, List.replicate rw.length 0)
  -- the header
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply (show Assn.list y (ls.getD 0 []) *
      (Assn.list (y + (partStart ls 1 - partStart ls 0)) (ls.getD 5 []) *
      ((y + (partStart ls 1 - partStart ls 0) + (partStart ls 6 - partStart ls 5) ↦
        ls.length - 6) *
      (Assn.list (y + (partStart ls 1 - partStart ls 0) + (partStart ls 6 - partStart ls 5) + 1)
        ((ls.drop 6).take (ls.length - 6)).flatten *
      (Assn.list (y + (partStart ls 1 - partStart ls 0) + (partStart ls 6 - partStart ls 5) + 1 +
          (partStart ls ls.length - partStart ls 6)) (ls.getD 2 []) *
      (Assn.list (y + (partStart ls 1 - partStart ls 0) + (partStart ls 6 - partStart ls 5) + 1 +
          (partStart ls ls.length - partStart ls 6) + (partStart ls 3 - partStart ls 2))
        (ls.getD 3 []) *
      Assn.list (y + (partStart ls 1 - partStart ls 0) + (partStart ls 6 - partStart ls 5) + 1 +
          (partStart ls ls.length - partStart ls 6) + (partStart ls 3 - partStart ls 2) +
          (partStart ls 4 - partStart ls 3)) rw))))) = Assn.list y (openWords ls rw) by
    simp only [openWords, stageWords, Assn.list_append, Assn.list_cons, List.length_append,
      List.length_cons, hA0, hA2, hA3, hA5, hA6, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
      mul_assoc])
  sep_step
  all_goals first | wr_omega | (simp only [openWriteCost]; wr_omega)

set_option maxHeartbeats 2000000 in
/-- **Opening the wall disk** (Lemma 10.1, step 1): `surfOpen` meets `openSpec`. -/
theorem surfOpen_meets {w : ℕ} {prog : Program} {f sliceP restrP writeP : ℕ}
    (hproc : prog.procs[f]? = some (surfOpen sliceP restrP writeP))
    (hslice : Meets w prog sliceP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15))
    (hrestr : Meets w prog restrP ((restrictCylSpec w).withCost fun x _ =>
      200 * x.1.enc.length + 300))
    (hwrite : Meets w prog writeP (openWriteSpec w)) :
    Meets w prog f (openSpec w) := by
  sep_enter ⟨G, p, σ, hW, W, M, s₀, out, rem⟩ with hans h10 hs₀ hs₀pos hoP hhp
  obtain ⟨hσ0, Z, R_sph, Γ, f_e, f_ext, S_w, R_w, hR_w, hCyl_w, T_w, vs, es, C_w, hN_w, P_w,
    rows, i₀, Zl, h, hZnd, hZeq, hout⟩ := hans
  subst hout
  obtain ⟨ls, hls⟩ : ∃ ls, lemma131Parts Zl i₀.1 vs (es.map Fin.val)
      (encodeCylinder T_w hR_w (fun _ => false) hN_w P_w) R_sph = ls := ⟨_, rfl⟩
  have hLW : lemma131Words Zl i₀.1 vs (es.map Fin.val)
      (encodeCylinder T_w hR_w (fun _ => false) hN_w P_w) R_sph = encParts ls := by
    rw [← hls]; rfl
  rw [hLW] at hoP hhp ⊢
  have hlsl : ls.length = R_sph.cells.length + 6 := by rw [← hls, lemma131Parts_length]
  have hl0 : ls.getD 0 [] = Zl := by rw [← hls]; rfl
  have hl1 : ls.getD 1 [] = [i₀.1] := by rw [← hls]; rfl
  have hl2 : ls.getD 2 [] = vs := by rw [← hls]; rfl
  have hl3 : ls.getD 3 [] = es.map Fin.val := by rw [← hls]; rfl
  have hl4 : ls.getD 4 [] = encodeCylinder T_w hR_w (fun _ => false) hN_w P_w := by
    rw [← hls]; rfl
  have hl5 : ls.getD 5 [] = R_sph.map.encode := by rw [← hls]; rfl
  have hl6 : ((ls.drop 6).take (ls.length - 6)).flatten = R_sph.cells.flatMap Cell.encode := by
    rw [List.take_of_length_le (by simp), ← hls]
    rfl
  -- the starts of the parts
  have hEl : ls.length + 2 ≤ (encParts ls).length := by rw [encParts_length]; wr_omega
  have hPL : partStart ls ls.length = (encParts ls).length := partStart_length ls
  have hOB : openBud (encParts ls).length = 400 * (encParts ls).length + 1000 := rfl
  have hP1 : partStart ls 1 = partStart ls 0 + Zl.length := by
    have := partStart_succ ls (i := 0) (by wr_omega); rwa [hl0] at this
  have hP2 : partStart ls 2 = partStart ls 1 + 1 := by
    have := partStart_succ ls (i := 1) (by wr_omega); rwa [hl1] at this
  have hP3 : partStart ls 3 = partStart ls 2 + vs.length := by
    have := partStart_succ ls (i := 2) (by wr_omega); rwa [hl2] at this
  have hP4 : partStart ls 4 = partStart ls 3 + es.length := by
    have := partStart_succ ls (i := 3) (by wr_omega); rwa [hl3, List.length_map] at this
  obtain ⟨cd, hcd⟩ : ∃ cd : CylData,
      cd = ⟨S_w, R_w, T_w, hR_w, fun _ => false, σ, C_w, hN_w, σ, P_w⟩ := ⟨_, rfl⟩
  have hcde : cd.enc = encodeCylinder T_w hR_w (fun _ => false) hN_w P_w := by rw [hcd]; rfl
  have hP5 : partStart ls 5 = partStart ls 4 + cd.enc.length := by
    have := partStart_succ ls (i := 4) (by wr_omega); rwa [hl4, ← hcde] at this
  have hP6 : partStart ls 6 = partStart ls 5 + R_sph.map.encode.length := by
    have := partStart_succ ls (i := 5) (by wr_omega); rwa [hl5] at this
  have hP7 : partStart ls ls.length - partStart ls 6 =
      (R_sph.cells.flatMap Cell.encode).length := by
    have h7 := congrArg List.length (encParts_slice ls (show 6 ≤ ls.length by wr_omega))
    rw [List.length_take, List.length_drop, hl6, hPL, Nat.min_def] at h7
    split at h7 <;> wr_omega
  have hP0 : ls.length + 2 = partStart ls 0 := by simp [partStart]
  have hP16 : partStart ls 6 ≤ partStart ls ls.length :=
    partStart_mono ls (show 6 ≤ ls.length by wr_omega)
  -- the stage
  have h4 : 4 ≤ σ := by wr_omega
  obtain ⟨St, hSt⟩ : ∃ St, St = h.stage M h4 hs₀ hs₀pos := ⟨_, rfl⟩
  have hLst : St.IsListed := by rw [hSt]; exact h.stage_isListed M h4 hs₀ hs₀pos
  have hRw : St.R.words = R_sph.words := by rw [hSt]; rfl
  have hvl : St.emb.vList = vs := by rw [hSt]; exact h.emb_vList
  have hel : St.emb.eList = es.map Fin.val := by rw [hSt]; exact h.emb_eList
  have hcw : St.cylWords = cd.restrictWords s₀ s₀ := by
    rw [hSt, hcd]; exact h.stage_cylWords M h4 hs₀ hs₀pos
  have hSi0 : St.i₀.1 = i₀.1 := by rw [hSt]; rfl
  have hA : St.A = Z := by rw [hSt]; rfl
  obtain ⟨hWG, hinj, hrows⟩ := h.open_rows h4
  -- the memory
  obtain ⟨R1, hR1⟩ : ∃ R1, R1 = openBud (encParts ls).length + rem - (7 + 3 * cd.enc.length) :=
    ⟨_, rfl⟩
  have hcdL : cd.enc.length ≤ (encParts ls).length := by wr_omega
  have hfree : Assn.free hp (openBud (encParts ls).length + rem) = (hp ↦ 0) * ((hp + 1 ↦ 0) *
      ((hp + 2 ↦ 0) * ((hp + 3 ↦ 0) * ((hp + 4 ↦ 0) * ((hp + 5 ↦ 0) * ((hp + 6 ↦ 0) *
      (Assn.list (hp + 7) (List.replicate (partStart ls 5 - partStart ls 4) 0) *
      Assn.free (hp + 7 + (partStart ls 5 - partStart ls 4)) (2 * cd.enc.length + R1)))))))) := by
    conv_lhs => rw [show openBud (encParts ls).length + rem = 1 + (1 + (1 + (1 + (1 + (1 + (1 +
      ((partStart ls 5 - partStart ls 4) + (2 * cd.enc.length + R1)))))))) by
        wr_omega]
    rw [free_cut hp 1 _ (hp + 1) rfl, free_cut (hp + 1) 1 _ (hp + 2) (by wr_omega),
      free_cut (hp + 2) 1 _ (hp + 3) (by wr_omega), free_cut (hp + 3) 1 _ (hp + 4) (by wr_omega),
      free_cut (hp + 4) 1 _ (hp + 5) (by wr_omega), free_cut (hp + 5) 1 _ (hp + 6) (by wr_omega),
      free_cut (hp + 6) 1 _ (hp + 7) (by wr_omega),
      free_cut (hp + 7) (partStart ls 5 - partStart ls 4) _ _ rfl,
      free_one, free_one, free_one, free_one, free_one, free_one, free_one]
    rfl
  sep_apply hfree
  have hw1 : 1 < 2 ^ w := by wr_omega
  -- the starts of the parts
  sep_step
  have e := hnp.trans (getElem_of_getD (encParts_getD_zero ls) (by wr_omega)); subst e
  sep_step
  have e := hs0.trans (getElem_of_getD' (show 1 = 0 + 1 from rfl)
    (encParts_getD_start ls (by wr_omega)) (by wr_omega)); subst e
  sep_step
  have e := hs1.trans (getElem_of_getD' (show 2 = 1 + 1 from rfl)
    (encParts_getD_start ls (by wr_omega)) (by wr_omega)); subst e
  sep_step
  have e := hs2.trans (getElem_of_getD' (show 3 = 2 + 1 from rfl)
    (encParts_getD_start ls (by wr_omega)) (by wr_omega)); subst e
  sep_step
  have e := hs3.trans (getElem_of_getD' (show 4 = 3 + 1 from rfl)
    (encParts_getD_start ls (by wr_omega)) (by wr_omega)); subst e
  sep_step
  have e := hs4.trans (getElem_of_getD' (show 5 = 4 + 1 from rfl)
    (encParts_getD_start ls (by wr_omega)) (by wr_omega)); subst e
  sep_step
  have e := hs5.trans (getElem_of_getD' (show 6 = 5 + 1 from rfl)
    (encParts_getD_start ls (by wr_omega)) (by wr_omega)); subst e
  sep_step
  have e := hs6.trans (getElem_of_getD' (show 7 = 6 + 1 from rfl)
    (encParts_getD_start ls (by wr_omega)) (by wr_omega)); subst e
  sep_step
  have e := hen.trans (getElem_of_getD' (show ls.length + 1 = ls.length + 1 from rfl)
    (encParts_getD_start ls le_rfl) (by wr_omega)); subst e
  sep_step
  have hi0v : (encParts ls).getD (partStart ls 1 + 0) 0 = i₀.1 := by
    rw [encParts_getD_part ls (by wr_omega) (by rw [hl1]; simp), hl1]; rfl
  have e := hi0.trans (getElem_of_getD' (show partStart ls 1 = partStart ls 1 + 0 from rfl)
    hi0v (by wr_omega)); subst e
  -- the working cylinder, cut to `s₀` cycles and radial paths
  sep_step
  have hm4 : partStart ls 5 - partStart ls 4 = cd.enc.length := by wr_omega
  have hr4 : (List.replicate (partStart ls 5 - partStart ls 4) 0).length =
      partStart ls 5 - partStart ls 4 := List.length_replicate
  sep_step from ((encParts ls), List.replicate (partStart ls 5 - partStart ls 4) 0,
    partStart ls 4, 0, partStart ls 5 - partStart ls 4)
  rw [slice_fresh, encParts_part' ls (i := 4) (j := 5) (by wr_omega) rfl, hl4, ← hcde]
  sep_step
  try subst hhq
  sep_apply (show Assn.free (hp + 7 + (partStart ls 5 - partStart ls 4)) (2 * cd.enc.length + R1) =
      Assn.free (hp + 7 + cd.enc.length) (2 * cd.enc.length + R1) by rw [hm4])
  have hcs : s₀ ≤ cd.s := by rw [hcd]; show s₀ ≤ σ; wr_omega
  have hcK : s₀ ≤ cd.K := by rw [hcd]; show s₀ ≤ σ; wr_omega
  have hcyw : hp + 7 + cd.enc.length < 2 ^ w := by wr_omega
  have hrw : hp + 7 + cd.enc.length + 2 * cd.enc.length + R1 < 2 ^ w := by wr_omega
  sep_step from (cd, s₀, s₀, R1)
  obtain ⟨ls', hls'⟩ : ∃ ls', cd.restrictWords s₀ s₀ = encParts ls' := ⟨_, rfl⟩
  have hrw0 : (cd.restrictWords s₀ s₀).getD 0 0 = ls'.length := by rw [hls', encParts_getD_zero]
  have hrwL : (cd.restrictWords s₀ s₀).getD (ls'.length + 1) 0 =
      (cd.restrictWords s₀ s₀).length := by
    rw [hls', encParts_getD_start ls' le_rfl, partStart_length]
  have hrwlen : ls'.length + 2 ≤ (cd.restrictWords s₀ s₀).length := by
    rw [hls', encParts_length]; wr_omega
  sep_step
  have e := hk2.trans (getElem_of_getD hrw0 (by wr_omega)); subst e
  sep_step
  have e := hcl.trans (getElem_of_getD hrwL (by wr_omega)); subst e
  sep_step
  try subst hy
  rw [hm4] at *
  -- the words of stage `0`
  have hOWeq : openWords ls (cd.restrictWords s₀ s₀) =
      stageWords Zl St.R.words St.emb.vList St.emb.eList St.cylWords := by
    rw [openWords, hl0, hl5, hl2, hl3, hl6, show ls.length - 6 = R_sph.cells.length by wr_omega,
      hRw, hvl, hel, hcw]
    rfl
  have hOWl : (openWords ls (cd.restrictWords s₀ s₀)).length ≤
      (encParts ls).length + 1 + (cd.restrictWords s₀ s₀).length := by
    have hA6 : ((ls.drop 6).take (ls.length - 6)).flatten.length =
        partStart ls ls.length - partStart ls 6 := by
      have h := congrArg List.length (encParts_slice ls (show 6 ≤ ls.length by wr_omega))
      rw [List.length_take, List.length_drop, ← hPL, Nat.min_def] at h
      split at h <;> wr_omega
    have hA0 : (ls.getD 0 []).length = partStart ls 1 - partStart ls 0 := by
      have : partStart ls 1 = partStart ls 0 + (ls.getD 0 []).length :=
        partStart_succ ls (by wr_omega)
      wr_omega
    have hA2 : (ls.getD 2 []).length = partStart ls 3 - partStart ls 2 := by
      have : partStart ls 3 = partStart ls 2 + (ls.getD 2 []).length :=
        partStart_succ ls (by wr_omega)
      wr_omega
    have hA3 : (ls.getD 3 []).length = partStart ls 4 - partStart ls 3 := by
      have : partStart ls 4 = partStart ls 3 + (ls.getD 3 []).length :=
        partStart_succ ls (by wr_omega)
      wr_omega
    have hA5 : (ls.getD 5 []).length = partStart ls 6 - partStart ls 5 := by
      have : partStart ls 6 = partStart ls 5 + (ls.getD 5 []).length :=
        partStart_succ ls (by wr_omega)
      wr_omega
    simp only [openWords, stageWords, List.length_append, List.length_cons, hA0, hA2, hA3, hA5,
      hA6]
    wr_omega
  obtain ⟨R2, hR2⟩ : ∃ R2, R2 = R1 - (openWords ls (cd.restrictWords s₀ s₀)).length := ⟨_, rfl⟩
  sep_apply (show Assn.free (hp + 7 + cd.enc.length + 2 * cd.enc.length) R1 =
      Assn.free (hp + 7 + cd.enc.length + 2 * cd.enc.length)
        ((openWords ls (cd.restrictWords s₀ s₀)).length + R2) by
    rw [show (openWords ls (cd.restrictWords s₀ s₀)).length + R2 = R1 by wr_omega])
  have hyw : hp + 7 + cd.enc.length + 2 * cd.enc.length +
      (openWords ls (cd.restrictWords s₀ s₀)).length + R2 < 2 ^ w := by wr_omega
  sep_step from (ls, cd.restrictWords s₀ s₀, i₀.1, R2)
  have hZL : partStart ls 1 - partStart ls 0 = Zl.length := by wr_omega
  have hML : partStart ls 6 - partStart ls 5 + 1 + (partStart ls ls.length - partStart ls 6) =
      St.R.words.length := by
    rw [hRw]; simp only [SurfaceRendition.words, List.length_append, List.length_cons]; wr_omega
  have hVL : partStart ls 3 - partStart ls 2 = St.emb.vList.length := by rw [hvl]; wr_omega
  have hEL : partStart ls 4 - partStart ls 3 = St.emb.eList.length := by
    rw [hel, List.length_map]; wr_omega
  sep_apply (show (hp + 1 ↦ partStart ls 1 - partStart ls 0) = (hp + 1 ↦ Zl.length) by
    rw [hZL])
  sep_apply (show (hp + 2 ↦ partStart ls 6 - partStart ls 5 + 1 +
      (partStart ls ls.length - partStart ls 6)) = (hp + 2 ↦ St.R.words.length) by rw [hML])
  sep_apply (show (hp + 3 ↦ i₀.1) = (hp + 3 ↦ St.i₀.1) by rw [hSi0])
  sep_apply (show (hp + 4 ↦ partStart ls 3 - partStart ls 2) = (hp + 4 ↦ St.emb.vList.length) by
    rw [hVL])
  sep_apply (show (hp + 5 ↦ partStart ls 4 - partStart ls 3) = (hp + 5 ↦ St.emb.eList.length) by
    rw [hEL])
  sep_apply (show (hp + 6 ↦ (cd.restrictWords s₀ s₀).length) = (hp + 6 ↦ St.cylWords.length) by
    rw [hcw])
  sep_apply (show Assn.list (hp + 7 + cd.enc.length + 2 * cd.enc.length)
      (openWords ls (cd.restrictWords s₀ s₀)) = Assn.list (hp + 7 + cd.enc.length +
        2 * cd.enc.length) (stageWords Zl St.R.words St.emb.vList St.emb.eList St.cylWords) by
    rw [hOWeq])
  have hAeq : Zl.toFinset = St.A := by rw [hA, hZeq]
  have hOWL : (stageWords Zl St.R.words St.emb.vList St.emb.eList St.cylWords).length =
      (openWords ls (cd.restrictWords s₀ s₀)).length := by rw [hOWeq]
  sep_apply (free_rem v R2 rem (by wr_omega))
  sep_step
  all_goals first
    | exact ⟨rows, hinj, hrows⟩
    | wr_omega | (simp only [openWriteCost, openBud]; wr_omega)

end MinorDecomp
