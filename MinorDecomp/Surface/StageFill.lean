module

public import MinorDecomp.Surface.StageHit
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The fill step of Lemma 10.1 as a program

The program of Lemma 10.1 (`lem:r5g-local`, Section 10) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026), ends with a fill (step 3) when both letters miss. The program cuts the cylinder of the
current disk to its first `t = m(p, B)^{3B-2}` cycles and radial paths, runs Lemma 10.2 on this
banked cylinder, moves the deletions of Lemma 10.2 into `G`, pastes the disk rendition into the
current cell, and writes the answer of Lemma 10.1 (`surfaceOutWords`).

* `Stage.fillCyl_no_cross_of_miss`: when both letters miss, the hypothesis of Lemma 10.2 holds.
* `Stage.fillStep`: an answer of Lemma 10.2 gives, after the paste, the conclusion of `fillWith`.
* `surfFill`: the fill step (`fillSpec`, time and memory `fillBud`).
-/

@[expose] public section

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std

namespace Stage

variable {G : Graph} {σ : ℕ} {WD : WorkDisk σ} {t0 : Fin σ} {M : ℕ}
  {keep : List (List ℕ × List ℕ × List ℕ)} {j s a : ℕ}

/-- **The hypothesis of the fill, from the misses of the letter test** (Lemma 10.1). Let `r ≥ 4`,
`B ≥ B_p(r)`, and `t₀` with `8r ≤ t₀` and `t₀ + 4p² < s`. If for both letters no linkage agrees with
the radial paths outside cycle `c - 2`, where `c ≥ t₀ + 8r + 3`, then the radial paths of `fillCyl`
carry no `B` disjoint crossing pairs agreeing with them outside its last cycle
(`TracedMap.miss_letter`). -/
theorem fillCyl_no_cross_of_miss (St : Stage G WD t0 M keep j s a) {t₀ : ℕ} (ht0 : 0 < t₀)
    (heven : 2 ∣ t₀) (hts : t₀ ≤ s) {p r B c : ℕ} (hp : 5 ≤ p) (hr : 4 ≤ r)
    (hB : crossingBudget p r ≤ B) (hKp : ¬ (completeGraph p).HasMinor St.S.graph)
    (h8r : 8 * r ≤ t₀) (hts' : t₀ + 4 * p ^ 2 < s) (hcs : c < s) (hc : t₀ + 8 * r + 3 ≤ c)
    (hmiss : ∀ ℓ : SurfaceLetter, ¬ ∃ L, IsRayLinkage St.S St.P (surfaceWordPairs [ℓ] r) L
      (St.T.ringOuter St.hRc St.arcChoice St.hN ⟨c - 2, by wr_omega⟩)) :
    ¬ HasDisjointCrossingPairs St.S (St.fillCyl ht0 heven hts).allRadials
      ((St.fillCyl ht0 heven hts).outerAt ⟨t₀ - 1, by wr_omega⟩) B := by
  rw [fillCyl_allRadials]
  intro hcross
  obtain ⟨ℓ, L, hL⟩ := TracedMap.miss_letter St.hS St.hCyl St.hP hp hr hB hKp h8r hts hts'
    (by wr_omega) hcross
  exact hmiss ℓ ⟨L, hL.mono (TracedMap.ringOuter_anti St.arcChoice St.hN
    (Fin.mk_le_mk.mpr (by wr_omega)))⟩

/-- **The fill step on words** (Lemma 10.1, step 3). An answer of
Lemma 10.2 for the society of the current disk is the deletions `Zl` and a disk rendition `B'`
(`encodeDeletedRendition`). The paste of `B'` into the current cell can run, and each answer of
the paste is the words of a rendition `R''` with the conclusion of `fillWith`, for the deletions
of the stage together with `Zl` moved into `G`. -/
theorem fillStep (St : Stage G WD t0 M keep j s a) (hLst : St.IsListed) {T : ℕ}
    {out : List ℕ} (h : IsDeletedRenditionAnswer St.S T out) :
    ∃ (Zl : List ℕ) (B' : Rendition), out = encodeDeletedRendition Zl B' ∧ Zl.Nodup ∧
      (∀ z ∈ Zl, z < St.S.graph.n ∧ z ∉ St.S.sites) ∧
      (∀ rem, CellPastePre (St.pasteIdx Zl B' rem)) ∧
      ∀ rem outP, IsCellPasteAnswer (St.pasteIdx Zl B' rem) outP →
        ∃ R'' : SurfaceRendition, outP = R''.words ∧
          St.A ∪ (Zl.map fun z => St.emb.vList.getD z 0).toFinset ⊆ Finset.range G.n ∧
          (St.A ∪ (Zl.map fun z => St.emb.vList.getD z 0).toFinset).card ≤ a + T ∧
          R''.IsRenditionOff G (St.A ∪ (Zl.map fun z => St.emb.vList.getD z 0).toFinset) ∧
          R''.DepthAtMost G T ∧ R''.breadth ≤ T ∧
          R''.map.eulerChar = SurfaceWord.eulerChar St.w ∧
          (R''.map.IsOrientable ↔ SurfaceWord.isOrientable St.w = true) ∧
          R''.DisjointVortexDisks ∧ keep ⊆ R''.cells.map Cell.data := by
  classical
  obtain ⟨Zl, B', hout, hnd, hcard, hZ, hB', hbr, hd, hdisj⟩ := h
  have hZ' : ∀ z ∈ Zl, z < St.S.graph.n ∧ z ∉ St.S.sites := fun z hz =>
    hZ z (List.mem_toFinset.mpr hz)
  obtain ⟨-, hBrel, -⟩ := St.pasteFill hZ hB' hd hdisj
  refine ⟨Zl, B', hout, hnd, hZ', fun rem => St.pasteIdx_pre hLst rem hZ hBrel.isBordered,
    fun rem outP hP => ?_⟩
  obtain ⟨R'', hRw, hR'', hχ, hor, hdata⟩ := St.pasteIdx_answer hLst hP
  have himg : (Zl.map fun z => St.emb.vList.getD z 0).toFinset = Zl.toFinset.image St.emb.vEmb := by
    rw [hLst.1]
    ext x
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
  rw [himg]
  exact ⟨R'', hRw, St.fillWith hcard hZ hB' hbr hd hdisj R'' hR'' hχ hor hdata⟩

end Stage

/-- The words at the end of Lemma 10.1: the deletions with their number first, then the surface
rendition. -/
def surfaceOutWords (A : List ℕ) (R : SurfaceRendition) : List ℕ :=
  encList A ++ R.words

/-- The fill (Lemma 10.1, step 3): the first `t` cycles and radial paths of the current
disk as a banked cylinder, Lemma 10.2 on it, the deletions moved into `G`, the paste of the disk
rendition into the current cell, and the words `surfaceOutWords` of the result
(`writeOut`). -/
wram_def surfFill (restrP fillP mapP pasteP outP : ℕ)
    (p, B, t, aP, aL, rP, rL, i0, vP, vL, eP, eL, cyP, cL, hp) {
  vr := restrP(cyP, t, t, hp + 2)
  k2 := mem[vr]
  cl := mem[vr + k2 + 1]
  h2 := hp + 2 + 2 * cL
  vf := fillP(p, B, vr, cl, h2)
  o := mem[h2]
  ol := mem[h2 + 1]
  zl := mem[o]
  u := mapP(vP, o + 1, zl, vf)
  hq := vf + zl
  vq := pasteP(rP, rL, i0, vf, zl, o + 1 + zl, ol - (1 + zl), vP, vL, eP, eL, hq)
  ro := mem[hq]
  rl := mem[hq + 1]
  v := outP(aP, aL, vf, zl, ro, rl, vq, hp)
  return v
}

/-- Logical index of `fillSpec`: a stage `St` with its deletions `Al`, the numbers `p` and `B` of
Lemma 10.2, a bound `N` on the length of the words of the stage, and the free memory `rem` left to
the caller. -/
structure FillIdx where
  G : Graph
  σ : ℕ
  WD : WorkDisk σ
  t0 : Fin σ
  M : ℕ
  keep : List (List ℕ × List ℕ × List ℕ)
  j : ℕ
  s : ℕ
  a : ℕ
  St : Stage G WD t0 M keep j s a
  Al : List ℕ
  p : ℕ
  B : ℕ
  N : ℕ
  rem : ℕ

/-- The time and memory of `surfFill`, for the time and memory `F` of Lemma 10.2 at sizes up to
`N` and the constant `cPaste` of the paste. -/
def fillBud (F cPaste N : ℕ) : ℕ :=
  400 * (N + F + cPaste * (2 * N + F + 1)) + 1000

/-- Spec of the fill step (Lemma 10.1, step 3). The program reads
a stage with its deletions `Al` and runs Lemma 10.2 with the numbers `p` and `B` on the first
`t = m(p, B)^{3B-2}` cycles and radial paths of the cylinder. It writes `(y, len)` at `hp, hp + 1`
and the answer `surfaceOutWords Al' R` at `y`, with the conclusion of `fillWith` for `Al'` and `R`.
-/
noncomputable def fillSpec (w : ℕ) (m : ℕ → ℕ → ℕ) (FB : ℕ × ℕ → ℕ → ℕ) (cPaste : ℕ) :
    Spec FillIdx where
  pre := fun x args => ⨆ (aP : ℕ) (rP : ℕ) (vP : ℕ) (eP : ℕ) (cyP : ℕ) (hp : ℕ),
    ⌜args = [x.p, x.B, (m x.p x.B) ^ (3 * x.B - 2), aP, x.Al.length, rP, x.St.R.words.length,
        x.St.i₀.1, vP, x.St.emb.vList.length, eP, x.St.emb.eList.length, cyP,
        x.St.cylWords.length, hp] ∧
      x.St.IsListed ∧ x.Al.Nodup ∧ x.Al.toFinset = x.St.A ∧
      5 ≤ x.p ∧ 2 ≤ x.B ∧ ¬ (completeGraph x.p).HasMinor x.G ∧
      (∃ (ht0 : 0 < (m x.p x.B) ^ (3 * x.B - 2)) (heven : 2 ∣ (m x.p x.B) ^ (3 * x.B - 2))
        (hts : (m x.p x.B) ^ (3 * x.B - 2) ≤ x.s),
        ¬ HasDisjointCrossingPairs x.St.S (x.St.fillCyl ht0 heven hts).allRadials
          ((x.St.fillCyl ht0 heven hts).outerAt ⟨(m x.p x.B) ^ (3 * x.B - 2) - 1, by wr_omega⟩)
          x.B) ∧
      (stageWords x.Al x.St.R.words x.St.emb.vList x.St.emb.eList x.St.cylWords).length ≤ x.N ∧
      fillOrderBound m x.p x.B < 2 ^ w ∧
      aP + x.Al.length < 2 ^ w ∧ rP + x.St.R.words.length < 2 ^ w ∧
      vP + x.St.emb.vList.length < 2 ^ w ∧ eP + x.St.emb.eList.length < 2 ^ w ∧
      cyP + x.St.cylWords.length < 2 ^ w ∧
      hp + fillBud (monoSize2 FB (x.p, x.B) x.N) cPaste x.N + x.rem < 2 ^ w⌝ *
    Assn.list aP x.Al * Assn.list rP x.St.R.words * Assn.list vP x.St.emb.vList *
    Assn.list eP x.St.emb.eList * Assn.list cyP x.St.cylWords *
    Assn.free hp (fillBud (monoSize2 FB (x.p, x.B) x.N) cPaste x.N + x.rem) *
    $ (fillBud (monoSize2 FB (x.p, x.B) x.N) cPaste x.N : ℤ)
  post := fun x args v => ⨆ (aP : ℕ) (rP : ℕ) (vP : ℕ) (eP : ℕ) (cyP : ℕ) (hp : ℕ)
      (y : ℕ) (Al' : List ℕ) (R : SurfaceRendition),
    ⌜args = [x.p, x.B, (m x.p x.B) ^ (3 * x.B - 2), aP, x.Al.length, rP, x.St.R.words.length,
        x.St.i₀.1, vP, x.St.emb.vList.length, eP, x.St.emb.eList.length, cyP,
        x.St.cylWords.length, hp] ∧
      Al'.Nodup ∧ Al'.toFinset ⊆ Finset.range x.G.n ∧
      Al'.toFinset.card ≤ x.a + fillOrderBound m x.p x.B ∧
      R.IsRenditionOff x.G Al'.toFinset ∧ R.DepthAtMost x.G (fillOrderBound m x.p x.B) ∧
      R.breadth ≤ fillOrderBound m x.p x.B ∧
      R.map.eulerChar = SurfaceWord.eulerChar x.St.w ∧
      (R.map.IsOrientable ↔ SurfaceWord.isOrientable x.St.w = true) ∧
      R.DisjointVortexDisks ∧ x.keep ⊆ R.cells.map Cell.data ∧
      hp + 2 ≤ y ∧ v = y + (surfaceOutWords Al' R).length ∧
      v ≤ hp + fillBud (monoSize2 FB (x.p, x.B) x.N) cPaste x.N⌝ *
    Assn.list aP x.Al * Assn.list rP x.St.R.words * Assn.list vP x.St.emb.vList *
    Assn.list eP x.St.emb.eList * Assn.list cyP x.St.cylWords *
    (hp ↦ y) * (hp + 1 ↦ (surfaceOutWords Al' R).length) *
    Assn.list y (surfaceOutWords Al' R) * Assn.free v x.rem

private theorem getElem_of_getD {l : List ℕ} {i v : ℕ} (h : l.getD i 0 = v) (hi : i < l.length) :
    l[i] = v := by
  rw [← List.getD_eq_getElem l 0 hi]; exact h

private theorem free_cut (h n r h' : ℕ) (e : h + n = h') :
    Assn.free h (n + r) = Assn.free h n * Assn.free h' r := by
  subst e; exact Assn.free_add' h n r

private theorem free_one (a : ℕ) : Assn.free a 1 = (a ↦ 0) := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, Assn.free_succ, Assn.free_zero, mul_one]

local instance {a n : ℕ} : Affine (Assn.block a n) := ⟨Assn.noDebt_block a n⟩

/-- Write the answer `surfaceOutWords (A ++ Z) R` at `vq`: the number `|A| + |Z|`, the lists `A`
and `Z`, and the words of `R`. Then write at `hp` the place `vq` and the length of the answer.
Return the end of the answer. -/
wram_def writeOut (copyP : ℕ) (aP, aL, zP, zL, rP, rL, vq, hp) {
  mem[vq] := aL + zL
  u := copyP(aP, vq + 1, aL)
  u := copyP(zP, vq + 1 + aL, zL)
  u := copyP(rP, vq + 1 + aL + zL, rL)
  mem[hp] := vq
  mem[hp + 1] := 1 + aL + zL + rL
  v := vq + 1 + aL + zL + rL
  return v
}

/-- The time of `writeOut`. -/
def writeOutCost (A Z : List ℕ) (R : SurfaceRendition) : ℕ :=
  17 * (A.length + Z.length + R.words.length) + 100

/-- Spec of `writeOut`, with index `(A, Z, R, rem)`: from the lists `A`, `Z` and the words of `R`,
write `surfaceOutWords (A ++ Z) R` at `vq` and its place and length at `hp, hp + 1`, in time
`writeOutCost A Z R`. The free memory `rem` after the answer is left to the caller. -/
noncomputable def writeOutSpec (w : ℕ) : Spec (List ℕ × List ℕ × SurfaceRendition × ℕ) where
  pre := fun (A, Z, R, rem) args => ⨆ (aP : ℕ) (zP : ℕ) (rP : ℕ) (vq : ℕ) (hp : ℕ),
    ⌜args = [aP, A.length, zP, Z.length, rP, R.words.length, vq, hp] ∧ 1 < 2 ^ w ∧
      vq + 1 + A.length + Z.length + R.words.length + rem < 2 ^ w⌝ *
    Assn.list aP A * Assn.list zP Z * Assn.list rP R.words * (hp ↦ 0) * (hp + 1 ↦ 0) *
    Assn.free vq (1 + A.length + Z.length + R.words.length + rem) *
    $ (writeOutCost A Z R : ℤ)
  post := fun (A, Z, R, rem) args v => ⨆ (aP : ℕ) (zP : ℕ) (rP : ℕ) (vq : ℕ) (hp : ℕ),
    ⌜args = [aP, A.length, zP, Z.length, rP, R.words.length, vq, hp] ∧
      v = vq + (surfaceOutWords (A ++ Z) R).length⌝ *
    Assn.list aP A * Assn.list zP Z * Assn.list rP R.words * (hp ↦ vq) *
    (hp + 1 ↦ (surfaceOutWords (A ++ Z) R).length) * Assn.list vq (surfaceOutWords (A ++ Z) R) *
    Assn.free v rem

/-- `writeOut` meets `writeOutSpec`. -/
theorem writeOut_meets {w : ℕ} {prog : Program} {f copyP : ℕ}
    (hproc : prog.procs[f]? = some (writeOut copyP))
    (hcopy : Meets w prog copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w prog f (writeOutSpec w) := by
  sep_enter ⟨A, Z, R, rem⟩ with hw hfit
  have hfree : Assn.free vq (1 + A.length + Z.length + R.words.length + rem) = (vq ↦ 0) *
      (Assn.list (vq + 1) (List.replicate A.length 0) *
      (Assn.list (vq + 1 + A.length) (List.replicate Z.length 0) *
      (Assn.list (vq + 1 + A.length + Z.length) (List.replicate R.words.length 0) *
        Assn.free (vq + 1 + A.length + Z.length + R.words.length) rem))) := by
    rw [show 1 + A.length + Z.length + R.words.length + rem =
        1 + (A.length + (Z.length + (R.words.length + rem))) by wr_omega,
      free_cut vq 1 _ (vq + 1) rfl, free_cut (vq + 1) A.length _ _ rfl,
      free_cut (vq + 1 + A.length) Z.length _ _ rfl,
      free_cut (vq + 1 + A.length + Z.length) R.words.length _ _ rfl, free_one]
    rfl
  sep_apply hfree
  have hrA : (List.replicate A.length 0).length = A.length := List.length_replicate
  have hrZ : (List.replicate Z.length 0).length = Z.length := List.length_replicate
  have hrR : (List.replicate R.words.length 0).length = R.words.length := List.length_replicate
  sep_step
  sep_step from (A, List.replicate A.length 0)
  sep_step from (Z, List.replicate Z.length 0)
  sep_step from (R.words, List.replicate R.words.length 0)
  sep_step
  sep_step
  sep_step
  have hOL : (surfaceOutWords (A ++ Z) R).length = 1 + A.length + Z.length + R.words.length := by
    simp only [surfaceOutWords, encList, List.length_append, List.length_cons]
    wr_omega
  sep_apply (show (vq ↦ A.length + Z.length) * (Assn.list (vq + 1) A *
      (Assn.list (vq + 1 + A.length) Z * Assn.list (vq + 1 + A.length + Z.length) R.words)) =
      Assn.list vq (surfaceOutWords (A ++ Z) R) by
    rw [surfaceOutWords, encList, List.cons_append, Assn.list_cons, Assn.list_append,
      Assn.list_append, List.length_append]
    simp only [Nat.add_assoc, mul_assoc])
  rw [← hOL]
  sep_step
  all_goals ((try simp only [writeOutCost]); wr_omega)

set_option maxHeartbeats 2000000 in
/-- **The fill step** (Lemma 10.1, step 3): `surfFill` meets `fillSpec`. -/
theorem surfFill_meets {w : ℕ} {prog : Program} {f restrP fillP mapP pasteP outP : ℕ}
    {m : ℕ → ℕ → ℕ} {T_m : ℕ × ℕ → ℕ} {T_RM : ℕ × ℕ → ℕ → ℕ} {T_cyl : ℕ → ℕ → ℕ}
    {T_init T_prep T_split T_paste : ℕ × ℕ → ℕ → ℕ} {cPaste : ℕ}
    (hproc : prog.procs[f]? = some (surfFill restrP fillP mapP pasteP outP))
    (hrestr : Meets w prog restrP ((restrictCylSpec w).withCost fun x _ =>
      200 * x.1.enc.length + 300))
    (hfill : Meets w prog fillP (fillMainSpec w m T_m T_RM T_cyl T_init T_prep T_split T_paste
      (bankedRootRep m)))
    (hmap : Meets w prog mapP ((mapThroughSpec w).withCost fun x _ => 25 * x.2.1.length + 12))
    (hpaste : Meets w prog pasteP (cellPasteSpec w cPaste))
    (hout : Meets w prog outP (writeOutSpec w)) :
    Meets w prog f (fillSpec w m (fillMainBud m T_m T_RM T_cyl T_init T_prep T_split T_paste)
      cPaste) := by
  sep_enter ⟨G, σ, WD, t0, M, keep, j, s, a, St, Al, p, B, N, rem⟩ with
    hLst hAnd hAeq hp5 hB2 hKp hno hsz hfob haP hrP hvP heP hcyP hhp
  obtain ⟨ht0, heven, hts, hno⟩ := hno
  obtain ⟨F, hF⟩ : ∃ F, monoSize2 (fillMainBud m T_m T_RM T_cyl T_init T_prep T_split T_paste)
    (p, B) N = F := ⟨_, rfl⟩
  obtain ⟨bud, hbud⟩ : ∃ b, fillBud F cPaste N = b := ⟨_, rfl⟩
  obtain ⟨Pb, hPb⟩ : ∃ P, cPaste * (2 * N + F + 1) = P := ⟨_, rfl⟩
  have hbudX : bud = 400 * (N + F + Pb) + 1000 := by rw [← hbud, ← hPb]; rfl
  rw [hF, hbud] at hhp ⊢
  have hswl : (stageWords Al St.R.words St.emb.vList St.emb.eList St.cylWords).length =
      Al.length + St.R.words.length + St.emb.vList.length + St.emb.eList.length +
        St.cylWords.length := by simp [stageWords]; wr_omega
  rw [hswl] at hsz
  have hvl := SocietyEmbed.vList_length St.emb
  have hel := SocietyEmbed.eList_length St.emb
  obtain ⟨R0, hR0⟩ : ∃ R0, R0 = bud + rem - (2 + 2 * St.cylWords.length) := ⟨_, rfl⟩
  have hfree : Assn.free hp (bud + rem) = (hp ↦ 0) * ((hp + 1 ↦ 0) *
      Assn.free (hp + 2) (2 * St.cylData.enc.length + R0)) := by
    rw [show bud + rem = 1 + (1 + (2 * St.cylData.enc.length + R0)) by
        rw [Stage.cylData_enc]; wr_omega,
      free_cut hp 1 _ (hp + 1) rfl, free_cut (hp + 1) 1 _ (hp + 2) (by wr_omega), free_one, free_one]
  sep_apply hfree
  sep_apply (show Assn.list cyP St.cylWords = Assn.list cyP St.cylData.enc from rfl)
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hts1 : (m p B) ^ (3 * B - 2) ≤ St.cylData.s := hts
  have hts2 : (m p B) ^ (3 * B - 2) ≤ St.cylData.K := hts
  -- the budget of Lemma 10.2 counts the society and the words of the banked cylinder
  have hrlen0 : (St.cylData.restrictWords ((m p B) ^ (3 * B - 2))
      ((m p B) ^ (3 * B - 2))).length ≤ St.cylData.enc.length := by
    rw [CylData.restrictWords_eq _ hts1 hts2, CylData.enc]
    exact encodeCylinder_restrict_length_le St.cylData.T St.cylData.hR St.cylData.arcChoice
      St.cylData.hN St.cylData.P hts1 hts2
  have hrlen : (St.cylData.restrictWords ((m p B) ^ (3 * B - 2))
      ((m p B) ^ (3 * B - 2))).length ≤ St.cylWords.length := by
    rw [← Stage.cylData_enc]; exact hrlen0
  obtain ⟨FA, hFA⟩ : ∃ FA, fillMainBud m T_m T_RM T_cyl T_init T_prep T_split T_paste (p, B)
    (St.S.size + (St.cylData.restrictWords ((m p B) ^ (3 * B - 2))
      ((m p B) ^ (3 * B - 2))).length) = FA := ⟨_, rfl⟩
  have hFAF : FA ≤ F := by
    rw [← hFA, ← hF, monoSize2]
    exact Finset.le_sup (f := fillMainBud m T_m T_RM T_cyl T_init T_prep T_split T_paste (p, B))
      (Finset.mem_range.mpr (by
        show St.S.graph.n + St.S.graph.m + _ < N + 1
        wr_omega))
  have hFAi : ((fillMainBud m T_m T_RM T_cyl T_init T_prep T_split T_paste (p, B)
      (St.S.size + (St.cylData.restrictWords ((m p B) ^ (3 * B - 2))
        ((m p B) ^ (3 * B - 2))).length) : ℕ) : ℤ) = FA := by rw [hFA]
  clear hrlen0 hrlen
  have hcyw : cyP + St.cylData.enc.length < 2 ^ w := hcyP
  have hrw : hp + 2 + 2 * St.cylData.enc.length + R0 < 2 ^ w := by
    rw [Stage.cylData_enc]; wr_omega
  sep_step from (St.cylData, (m p B) ^ (3 * B - 2), (m p B) ^ (3 * B - 2), R0)
  -- the length of the banked cylinder
  obtain ⟨ls', hls'⟩ : ∃ ls', St.cylData.restrictWords ((m p B) ^ (3 * B - 2))
      ((m p B) ^ (3 * B - 2)) = encParts ls' := ⟨_, rfl⟩
  have hrw0 : (St.cylData.restrictWords ((m p B) ^ (3 * B - 2))
      ((m p B) ^ (3 * B - 2))).getD 0 0 = ls'.length := by rw [hls', encParts_getD_zero]
  have hrwL : (St.cylData.restrictWords ((m p B) ^ (3 * B - 2))
      ((m p B) ^ (3 * B - 2))).getD (ls'.length + 1) 0 = (St.cylData.restrictWords
      ((m p B) ^ (3 * B - 2)) ((m p B) ^ (3 * B - 2))).length := by
    rw [hls', encParts_getD_start ls' le_rfl, partStart_length]
  have hrwlen : ls'.length + 2 ≤ (St.cylData.restrictWords ((m p B) ^ (3 * B - 2))
      ((m p B) ^ (3 * B - 2))).length := by
    rw [hls', encParts_length]; wr_omega
  sep_step
  have e := hk2.trans (getElem_of_getD hrw0 (by wr_omega)); subst e
  sep_step
  have e := hcl.trans (getElem_of_getD hrwL (by wr_omega)); subst e
  clear hk2 hcl hrw0 hrwL hrwlen
  -- Lemma 10.2 on the banked cylinder
  obtain ⟨R1, hR1⟩ : ∃ R1, R1 = R0 - FA := ⟨_, rfl⟩
  have hcdl : St.cylData.enc.length = St.cylWords.length := rfl
  sep_apply (show Assn.free (hp + 2 + 2 * St.cylData.enc.length) R0 =
      Assn.free (hp + 2 + 2 * St.cylWords.length)
        (fillMainBud m T_m T_RM T_cyl T_init T_prep T_split T_paste (p, B)
          (St.S.size + (St.cylData.restrictWords ((m p B) ^ (3 * B - 2))
            ((m p B) ^ (3 * B - 2))).length) + R1) by
    rw [hFA, hcdl]; congr 1; wr_omega)
  have hS := St.hS
  have hKpS : ¬ (completeGraph p).HasMinor St.S.graph := St.kpFree hKp
  have hno' : ∃ ht01 : 1 ≤ (m p B) ^ (3 * B - 2), ¬ HasDisjointCrossingPairs St.S
      (St.fillCyl ht0 heven hts).allRadials
      ((St.fillCyl ht0 heven hts).outerAt ⟨(m p B) ^ (3 * B - 2) - 1, by wr_omega⟩) B := ⟨ht0, hno⟩
  have hroot : bankedRootRep m p B St.S (St.fillCyl ht0 heven hts)
      (St.cylData.restrictWords ((m p B) ^ (3 * B - 2)) ((m p B) ^ (3 * B - 2))) :=
    (Stage.encodeBankedCylinder_fillCyl St ht0 heven hts).symm
  have h6 : 6 < 2 ^ w := by wr_omega
  have h6nm : 6 * (St.S.graph.n + St.S.graph.m) + 3 < 2 ^ w := by wr_omega
  have hinw : vr + (St.cylData.restrictWords ((m p B) ^ (3 * B - 2))
      ((m p B) ^ (3 * B - 2))).length < 2 ^ w := by wr_omega
  have hfitF : hp + 2 + 2 * St.cylWords.length +
      fillMainBud m T_m T_RM T_cyl T_init T_prep T_split T_paste (p, B)
        (St.S.size + (St.cylData.restrictWords ((m p B) ^ (3 * B - 2))
          ((m p B) ^ (3 * B - 2))).length) + R1 <
      2 ^ w := by rw [hFA]; wr_omega
  sep_step
  try subst hh2
  sep_step from (⟨p, B, St.S, St.fillCyl ht0 heven hts, St.cylData.restrictWords
    ((m p B) ^ (3 * B - 2)) ((m p B) ^ (3 * B - 2)), R1⟩ : FillMainIdx m)
  clear hfitF hinw hroot hno' hFA
  obtain ⟨Zl, B', hout, hZnd, hZl, hpreP, hans⟩ :=
    St.fillStep hLst ‹IsDeletedRenditionAnswer _ _ _›
  subst hout
  have hdlen : (encodeDeletedRendition Zl B').length = Zl.length + 1 + B'.encode.length := by
    rw [encodeDeletedRendition, encList, List.length_append, List.length_cons]
  sep_apply (show Assn.list outPtr (encodeDeletedRendition Zl B') = (outPtr ↦ Zl.length) *
      (Assn.list (outPtr + 1) Zl * Assn.list (outPtr + 1 + Zl.length) B'.encode) by
    rw [encodeDeletedRendition, encList, List.cons_append, Assn.list_cons, Assn.list_append])
  sep_step
  sep_step
  sep_step
  -- the deletions of Lemma 10.2, moved into `G`
  obtain ⟨KP, hKP⟩ : ∃ k, (St.pasteIdx Zl B' 0).cost cPaste = k := ⟨_, rfl⟩
  have hKPeq : ∀ r, (St.pasteIdx Zl B' r).cost cPaste = KP := fun r => hKP
  have hKPle : KP ≤ Pb := by
    have hlb := St.pasteIdx_labBound_le Zl B' 0 hAnd hAeq
    rw [← hKP, ← hPb, CellPasteIdx.cost]
    apply Nat.mul_le_mul_left
    simp only [Stage.pasteIdx, List.length_map] at hlb ⊢
    wr_omega
  obtain ⟨R2, hR2⟩ : ∃ R2, R2 = R1 - (Zl.length + KP) := ⟨_, rfl⟩
  have hfree2 : Assn.free vf R1 =
      Assn.list vf (List.replicate Zl.length 0) * Assn.free (vf + Zl.length) (KP + R2) := by
    rw [show R1 = Zl.length + (KP + R2) by wr_omega, free_cut vf Zl.length _ (vf + Zl.length) rfl]
    rfl
  sep_apply hfree2
  have hZlt : ∀ x ∈ Zl, x < St.emb.vList.length := fun x hx => by
    rw [SocietyEmbed.vList_length]; exact (hZl x hx).1
  have hrZ : (List.replicate Zl.length 0).length = Zl.length := List.length_replicate
  sep_step from (St.emb.vList, Zl, List.replicate Zl.length 0)
  sep_step
  try subst hhq
  sep_apply (show Assn.free (vf + Zl.length) (KP + R2) = Assn.free (vf + Zl.length)
      ((St.pasteIdx Zl B' R2).cost cPaste + (St.pasteIdx Zl B' R2).rem) by rw [hKPeq]; rfl)
  have hzw : vf + (St.pasteIdx Zl B' R2).Z.length < 2 ^ w := by
    simp only [Stage.pasteIdx, List.length_map]; wr_omega
  have hbw : outPtr + 1 + Zl.length + (St.pasteIdx Zl B' R2).B.encode.length < 2 ^ w := by
    show outPtr + 1 + Zl.length + B'.encode.length < 2 ^ w; wr_omega
  have hpw : vf + Zl.length + (St.pasteIdx Zl B' R2).cost cPaste + (St.pasteIdx Zl B' R2).rem <
      2 ^ w := by
    rw [hKPeq]; show vf + Zl.length + KP + R2 < 2 ^ w; wr_omega
  have hZlen : Zl.length = (St.pasteIdx Zl B' R2).Z.length := by simp [Stage.pasteIdx]
  have hBlen : (encodeDeletedRendition Zl B').length - (1 + Zl.length) =
      (St.pasteIdx Zl B' R2).B.encode.length := by show _ = B'.encode.length; wr_omega
  have hpreP' := hpreP R2
  have hremR2 : (St.pasteIdx Zl B' R2).rem = R2 := rfl
  have hrPw : rP + (St.pasteIdx Zl B' R2).R.words.length < 2 ^ w := hrP
  have hvPw : vP + (St.pasteIdx Zl B' R2).vEmb.length < 2 ^ w := hvP
  have hePw : eP + (St.pasteIdx Zl B' R2).eEmb.length < 2 ^ w := heP
  sep_step from (St.pasteIdx Zl B' R2)
  rw [hKPeq] at *
  obtain ⟨R'', hRw, hsub, hcard, hRoff, hdep, hbr, hχ, hor, hdisj, hkeep⟩ :=
    hans R2 out ‹IsCellPasteAnswer _ _›
  subst hRw
  sep_step
  sep_step
  -- the words of the answer
  try subst hrl
  obtain ⟨R5, hR5⟩ : ∃ R5, R5 = R2 - (1 + Al.length + Zl.length + R''.words.length + rem) :=
    ⟨_, rfl⟩
  have hfree3 : Assn.free vq (St.pasteIdx Zl B' R2).rem = Assn.free vq
      (1 + Al.length + (St.pasteIdx Zl B' R2).Z.length + R''.words.length + rem) *
      Assn.free (vq + (1 + Al.length + (St.pasteIdx Zl B' R2).Z.length + R''.words.length +
        rem)) R5 := by
    show Assn.free vq R2 = _
    rw [← free_cut _ _ _ _ rfl, ← hZlen]; congr 1; wr_omega
  sep_apply hfree3
  have hvqw : vq + 1 + Al.length + (St.pasteIdx Zl B' R2).Z.length + R''.words.length + rem <
      2 ^ w := by rw [← hZlen]; wr_omega
  have hOC : writeOutCost Al (St.pasteIdx Zl B' R2).Z R'' =
      17 * (Al.length + Zl.length + R''.words.length) + 100 := by
    rw [writeOutCost, ← hZlen]
  have hOCi : ((writeOutCost Al (St.pasteIdx Zl B' R2).Z R'' : ℕ) : ℤ) =
      ((17 * (Al.length + Zl.length + R''.words.length) + 100 : ℕ) : ℤ) := by rw [hOC]
  have hfin : (Al ++ (St.pasteIdx Zl B' R2).Z).toFinset =
      St.A ∪ (Zl.map fun z => St.emb.vList.getD z 0).toFinset := by
    rw [List.toFinset_append, hAeq]; rfl
  rw [← hfin] at hsub hcard hRoff
  have hnd : (Al ++ (St.pasteIdx Zl B' R2).Z).Nodup :=
    Stage.nodup_append_moved St hAnd hAeq hZnd hZl
  have hbudE : fillBud (monoSize2 (fillMainBud m T_m T_RM T_cyl T_init T_prep T_split T_paste)
      (p, B) N) cPaste N = bud := by rw [hF, hbud]
  have hOL : (surfaceOutWords (Al ++ (St.pasteIdx Zl B' R2).Z) R'').length =
      1 + Al.length + Zl.length + R''.words.length := by
    simp only [surfaceOutWords, encList, List.length_append, List.length_cons, Stage.pasteIdx,
      List.length_map]
    wr_omega
  have hvb : vq + (1 + Al.length + Zl.length + R''.words.length) ≤ hp + bud := by wr_omega
  have hcr : 200 * St.cylData.enc.length + 300 + FA + (25 * Zl.length + 12) + KP +
      (17 * (Al.length + Zl.length + R''.words.length) + 100) + 300 ≤ bud := by wr_omega
  have hy2 : hp + 2 ≤ vq := by wr_omega
  clear * - hout hnd hsub hcard hRoff hdep hbr hχ hor hdisj hkeep hvb hcr hy2 hFAi hOCi hbudE
    h_12 hOL hvqw hw1 hZlen
  sep_step from (Al, (St.pasteIdx Zl B' R2).Z, R'', rem)
  sep_step
  all_goals wr_omega

end MinorDecomp
