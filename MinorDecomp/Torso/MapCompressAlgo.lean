module

public import MinorDecomp.Torso.MapCompressPassProcs
public import WordRAM.Std.Array
public import WordRAM.Module
import Mathlib.Tactic.Ring

/-!
# Linear-time, linear-size `BaseMap` compression (`MapCompressAlgo`)

This file implements and verifies the full two-pass Word-RAM map-compression algorithm
`mapCompress` and its linkable module `mapCompressMod`, achieving the linear-size bound
`M'.F ≤ 4 * (|P| + 2 * edges.length + 2 * σ + 1)` on arbitrary closed surfaces (orientable or
non-orientable, any Euler genus `2 - χ ≤ σ`) in `O(M.F + b + 1)` deterministic time and
`19 * M.F + 1` scratch words.

## Architecture
1. `mapLoadEnc`: copies the 5 length-`F` arrays (`t0, t1, t2, lab, real`) out of `M.encode`.
2. **Pass 1 (primal contraction):**
   - `mapPass1Setup`: loads `M.encode`, zeroes `dead`, labels face orbits into `faceId`, zeroes
     `vis`, seeds all labeled vertices (`lab ≠ 0`) with fallback flag `0` if none exist, and builds
     a complete primal BFS forest of non-real `t0` edges via `mapBfsForest`.
   - `mapPass1Finish`: runs `mapApplyForest` (`mode = 0`), compacts via `mapCompact`, and remaps
     marked vortex faces via `mapRemapFaces`.
   - `mapPass1`: composes `mapPass1Setup` and `mapPass1Finish`.
3. **Pass 2 (dual deletion):**
   - `mapPass2Setup`: loads `M₁.encode`, zeroes `dead`, labels face orbits into `curFace`, zeroes
     `vis`, seeds all marked vortex faces (`mapSeedVortices`) and all real-edge faces (`real ≠ 0`)
     with fallback flag `0` if none exist, and builds a complete dual BFS forest of non-real `t2`
     edges via `mapBfsForest`.
   - `mapPass2Finish`: runs `mapApplyForest` (`mode = 1`, updating `curFace`), compacts via
     `mapCompact`, and remaps marked vortex faces via `mapRemapFaces`.
   - `mapPass2`: composes `mapPass2Setup` and `mapPass2Finish`.
4. `mapCompress`: allocates `buf1` (`1 + 5 * F`) and `work` (`14 * F`) from a `19 * F + 1`-word
   scratch buffer, executes `mapPass1` into `buf1` and `mapPass2` from `buf1` into `mapOut`,
   returning `M₂.F` and proving all surface invariants, vortex-face invariants, and the Euler
   size bound (`compressed_F_le`).
5. `mapCompressMod`: linkable `Module String` bundling all map-compression procedures (relying on
   `arrayMod` for `copy` and `fill`), with `mapCompressMod_noRand`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Helpers -/

private lemma getD_eq_getElem' {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i]'hi := List.getD_eq_getElem l 0 hi

private lemma getD_ofFn' {n : ℕ} (f : Fin n → ℕ) {i : ℕ} (hi : i < n) :
    (List.ofFn f).getD i 0 = f ⟨i, hi⟩ := by
  rw [getD_eq_getElem' (by simp [hi]), List.getElem_ofFn]

private lemma labCode_injective : Function.Injective labCode := by
  intro a b h
  cases a <;> cases b <;> simp [labCode] at h ⊢
  exact h

private lemma card_vStep_eq_of_iso {M₁ M₂ : Map} (e : Map.Iso M₁ M₂) :
    Nat.card (Quot M₁.vStep) = Nat.card (Quot M₂.vStep) := by
  refine Nat.card_congr
    { toFun := Quot.lift (fun x => Quot.mk M₂.vStep (e.equiv x))
        (fun _ _ h => e.sameVertex_iff.mp (Quot.sound h))
      invFun := Quot.lift (fun y => Quot.mk M₁.vStep (e.equiv.symm y))
        (fun _ _ h => e.sameVertex_iff.mpr (by
          show Quot.mk M₂.vStep (e.equiv (e.equiv.symm _)) = Quot.mk M₂.vStep (e.equiv (e.equiv.symm _))
          rw [e.equiv.apply_symm_apply, e.equiv.apply_symm_apply]; exact Quot.sound h))
      left_inv := fun q => Quot.inductionOn q fun x => by simp
      right_inv := fun q => Quot.inductionOn q fun y => by simp }

private lemma card_fStep_eq_of_iso {M₁ M₂ : Map} (e : Map.Iso M₁ M₂) :
    Nat.card (Quot M₁.fStep) = Nat.card (Quot M₂.fStep) := by
  refine Nat.card_congr
    { toFun := Quot.lift (fun x => Quot.mk M₂.fStep (e.equiv x))
        (fun _ _ h => e.sameFace_iff.mp (Quot.sound h))
      invFun := Quot.lift (fun y => Quot.mk M₁.fStep (e.equiv.symm y))
        (fun _ _ h => e.sameFace_iff.mpr (by
          show Quot.mk M₂.fStep (e.equiv (e.equiv.symm _)) = Quot.mk M₂.fStep (e.equiv (e.equiv.symm _))
          rw [e.equiv.apply_symm_apply, e.equiv.apply_symm_apply]; exact Quot.sound h))
      left_inv := fun q => Quot.inductionOn q fun x => by simp
      right_inv := fun q => Quot.inductionOn q fun y => by simp }

private lemma baseMap_iso_of_liveGeom {F : ℕ} {t0 t1 t2 lab real dead newIdx : List ℕ}
    {M M_out : BaseMap}
    (lg : LiveGeom F t0 t1 t2 real dead M)
    (hlab : ∀ i : Fin M.F, labCode (M.lab i) = lab.getD (lg.equiv i).1.1 0)
    (iso : BaseMap.Iso M M_out)
    (lg' : LiveGeom F t0 t1 t2 real dead M)
    (hidx' : ∀ i : Fin M.F, newIdx.getD (lg'.equiv i).1.1 0 = (iso.equiv i).1)
    (hlab' : ∀ i : Fin M.F, labCode (M.lab i) = lab.getD (lg'.equiv i).1.1 0) :
    ∃ e : BaseMap.Iso M M_out, ∀ i : Fin M.F, (e.equiv i).1 = newIdx.getD (lg.equiv i).1.1 0 := by
  let σ : Equiv.Perm (Fin M.F) := lg.equiv.trans lg'.equiv.symm
  have hσ_eq : ∀ i : Fin M.F, lg'.equiv (σ i) = lg.equiv i := fun i => lg'.equiv.apply_symm_apply _
  have hσ_t0 : ∀ i : Fin M.F, M.t0 (σ i) = σ (M.t0 i) := fun i => by
    apply lg'.equiv.injective; apply Subtype.ext; apply Fin.ext
    rw [lg'.map_t0, hσ_eq, hσ_eq, lg.map_t0]
  have hσ_t1 : ∀ i : Fin M.F, M.t1 (σ i) = σ (M.t1 i) := fun i => by
    apply lg'.equiv.injective; apply Subtype.ext; apply Fin.ext
    rw [lg'.map_t1, hσ_eq, hσ_eq, lg.map_t1]
  have hσ_t2 : ∀ i : Fin M.F, M.t2 (σ i) = σ (M.t2 i) := fun i => by
    apply lg'.equiv.injective; apply Subtype.ext; apply Fin.ext
    rw [lg'.map_t2, hσ_eq, hσ_eq, lg.map_t2]
  have hσ_lab : ∀ i : Fin M.F, M.lab (σ i) = M.lab i := fun i =>
    labCode_injective ((hlab' (σ i)).trans (by rw [hσ_eq, ← hlab i]))
  have hσ_real : ∀ i : Fin M.F, M.real (σ i) = M.real i := fun i => by
    have h1 := lg'.map_real (σ i)
    rw [hσ_eq, ← lg.map_real i] at h1
    cases hA : M.real (σ i) <;> cases hB : M.real i <;> simp [hA, hB] at h1 ⊢
  refine ⟨⟨⟨σ.trans iso.equiv,
    fun i => by simp [← hσ_t0, iso.map_t0],
    fun i => by simp [← hσ_t1, iso.map_t1],
    fun i => by simp [← hσ_t2, iso.map_t2]⟩,
    fun i => by simp [iso.map_lab, hσ_lab],
    fun i => by simp [iso.map_real, hσ_real]⟩, fun i => ?_⟩
  change (iso.equiv (σ i)).1 = _
  rw [← hidx' (σ i), hσ_eq]

private lemma list_split_baseMap_encode (pIn : ℕ) (M : BaseMap) :
    Assn.list pIn M.encode =
      (pIn ↦ M.F) *
      Assn.list (pIn + 1) (List.ofFn fun j : Fin M.F => (M.t0 j : ℕ)) *
      Assn.list (pIn + 1 + M.F) (List.ofFn fun j : Fin M.F => (M.t1 j : ℕ)) *
      Assn.list (pIn + 1 + M.F + M.F) (List.ofFn fun j : Fin M.F => (M.t2 j : ℕ)) *
      Assn.list (pIn + 1 + M.F + M.F + M.F) (List.ofFn fun j : Fin M.F => labCode (M.lab j)) *
      Assn.list (pIn + 1 + M.F + M.F + M.F + M.F) (List.ofFn fun j : Fin M.F => (M.real j).toNat) := by
  let t0 := List.ofFn fun j : Fin M.F => (M.t0 j : ℕ)
  let t1 := List.ofFn fun j : Fin M.F => (M.t1 j : ℕ)
  let t2 := List.ofFn fun j : Fin M.F => (M.t2 j : ℕ)
  let lb := List.ofFn fun j : Fin M.F => labCode (M.lab j)
  let rl := List.ofFn fun j : Fin M.F => (M.real j).toNat
  change Assn.list pIn ((((M.F :: t0) ++ t1) ++ t2) ++ lb ++ rl) = _
  rw [Assn.list_append, Assn.list_append, Assn.list_append, Assn.list_append, Assn.list_cons]
  simp only [List.length_append, List.length_cons, List.length_ofFn, t0, t1, t2, lb, Nat.add_assoc]
  ac_rfl

/-- Iterated `+ F` layout of 14 length-`F` arrays starting at `p`, matching `p1 := p0 + F; ...`. -/
def work14Assn (p F : ℕ) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : List ℕ) : Assn :=
  Assn.list p a0 *
  Assn.list (p + F) a1 *
  Assn.list (p + F + F) a2 *
  Assn.list (p + F + F + F) a3 *
  Assn.list (p + F + F + F + F) a4 *
  Assn.list (p + F + F + F + F + F) a5 *
  Assn.list (p + F + F + F + F + F + F) a6 *
  Assn.list (p + F + F + F + F + F + F + F) a7 *
  Assn.list (p + F + F + F + F + F + F + F + F) a8 *
  Assn.list (p + F + F + F + F + F + F + F + F + F) a9 *
  Assn.list (p + F + F + F + F + F + F + F + F + F + F) a10 *
  Assn.list (p + F + F + F + F + F + F + F + F + F + F + F) a11 *
  Assn.list (p + F + F + F + F + F + F + F + F + F + F + F + F) a12 *
  Assn.list (p + F + F + F + F + F + F + F + F + F + F + F + F + F) a13

private def wSlice (l : List ℕ) (k F : ℕ) : List ℕ := (l.drop (k * F)).take F

private lemma wSlice_len {l : List ℕ} {k F : ℕ} (hlen : l.length = 14 * F) (hk : k < 14) :
    (wSlice l k F).length = F := by
  simp only [wSlice, List.length_take, List.length_drop, hlen]
  have hle : k * F + F ≤ 14 * F := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right F hk
  omega

private lemma block_le_work14 (p F : ℕ) :
    Assn.block p (14 * F) ≤
      ⨆ l : List ℕ, ⌜l.length = 14 * F⌝ *
      work14Assn p F (wSlice l 0 F) (wSlice l 1 F) (wSlice l 2 F) (wSlice l 3 F)
        (wSlice l 4 F) (wSlice l 5 F) (wSlice l 6 F) (wSlice l 7 F) (wSlice l 8 F)
        (wSlice l 9 F) (wSlice l 10 F) (wSlice l 11 F) (wSlice l 12 F) (wSlice l 13 F) := by
  refine Assn.block_le_iff.mpr fun l hlen => ?_
  have hsl : ∀ k < 14, (wSlice l k F).length = F := fun k hk => wSlice_len hlen hk
  have hcat : l = wSlice l 0 F ++ (wSlice l 1 F ++ (wSlice l 2 F ++ (wSlice l 3 F ++
      (wSlice l 4 F ++ (wSlice l 5 F ++ (wSlice l 6 F ++ (wSlice l 7 F ++ (wSlice l 8 F ++
      (wSlice l 9 F ++ (wSlice l 10 F ++ (wSlice l 11 F ++ (wSlice l 12 F ++ wSlice l 13 F)))))))))))) := by
    have hstep : ∀ k, l.drop (k * F) = wSlice l k F ++ l.drop ((k + 1) * F) := fun k => by
      dsimp only [wSlice]
      rw [show (k + 1) * F = k * F + F by ring, ← List.drop_drop, List.take_append_drop]
    have h14 : l.drop (14 * F) = [] := List.drop_eq_nil_of_le (by omega)
    have h0 : l = l.drop (0 * F) := by simp
    conv_lhs =>
      rw [h0, hstep 0, hstep 1, hstep 2, hstep 3, hstep 4, hstep 5, hstep 6,
        hstep 7, hstep 8, hstep 9, hstep 10, hstep 11, hstep 12, hstep 13, h14, List.append_nil]
  have hmul : Assn.list p l =
      work14Assn p F (wSlice l 0 F) (wSlice l 1 F) (wSlice l 2 F) (wSlice l 3 F)
        (wSlice l 4 F) (wSlice l 5 F) (wSlice l 6 F) (wSlice l 7 F) (wSlice l 8 F)
        (wSlice l 9 F) (wSlice l 10 F) (wSlice l 11 F) (wSlice l 12 F) (wSlice l 13 F) := by
    conv_lhs => rw [hcat]
    unfold work14Assn
    simp only [Assn.list_append, hsl 0 (by omega), hsl 1 (by omega), hsl 2 (by omega),
      hsl 3 (by omega), hsl 4 (by omega), hsl 5 (by omega), hsl 6 (by omega),
      hsl 7 (by omega), hsl 8 (by omega), hsl 9 (by omega), hsl 10 (by omega),
      hsl 11 (by omega), hsl 12 (by omega)]
    ac_rfl
  rw [hmul]
  refine Assn.le_iSup_of l ?_
  rw [Assn.pure_of_holds hlen, one_mul]

private lemma load5_fits {pIn F B : ℕ} (h : pIn + (1 + 5 * F) < B) :
    pIn + 1 < B ∧ pIn + 1 + F < B ∧ pIn + 1 + F + F < B ∧
    pIn + 1 + F + F + F < B ∧ pIn + 1 + F + F + F + F < B := by omega

private lemma work14_fits {pW F B : ℕ} (h : pW + 14 * F < B) (h4 : 4 < B) :
    1 < B ∧ F < B ∧ 0 < B ∧
    pW + F < B ∧
    pW + F + F < B ∧
    pW + F + F + F < B ∧
    pW + F + F + F + F < B ∧
    pW + F + F + F + F + F < B ∧
    pW + F + F + F + F + F + F < B ∧
    pW + F + F + F + F + F + F + F < B ∧
    pW + F + F + F + F + F + F + F + F < B ∧
    pW + F + F + F + F + F + F + F + F + F < B ∧
    pW + F + F + F + F + F + F + F + F + F + F < B ∧
    pW + F + F + F + F + F + F + F + F + F + F + F < B ∧
    pW + F + F + F + F + F + F + F + F + F + F + F + F < B ∧
    pW + F + F + F + F + F + F + F + F + F + F + F + F + F < B := by omega

private lemma work14_le_block {p F : ℕ}
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : List ℕ}
    (h0 : a0.length = F) (h1 : a1.length = F) (h2 : a2.length = F) (h3 : a3.length = F)
    (h4 : a4.length = F) (h5 : a5.length = F) (h6 : a6.length = F) (h7 : a7.length = F)
    (h8 : a8.length = F) (h9 : a9.length = F) (h10 : a10.length = F) (h11 : a11.length = F)
    (h12 : a12.length = F) (h13 : a13.length = F) :
    work14Assn p F a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 ≤
    Assn.block p (14 * F) := by
  have heq : work14Assn p F a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =
      Assn.list p (a0 ++ (a1 ++ (a2 ++ (a3 ++ (a4 ++ (a5 ++ (a6 ++
        (a7 ++ (a8 ++ (a9 ++ (a10 ++ (a11 ++ (a12 ++ a13))))))))))))) := by
    unfold work14Assn
    simp only [Assn.list_append, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    ac_rfl
  rw [heq]
  apply Assn.list_le_block
  simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]; ring

private lemma work14_unfold (p F : ℕ) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : List ℕ) :
    work14Assn p F a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =
    Assn.list p a0 *
    Assn.list (p + F) a1 *
    Assn.list (p + F + F) a2 *
    Assn.list (p + F + F + F) a3 *
    Assn.list (p + F + F + F + F) a4 *
    Assn.list (p + F + F + F + F + F) a5 *
    Assn.list (p + F + F + F + F + F + F) a6 *
    Assn.list (p + F + F + F + F + F + F + F) a7 *
    Assn.list (p + F + F + F + F + F + F + F + F) a8 *
    Assn.list (p + F + F + F + F + F + F + F + F + F) a9 *
    Assn.list (p + F + F + F + F + F + F + F + F + F + F) a10 *
    Assn.list (p + F + F + F + F + F + F + F + F + F + F + F) a11 *
    Assn.list (p + F + F + F + F + F + F + F + F + F + F + F + F) a12 *
    Assn.list (p + F + F + F + F + F + F + F + F + F + F + F + F + F) a13 := rfl

/-! ## 1. `mapLoadEnc` -/

/-- Copy the five length-`F` arrays `(t0, t1, t2, lab, real)` out of `M.encode` at `mapIn`. -/
wram_def mapLoadEnc (copyP : ℕ) (F, mapIn, t0, t1, t2, lab, real) {
  cur := mapIn + 1
  tmp := copyP(cur, t0, F)
  cur := cur + F
  tmp := copyP(cur, t1, F)
  cur := cur + F
  tmp := copyP(cur, t2, F)
  cur := cur + F
  tmp := copyP(cur, lab, F)
  cur := cur + F
  tmp := copyP(cur, real, F)
  return 0
}

/-- Input bundle for `mapLoadEnc`. -/
structure MapLoadInput where
  M : BaseMap
  t0_0 : List ℕ
  t1_0 : List ℕ
  t2_0 : List ℕ
  lab0 : List ℕ
  real0 : List ℕ

/-- Specification for `mapLoadEnc`. -/
def mapLoadEncSpec (w : ℕ) : Spec MapLoadInput where
  pre := fun s args => ⨆ (pIn : ℕ) (p0 : ℕ) (p1 : ℕ) (p2 : ℕ) (pL : ℕ) (pR : ℕ),
    ⌜args = [s.M.F, pIn, p0, p1, p2, pL, pR] ∧
      s.t0_0.length = s.M.F ∧ s.t1_0.length = s.M.F ∧ s.t2_0.length = s.M.F ∧
      s.lab0.length = s.M.F ∧ s.real0.length = s.M.F ∧
      pIn + (1 + 5 * s.M.F) < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list pIn s.M.encode *
    Assn.list p0 s.t0_0 * Assn.list p1 s.t1_0 * Assn.list p2 s.t2_0 *
    Assn.list pL s.lab0 * Assn.list pR s.real0
  post := fun s args r => ⨆ (pIn : ℕ) (p0 : ℕ) (p1 : ℕ) (p2 : ℕ) (pL : ℕ) (pR : ℕ),
    ⌜args = [s.M.F, pIn, p0, p1, p2, pL, pR] ∧ r = 0⌝ *
    Assn.list pIn s.M.encode *
    Assn.list p0 (List.ofFn fun j : Fin s.M.F => (s.M.t0 j : ℕ)) *
    Assn.list p1 (List.ofFn fun j : Fin s.M.F => (s.M.t1 j : ℕ)) *
    Assn.list p2 (List.ofFn fun j : Fin s.M.F => (s.M.t2 j : ℕ)) *
    Assn.list pL (List.ofFn fun j : Fin s.M.F => labCode (s.M.lab j)) *
    Assn.list pR (List.ofFn fun j : Fin s.M.F => (s.M.real j).toNat)

set_option maxHeartbeats 400000 in
theorem mapLoadEnc_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (mapLoadEnc copyP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f ((mapLoadEncSpec w).withCost fun s _ => 100 * s.M.F + 150) := by
  sep_enter s with h0 h1 h2 hl hr hfit hw
  obtain ⟨hfit1, hfit2, hfit3, hfit4, hfit5⟩ := load5_fits hfit
  sep_apply list_split_baseMap_encode pIn s.M
  set a0 := List.ofFn fun j : Fin s.M.F => (s.M.t0 j : ℕ)
  set a1 := List.ofFn fun j : Fin s.M.F => (s.M.t1 j : ℕ)
  set a2 := List.ofFn fun j : Fin s.M.F => (s.M.t2 j : ℕ)
  set al := List.ofFn fun j : Fin s.M.F => labCode (s.M.lab j)
  set ar := List.ofFn fun j : Fin s.M.F => (s.M.real j).toNat
  have ha0 : a0.length = s.M.F := by simp [a0]
  have ha1 : a1.length = s.M.F := by simp [a1]
  have ha2 : a2.length = s.M.F := by simp [a2]
  have hal : al.length = s.M.F := by simp [al]
  have har : ar.length = s.M.F := by simp [ar]
  sep_step -- cur := mapIn + 1
  sep_step from (a0, s.t0_0)
  sep_step with hc1; subst hc1 -- cur := cur + F
  sep_step from (a1, s.t1_0)
  sep_step with hc2; subst hc2 -- cur := cur + F
  sep_step from (a2, s.t2_0)
  sep_step with hc3; subst hc3 -- cur := cur + F
  sep_step from (al, s.lab0)
  sep_step with hc4; subst hc4 -- cur := cur + F
  sep_step from (ar, s.real0)
  sep_apply (list_split_baseMap_encode pIn s.M).symm
  sep_run

/-! ## 2. Pure mathematical bridge theorems for Pass 1 & Pass 2 -/

private lemma baseMap_arr_facts {M : BaseMap} (hM : M.IsValid) :
    let t0 := List.ofFn fun i : Fin M.F => (M.t0 i : ℕ)
    let t1 := List.ofFn fun i : Fin M.F => (M.t1 i : ℕ)
    let t2 := List.ofFn fun i : Fin M.F => (M.t2 i : ℕ)
    (∀ i < M.F, t0.getD i 0 < M.F ∧ t1.getD i 0 < M.F ∧ t2.getD i 0 < M.F) ∧
    (∀ i < M.F, t0.getD (t0.getD i 0) 0 = i ∧ t1.getD (t1.getD i 0) 0 = i ∧
      t2.getD (t2.getD i 0) 0 = i) := by
  intro t0 t1 t2
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · simp only [t0, t1, t2, getD_ofFn' _ hi]
    exact ⟨(M.t0 ⟨i, hi⟩).2, (M.t1 ⟨i, hi⟩).2, (M.t2 ⟨i, hi⟩).2⟩
  · simp only [t0, t1, t2, getD_ofFn' _ hi, getD_ofFn' _ (M.t0 ⟨i, hi⟩).2,
      getD_ofFn' _ (M.t1 ⟨i, hi⟩).2, getD_ofFn' _ (M.t2 ⟨i, hi⟩).2]
    have hinv := hM.1.1.2.1 ⟨i, hi⟩
    exact ⟨congrArg Fin.val hinv.1, congrArg Fin.val hinv.2.1, congrArg Fin.val hinv.2.2⟩

private lemma floodQueueGood_zero' {F : ℕ} {q : List ℕ} (hq : q.length = F) :
    FloodQueueGood F (List.replicate F 0) q 0 := by
  refine ⟨by simp, hq, Nat.zero_le F, by simp, fun i hi => by omega, fun x hx => ?_⟩
  rw [getD_eq_getElem' (by simp [hx])]; simp

private lemma replicate_zero_getD (F i : ℕ) : (List.replicate F 0).getD i 0 = 0 := by
  by_cases hi : i < F
  · rw [getD_eq_getElem' (by simp [hi])]; simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]

private lemma pass1_seed_facts {M : BaseMap} (hM : M.IsValid)
    {vis q : List ℕ} {tl : ℕ}
    (hgood : FloodQueueGood M.F vis q tl)
    (_hcl : ∀ i < M.F, vis.getD i 0 ≠ 0 →
      vis.getD ((List.ofFn fun j : Fin M.F => (M.t1 j : ℕ)).getD i 0) 0 ≠ 0 ∧
      vis.getD ((List.ofFn fun j : Fin M.F => (M.t2 j : ℕ)).getD i 0) 0 ≠ 0)
    (hdone : ∀ i < M.F, (List.ofFn fun j : Fin M.F => labCode (M.lab j)).getD i 0 ≠ 0 → vis.getD i 0 ≠ 0)
    (honly : ∀ a : Fin M.F, vis.getD a.1 0 ≠ 0 →
      (List.replicate M.F 0).getD a.1 0 ≠ 0 ∨
      ∃ w : Fin M.F, (List.ofFn fun j : Fin M.F => labCode (M.lab j)).getD w.1 0 ≠ 0 ∧
        SameOrb M.F (List.ofFn fun j : Fin M.F => (M.t1 j : ℕ))
          (List.ofFn fun j : Fin M.F => (M.t2 j : ℕ)) w a) :
    (∀ z : Fin M.F, M.lab z ≠ none → vis.getD z.1 0 ≠ 0) ∧
    (0 < tl → ∀ z : Fin M.F, vis.getD z.1 0 ≠ 0 → M.lab z ≠ none) ∧
    (tl = 0 → ∀ z : Fin M.F, M.lab z = none) := by
  have hlab_ne : ∀ z : Fin M.F, M.lab z ≠ none ↔
      (List.ofFn fun j : Fin M.F => labCode (M.lab j)).getD z.1 0 ≠ 0 := fun z => by
    rw [getD_ofFn' _ z.2]; cases M.lab z <;> simp [labCode]
  have h1 : ∀ z : Fin M.F, M.lab z ≠ none → vis.getD z.1 0 ≠ 0 :=
    fun z hz => hdone z.1 z.2 ((hlab_ne z).mp hz)
  refine ⟨h1, ?_, ?_⟩
  · intro _ z hvz
    rcases honly z hvz with h0 | ⟨w, hw_lab, horb⟩
    · exact absurd (replicate_zero_getD M.F z.1) h0
    · have hsv : M.SameVertex w z := (sameOrb_vertex_iff M.toMap w z).mp horb
      rw [← hM.lab_eq_of_sameVertex hsv]
      exact (hlab_ne w).mpr hw_lab
  · intro htl0 z
    by_contra hne
    have hvz := h1 z hne
    have hmem := (hgood.2.2.2.2.2 z.1 z.2).mp hvz
    rw [htl0] at hmem; simp at hmem

/-- Completed Pass-1 BFS forest facts: proves `tl' = M.F` (by `primal_forest_complete`) and
extracts `ForestData` plus the seed hypotheses required by `pass1_forest_ind`. -/
private theorem pass1_bfs_complete {M : BaseMap} (hM : M.IsValid)
    {vis0 val0 q0 eList0 orbLo0 orbHi0 vis val q eList orbLo orbHi : List ℕ} {tl0 eCnt : ℕ}
    (htl0_pos : 0 < tl0)
    (hseed_cl : ∀ i < M.F, vis0.getD i 0 ≠ 0 →
      vis0.getD ((List.ofFn fun j : Fin M.F => (M.t1 j : ℕ)).getD i 0) 0 ≠ 0 ∧
      vis0.getD ((List.ofFn fun j : Fin M.F => (M.t2 j : ℕ)).getD i 0) 0 ≠ 0)
    (hseed_good : FloodQueueGood M.F vis0 q0 tl0)
    (hseed_lab : ∀ z : Fin M.F, M.lab z ≠ none → vis0.getD z.1 0 ≠ 0)
    (hseed_kind :
      (∀ z : Fin M.F, vis0.getD z.1 0 ≠ 0 → M.lab z ≠ none) ∨
      (∀ a b : Fin M.F, vis0.getD a.1 0 ≠ 0 → vis0.getD b.1 0 ≠ 0 → M.SameVertex a b))
    (hbfs : ∃ tl', BfsForestInv
      ⟨M.F,
        List.ofFn fun j : Fin M.F => (M.t1 j : ℕ),
        List.ofFn fun j : Fin M.F => (M.t2 j : ℕ),
        List.ofFn fun j : Fin M.F => (M.t0 j : ℕ),
        List.ofFn fun j : Fin M.F => (M.real j).toNat,
        vis0, val0, q0, tl0, eList0, orbLo0, orbHi0⟩
      vis val q eList orbLo orbHi tl' tl' eCnt)
    (hstep : ∀ i < M.F, vis.getD i 0 ≠ 0 →
      (List.ofFn fun j : Fin M.F => (M.real j).toNat).getD i 0 = 0 →
      vis.getD ((List.ofFn fun j : Fin M.F => (M.t0 j : ℕ)).getD i 0) 0 ≠ 0) :
    let t0 := List.ofFn fun j : Fin M.F => (M.t0 j : ℕ)
    let t1 := List.ofFn fun j : Fin M.F => (M.t1 j : ℕ)
    let t2 := List.ofFn fun j : Fin M.F => (M.t2 j : ℕ)
    let real := List.ofFn fun j : Fin M.F => (M.real j).toNat
    ForestData M.F t1 t2 t0 real tl0 q eList orbLo orbHi eCnt ∧
    (∀ a b : Fin M.F, M.SameVertex a b → (a.1 ∈ q.take tl0 ↔ b.1 ∈ q.take tl0)) ∧
    (∀ z : Fin M.F, M.lab z ≠ none → z.1 ∈ q.take tl0) ∧
    ((∀ z : Fin M.F, z.1 ∈ q.take tl0 → M.lab z ≠ none) ∨
      (∀ a b : Fin M.F, a.1 ∈ q.take tl0 → b.1 ∈ q.take tl0 → M.SameVertex a b)) := by
  intro t0 t1 t2 real
  obtain ⟨tl', hinv⟩ := hbfs
  have hgood := hinv.good
  have htl_le : tl' ≤ M.F := hgood.2.2.1
  have htl_pos : 0 < tl' := lt_of_lt_of_le htl0_pos hinv.tl_ge
  let visB : Fin M.F → Bool := fun z => decide (vis.getD z.1 0 ≠ 0)
  have hne : ∃ z : Fin M.F, visB z = true := by
    have h0_lt := hgood.2.2.2.2.1 0 htl_pos
    have hmem : q.getD 0 0 ∈ q.take tl' := by
      rw [getD_eq_getElem' (by rw [hgood.2.1]; omega)]
      have hidx : 0 < (q.take tl').length := by simp [hgood.2.1]; omega
      have := List.getElem_mem hidx
      rwa [List.getElem_take] at this
    exact ⟨⟨q.getD 0 0, h0_lt⟩, decide_eq_true ((hgood.2.2.2.2.2 _ h0_lt).mpr hmem)⟩
  have hinvB : ∀ a b : Fin M.F, M.SameVertex a b → visB a = visB b := by
    intro a b hab
    have hcl_step : ∀ u v : Fin M.F, M.vStep u v → visB u = visB v := by
      rintro u _ (rfl | rfl)
      · cases hu : visB u
        · cases h1 : visB (M.t1 u)
          · rfl
          · have h1' : vis.getD (M.t1 u).1 0 ≠ 0 := of_decide_eq_true h1
            have h2 := (hinv.closed (M.t1 u).1 (M.t1 u).2 h1').1
            simp only [getD_ofFn' _ (M.t1 u).2, hM.1.1.2.1 u] at h2
            have : visB u = true := decide_eq_true h2; rw [this] at hu; cases hu
        · have hu' : vis.getD u.1 0 ≠ 0 := of_decide_eq_true hu
          have h1 := (hinv.closed u.1 u.2 hu').1
          simp only [getD_ofFn' _ u.2] at h1
          exact (decide_eq_true h1).symm
      · cases hu : visB u
        · cases h2 : visB (M.t2 u)
          · rfl
          · have h2' : vis.getD (M.t2 u).1 0 ≠ 0 := of_decide_eq_true h2
            have h3 := (hinv.closed (M.t2 u).1 (M.t2 u).2 h2').2
            simp only [getD_ofFn' _ (M.t2 u).2, hM.1.1.2.1 u] at h3
            have : visB u = true := decide_eq_true h3; rw [this] at hu; cases hu
        · have hu' : vis.getD u.1 0 ≠ 0 := of_decide_eq_true hu
          have h2 := (hinv.closed u.1 u.2 hu').2
          simp only [getD_ofFn' _ u.2] at h2
          exact (decide_eq_true h2).symm
    exact eqvGen_cls_eq visB hcl_step (Quot.eq.mp hab)
  have hq0_iff : ∀ z : Fin M.F, z.1 ∈ q.take tl0 ↔ vis0.getD z.1 0 ≠ 0 := fun z => by
    rw [hinv.q_pref, ← hseed_good.2.2.2.2.2 z.1 z.2]
  have hlabB : ∀ z : Fin M.F, M.lab z ≠ none → visB z = true := by
    intro z hlab
    have hmem0 : z.1 ∈ q.take tl0 := (hq0_iff z).mpr (hseed_lab z hlab)
    have hmem : z.1 ∈ q.take tl' := by
      have h1 : q.take tl0 = (q.take tl').take tl0 := by
        rw [List.take_take, Nat.min_eq_left hinv.tl_ge]
      rw [h1] at hmem0
      exact List.mem_of_mem_take hmem0
    exact decide_eq_true ((hgood.2.2.2.2.2 z.1 z.2).mpr hmem)
  have hstepB : ∀ z : Fin M.F, M.real z = false → visB z = true → visB (M.t0 z) = true := by
    intro z hrz hvz
    have hvz' : vis.getD z.1 0 ≠ 0 := of_decide_eq_true hvz
    have hrz' : real.getD z.1 0 = 0 := by rw [getD_ofFn' _ z.2, hrz]; rfl
    have h0 := hstep z.1 z.2 hvz' hrz'
    simp only [getD_ofFn' _ z.2] at h0
    exact decide_eq_true h0
  have hallB : ∀ z : Fin M.F, visB z = true :=
    primal_forest_complete hM hne hinvB hlabB hstepB
  have htl_eq : tl' = M.F := by
    by_contra hneF
    have hltF : tl' < M.F := by omega
    have hcard_le : (q.take tl').toFinset.card ≤ tl' :=
      (List.toFinset_card_le _).trans (by simp [hgood.2.1])
    have hsub : Finset.range M.F ⊆ (q.take tl').toFinset := by
      intro z hz
      have hz' : z < M.F := Finset.mem_range.mp hz
      exact List.mem_toFinset.mpr ((hgood.2.2.2.2.2 z hz').mp (of_decide_eq_true (hallB ⟨z, hz'⟩)))
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    omega
  subst htl_eq
  have hfd : ForestData M.F t1 t2 t0 real tl0 q eList orbLo orbHi eCnt :=
    bfsForestInv_to_forestData hinv htl0_pos
  have hseed_closed : ∀ a b : Fin M.F, M.SameVertex a b → (a.1 ∈ q.take tl0 ↔ b.1 ∈ q.take tl0) := by
    intro a b hab
    rw [hq0_iff a, hq0_iff b]
    let vis0B : Fin M.F → Bool := fun z => decide (vis0.getD z.1 0 ≠ 0)
    have hcl0_step : ∀ u v : Fin M.F, M.vStep u v → vis0B u = vis0B v := by
      rintro u _ (rfl | rfl)
      · cases hu : vis0B u
        · cases h1 : vis0B (M.t1 u)
          · rfl
          · have h1' : vis0.getD (M.t1 u).1 0 ≠ 0 := of_decide_eq_true h1
            have h2 := (hseed_cl (M.t1 u).1 (M.t1 u).2 h1').1
            simp only [getD_ofFn' _ (M.t1 u).2, hM.1.1.2.1 u] at h2
            have : vis0B u = true := decide_eq_true h2; rw [this] at hu; cases hu
        · have hu' : vis0.getD u.1 0 ≠ 0 := of_decide_eq_true hu
          have h1 := (hseed_cl u.1 u.2 hu').1
          simp only [getD_ofFn' _ u.2] at h1
          exact (decide_eq_true h1).symm
      · cases hu : vis0B u
        · cases h2 : vis0B (M.t2 u)
          · rfl
          · have h2' : vis0.getD (M.t2 u).1 0 ≠ 0 := of_decide_eq_true h2
            have h3 := (hseed_cl (M.t2 u).1 (M.t2 u).2 h2').2
            simp only [getD_ofFn' _ (M.t2 u).2, hM.1.1.2.1 u] at h3
            have : vis0B u = true := decide_eq_true h3; rw [this] at hu; cases hu
        · have hu' : vis0.getD u.1 0 ≠ 0 := of_decide_eq_true hu
          have h2 := (hseed_cl u.1 u.2 hu').2
          simp only [getD_ofFn' _ u.2] at h2
          exact (decide_eq_true h2).symm
    have heq := eqvGen_cls_eq vis0B hcl0_step (Quot.eq.mp hab)
    constructor <;> intro h
    · exact of_decide_eq_true (heq.symm.trans (decide_eq_true h))
    · exact of_decide_eq_true (heq.trans (decide_eq_true h))
  refine ⟨hfd, hseed_closed, fun z hz => (hq0_iff z).mpr (hseed_lab z hz), ?_⟩
  rcases hseed_kind with hA | hB
  · exact Or.inl fun z hz => hA z ((hq0_iff z).mp hz)
  · exact Or.inr fun a b ha hb => hB a b ((hq0_iff a).mp ha) ((hq0_iff b).mp hb)

/-- Preconditions for `mapApplyForest` in Pass 1 (derived from `pass1_forest_ind`). -/
private theorem pass1_apply_pre {M : BaseMap} (hM : M.IsValid) {tl0 eCnt : ℕ}
    {q eList orbLo orbHi : List ℕ}
    (hf : ForestData M.F
      (List.ofFn fun j : Fin M.F => (M.t1 j : ℕ))
      (List.ofFn fun j : Fin M.F => (M.t2 j : ℕ))
      (List.ofFn fun j : Fin M.F => (M.t0 j : ℕ))
      (List.ofFn fun j : Fin M.F => (M.real j).toNat)
      tl0 q eList orbLo orbHi eCnt)
    (hseed_closed : ∀ a b : Fin M.F, M.SameVertex a b → (a.1 ∈ q.take tl0 ↔ b.1 ∈ q.take tl0))
    (hseed_lab : ∀ z : Fin M.F, M.lab z ≠ none → z.1 ∈ q.take tl0)
    (hseed_kind :
      (∀ z : Fin M.F, z.1 ∈ q.take tl0 → M.lab z ≠ none) ∨
      (∀ a b : Fin M.F, a.1 ∈ q.take tl0 → b.1 ∈ q.take tl0 → M.SameVertex a b)) :
    let t0 := List.ofFn fun j : Fin M.F => (M.t0 j : ℕ)
    let t1 := List.ofFn fun j : Fin M.F => (M.t1 j : ℕ)
    let t2 := List.ofFn fun j : Fin M.F => (M.t2 j : ℕ)
    let lab := List.ofFn fun j : Fin M.F => labCode (M.lab j)
    let real := List.ofFn fun j : Fin M.F => (M.real j).toNat
    let dead0 := List.replicate M.F 0
    ∀ k < eCnt,
      let st := applyForestState t0 t1 t2 dead0 lab q eList orbLo orbHi 0 M.F k
      4 < st.2.2.2 →
        eList.getD k 0 < M.F ∧ st.2.2.1.length = M.F ∧
        (∀ i < M.F, st.1.getD i 0 < M.F) ∧
        ∃ (Mk : BaseMap) (xk : Fin Mk.F) (lg : LiveGeom M.F t0 st.1 t2 real st.2.1 Mk),
          Mk.IsClosed ∧ eList.getD k 0 = (lg.equiv xk).1.1 := by
  intro t0 t1 t2 lab real dead0 k hk st hal
  have hlo_eq : forestPrefix tl0 orbHi k = orbLo.getD k 0 := forestPrefix_eq_lo hf hk
  have hlo_lt_hi : orbLo.getD k 0 < orbHi.getD k 0 := (hf.slice_bounds k hk).1
  have hhi_le : orbHi.getD k 0 ≤ M.F := (hf.slice_bounds k hk).2
  have hzx_in_prev : eList.getD k 0 ∈ q.take (orbLo.getD k 0) := hf.edge_in_prev k hk
  have hzx_lt : eList.getD k 0 < M.F := by
    obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hzx_in_prev
    simp only [List.length_take, hf.q_len] at hidx
    rw [List.getElem_take] at heq
    rw [← heq, ← getD_eq_getElem' (by rw [hf.q_len]; omega)]
    exact hf.q_lt idx (by omega)
  have hzy_lt : t0.getD (eList.getD k 0) 0 < M.F := by
    simp only [t0, getD_ofFn' _ hzx_lt]; exact (M.t0 ⟨eList.getD k 0, hzx_lt⟩).2
  have hzy_in_slice : t0.getD (eList.getD k 0) 0 ∈
      (q.drop (orbLo.getD k 0)).take (orbHi.getD k 0 - orbLo.getD k 0) :=
    (hf.slice_is_orb k hk ⟨t0.getD (eList.getD k 0) 0, hzy_lt⟩ hzy_lt).mpr (Relation.EqvGen.refl _)
  have hzy_not_prev : t0.getD (eList.getD k 0) 0 ∉ q.take (orbLo.getD k 0) := fun hm =>
    q_disjoint_prefix_slice hf.q_nodup hlo_lt_hi.le (by rw [hf.q_len]; omega) hm hzy_in_slice
  obtain ⟨Mk, lg, hMk, _, _, _, _, _, ht1_lt, hval_len, _, hdead_out, _, _, _, _, _, _⟩ :=
    pass1_forest_ind hM hf hseed_closed (fun z hz => by_contra fun hne => hz (hseed_lab z hne)) hseed_kind (Nat.le_of_lt hk)
  have hzy_alive : st.2.1.getD (t0.getD (eList.getD k 0) 0) 0 = 0 :=
    hdead_out ⟨t0.getD (eList.getD k 0) 0, hzy_lt⟩ (hlo_eq.symm ▸ hzy_not_prev)
  let yk : Fin Mk.F := lg.equiv.symm ⟨⟨t0.getD (eList.getD k 0) 0, hzy_lt⟩, hzy_alive⟩
  let xk : Fin Mk.F := Mk.t0 yk
  have hxk_eq : (lg.equiv xk).1.1 = eList.getD k 0 := by
    rw [lg.map_t0 yk]
    have hyk_eq : (lg.equiv yk).1.1 = t0.getD (eList.getD k 0) 0 := by simp [yk]
    rw [hyk_eq]
    exact ((baseMap_arr_facts hM).2 (eList.getD k 0) hzx_lt).1
  exact ⟨hzx_lt, hval_len, ht1_lt, Mk, xk, lg, hMk.1.1, hxk_eq.symm⟩

/-- Full Pass-1 correctness after `applyForestState`, `mapCompact`, and `mapRemapFaces`. -/
private theorem pass1_finish_correct {M : BaseMap} (hM : M.IsValid) {b tl0 eCnt : ℕ}
    {faces : Fin b → Fin M.F} {ωs : Fin b → List ℕ}
    (hω_nd : ∀ i : Fin b, (ωs i).Nodup)
    (hω_app : ∀ i : Fin b, M.AppearsAround (faces i) (ωs i))
    (hfaces_disj : ∀ i j : Fin b, i ≠ j → ¬ M.SameFace (faces i) (faces j))
    {faceId q eList orbLo orbHi : List ℕ}
    (hfaceId_iff : ∀ a b : Fin M.F, faceId.getD a.1 0 = faceId.getD b.1 0 ↔ M.SameFace a b)
    (hf : ForestData M.F
      (List.ofFn fun j : Fin M.F => (M.t1 j : ℕ))
      (List.ofFn fun j : Fin M.F => (M.t2 j : ℕ))
      (List.ofFn fun j : Fin M.F => (M.t0 j : ℕ))
      (List.ofFn fun j : Fin M.F => (M.real j).toNat)
      tl0 q eList orbLo orbHi eCnt)
    (hseed_closed : ∀ a b : Fin M.F, M.SameVertex a b → (a.1 ∈ q.take tl0 ↔ b.1 ∈ q.take tl0))
    (hseed_lab : ∀ z : Fin M.F, M.lab z ≠ none → z.1 ∈ q.take tl0)
    (hseed_kind :
      (∀ z : Fin M.F, z.1 ∈ q.take tl0 → M.lab z ≠ none) ∨
      (∀ a b : Fin M.F, a.1 ∈ q.take tl0 → b.1 ∈ q.take tl0 → M.SameVertex a b)) :
    let t0 := List.ofFn fun j : Fin M.F => (M.t0 j : ℕ)
    let t1 := List.ofFn fun j : Fin M.F => (M.t1 j : ℕ)
    let t2 := List.ofFn fun j : Fin M.F => (M.t2 j : ℕ)
    let lab := List.ofFn fun j : Fin M.F => labCode (M.lab j)
    let real := List.ofFn fun j : Fin M.F => (M.real j).toNat
    let dead0 := List.replicate M.F 0
    let st := applyForestState t0 t1 t2 dead0 lab q eList orbLo orbHi 0 M.F eCnt
    ∃ (M_mid : BaseMap) (lg : LiveGeom M.F t0 st.1 t2 real st.2.1 M_mid),
      st.2.2.1.length = M.F ∧
      (∀ i : Fin M_mid.F, labCode (M_mid.lab i) = st.2.2.1.getD (lg.equiv i).1.1 0) ∧
      (∀ i : Fin b, ∃ z < M.F, st.2.1.getD z 0 = 0 ∧
        faceId.getD z 0 = faceId.getD (faces i).1 0) ∧
      (∀ (M1 : BaseMap) (newIdx vFaces1 : List ℕ),
        (∃ (iso : BaseMap.Iso M_mid M1) (lg' : LiveGeom M.F t0 st.1 t2 real st.2.1 M_mid),
          (∀ i : Fin M_mid.F, newIdx.getD (lg'.equiv i).1.1 0 = (iso.equiv i).1) ∧
          (∀ i : Fin M_mid.F, labCode (M_mid.lab i) = st.2.2.1.getD (lg'.equiv i).1.1 0)) →
        vFaces1.length = b →
        (∀ i (hi : i < b), ∃ z < M.F, st.2.1.getD z 0 = 0 ∧
          faceId.getD z 0 = faceId.getD (faces ⟨i, hi⟩).1 0 ∧ vFaces1.getD i 0 = newIdx.getD z 0) →
        M1.IsValid ∧ M1.F ≤ M.F ∧
        M1.eulerChar = M.eulerChar ∧ (M1.IsOrientable ↔ M.IsOrientable) ∧
        (∀ v, M1.IsNode v ↔ M.IsNode v) ∧ (∀ u v, M1.BaseAdj u v ↔ M.BaseAdj u v) ∧
        (4 < M1.F → Nat.card (Quot M1.vStep) ≤ 1 ∨ ∀ z : Fin M1.F, M1.lab z ≠ none) ∧
        ∃ faces1 : Fin b → Fin M1.F,
          (∀ i : Fin b, (faces1 i).1 = vFaces1.getD i.1 0) ∧
          (∀ i : Fin b, M1.AppearsAround (faces1 i) (ωs i)) ∧
          (∀ i j : Fin b, i ≠ j → ¬ M1.SameFace (faces1 i) (faces1 j))) := by
  intro t0 t1 t2 lab real dead0 st
  obtain ⟨Mk, lg, hMk, hMkF, hχ, hor, hnode, hadj, _, hval_len, hlab_eq, _, hsf_eq, hFcard, happ, _, _, hcol_in⟩ :=
    pass1_forest_ind hM hf hseed_closed (fun z hz => by_contra fun hne => hz (hseed_lab z hne)) hseed_kind (le_refl eCnt)
  have hpref_F : forestPrefix tl0 orbHi eCnt = M.F := by
    by_cases he0 : eCnt = 0
    · subst he0; exact hf.slice_empty rfl
    · cases eCnt with
      | zero => exact absurd rfl he0
      | succ e => exact hf.slice_last (Nat.zero_lt_succ e)
  have hsurv_face : ∀ i : Fin b, ∃ z : Fin Mk.F, M.SameFace (faces i) (lg.equiv z).1 := by
    classical
    have _ : Finite (Quot Mk.fStep) := Finite.of_surjective (Quot.mk Mk.fStep) Quot.exists_rep
    have _ : Finite (Quot M.fStep) := Finite.of_surjective (Quot.mk M.fStep) Quot.exists_rep
    let φ : Quot Mk.fStep → Quot M.fStep := Quot.lift
      (fun a => Quot.mk M.fStep (lg.equiv a).1)
      (fun a b hab => (hsf_eq a b).mp (Quot.sound hab))
    have hφ_inj : Function.Injective φ := by
      intro q1 q2 hq
      obtain ⟨a, rfl⟩ := Quot.exists_rep q1
      obtain ⟨b, rfl⟩ := Quot.exists_rep q2
      exact (hsf_eq a b).mpr hq
    have hφ_surj : Function.Surjective φ := by
      let _ : Fintype (Quot Mk.fStep) := Fintype.ofFinite _
      let _ : Fintype (Quot M.fStep) := Fintype.ofFinite _
      have hcard_eq : Fintype.card (Quot Mk.fStep) = Fintype.card (Quot M.fStep) := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact hFcard
      exact (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard_eq⟩ |>.2
    intro i
    obtain ⟨q0, hq0⟩ := hφ_surj (Quot.mk M.fStep (faces i))
    obtain ⟨z, rfl⟩ := Quot.exists_rep q0
    exact ⟨z, hq0.symm⟩
  refine ⟨Mk, lg, hval_len, hlab_eq, ?_, ?_⟩
  · intro i
    obtain ⟨z, hz⟩ := hsurv_face i
    exact ⟨(lg.equiv z).1.1, (lg.equiv z).1.2, (lg.equiv z).2,
      (hfaceId_iff (lg.equiv z).1 (faces i)).mpr hz.symm⟩
  · intro M1 newIdx vFaces1 hiso _ hremap
    obtain ⟨iso, lg', hidx', hlab'⟩ := hiso
    obtain ⟨e1, he1⟩ := baseMap_iso_of_liveGeom lg hlab_eq iso lg' hidx' hlab'
    have hM1_F : M1.F = Mk.F := by
      have := Fintype.card_congr e1.equiv; simpa using this.symm
    have hM1_le : M1.F ≤ M.F := by
      rw [hM1_F]
      have := Fintype.card_congr lg.equiv; rw [Fintype.card_fin] at this
      calc Mk.F = Fintype.card {z : Fin M.F // st.2.1.getD z.1 0 = 0} := this
        _ ≤ Fintype.card (Fin M.F) := Fintype.card_subtype_le _
        _ = M.F := Fintype.card_fin M.F
    have hM1_val : M1.IsValid := e1.isValid_iff.mp hMk
    have hV_cond : 4 < M1.F → Nat.card (Quot M1.vStep) ≤ 1 ∨ ∀ z : Fin M1.F, M1.lab z ≠ none := by
      intro hgt
      have hgt' : 4 < st.2.2.2 := by rw [← hMkF, ← hM1_F]; exact hgt
      have htakeF : q.take M.F = q := List.take_of_length_le (by rw [hf.q_len])
      have hall_q : ∀ z : Fin M.F, z.1 ∈ q.take (forestPrefix tl0 orbHi eCnt) := fun z => by
        rw [hpref_F, htakeF]; exact q_mem_all hf.q_len hf.q_nodup hf.q_lt z
      rcases hcol_in hgt' with hlab_all | hsame_all
      · right; intro z
        obtain ⟨x, rfl⟩ := e1.equiv.surjective z
        rw [e1.map_lab]; exact hlab_all x (hall_q (lg.equiv x).1)
      · left
        rw [← card_vStep_eq_of_iso e1.toIso]
        have : Subsingleton (Quot Mk.vStep) := ⟨fun q1 q2 => by
          obtain ⟨a, rfl⟩ := Quot.exists_rep q1
          obtain ⟨b, rfl⟩ := Quot.exists_rep q2
          exact hsame_all a b (hall_q (lg.equiv a).1) (hall_q (lg.equiv b).1)⟩
        rw [Nat.card_of_subsingleton (Quot.mk Mk.vStep ⟨0, hMk.1.1.1⟩)]
    have hfaces1_ex : ∀ i : Fin b, ∃ f1 : Fin M1.F,
        f1.1 = vFaces1.getD i.1 0 ∧ M1.AppearsAround f1 (ωs i) ∧
        ∃ zk : Fin Mk.F, f1 = e1.equiv zk ∧ M.SameFace (faces i) (lg.equiv zk).1 := by
      intro i
      obtain ⟨z, hz, hdz, hfid, hvf⟩ := hremap i.1 i.2
      let zk : Fin Mk.F := lg.equiv.symm ⟨⟨z, hz⟩, hdz⟩
      have hzk_eq : (lg.equiv zk).1 = ⟨z, hz⟩ := by simp [zk]
      have hsf_i : M.SameFace (faces i) (lg.equiv zk).1 :=
        ((hfaceId_iff (lg.equiv zk).1 (faces i)).mp (by rw [hzk_eq]; exact hfid)).symm
      refine ⟨e1.equiv zk, ?_, (e1.appearsAround_iff zk (ωs i)).mp (happ (faces i) (ωs i) (hω_nd i) (hω_app i) zk hsf_i),
        zk, rfl, hsf_i⟩
      rw [he1 zk, hzk_eq, hvf]
    choose faces1 hfaces1_val hfaces1_app hfaces1_zk using hfaces1_ex
    refine ⟨hM1_val, hM1_le,
      (e1.toIso.eulerChar_eq.symm).trans hχ,
      e1.toIso.isOrientable_iff.symm.trans hor,
      fun v => (e1.isNode_iff v).symm.trans (hnode v),
      fun u v => (e1.baseAdj_iff u v).symm.trans (hadj u v),
      hV_cond, faces1, hfaces1_val, hfaces1_app, ?_⟩
    intro i j hij hsf
    obtain ⟨z_i, hfi, hsf_i⟩ := hfaces1_zk i
    obtain ⟨z_j, hfj, hsf_j⟩ := hfaces1_zk j
    rw [hfi, hfj] at hsf
    have hsf_k : Mk.SameFace z_i z_j := e1.toIso.sameFace_iff.mpr hsf
    have hsf_M : M.SameFace (lg.equiv z_i).1 (lg.equiv z_j).1 := (hsf_eq z_i z_j).mp hsf_k
    exact hfaces_disj i j hij (hsf_i.trans (hsf_M.trans hsf_j.symm))

private lemma pass2_seed_facts {M : BaseMap} (_hM : M.IsValid) {b : ℕ}
    {faces : Fin b → Fin M.F} {vFaces : List ℕ}
    (_hvf_len : vFaces.length = b) (hvf_eq : ∀ i : Fin b, vFaces.getD i.1 0 = (faces i).1)
    {vis1 vis2 q2 : List ℕ} {tl2 : ℕ}
    (hgood2 : FloodQueueGood M.F vis2 q2 tl2)
    (hvo1 : ∀ x < M.F, vis1.getD x 0 ≠ 0 → vis2.getD x 0 ≠ 0)
    (hdv1 : ∀ j < b, vis1.getD (vFaces.getD j 0) 0 ≠ 0)
    (hos1 : ∀ a : Fin M.F, vis1.getD a.1 0 ≠ 0 →
      (List.replicate M.F 0).getD a.1 0 ≠ 0 ∨
      ∃ (j : Fin b) (hj : vFaces.getD j.1 0 < M.F),
        SameOrb M.F (List.ofFn fun i : Fin M.F => (M.t0 i : ℕ))
          (List.ofFn fun i : Fin M.F => (M.t1 i : ℕ)) ⟨vFaces.getD j.1 0, hj⟩ a)
    (hdp2 : ∀ i < M.F, (List.ofFn fun j : Fin M.F => (M.real j).toNat).getD i 0 ≠ 0 → vis2.getD i 0 ≠ 0)
    (hos2 : ∀ a : Fin M.F, vis2.getD a.1 0 ≠ 0 →
      vis1.getD a.1 0 ≠ 0 ∨
      ∃ w : Fin M.F, (List.ofFn fun j : Fin M.F => (M.real j).toNat).getD w.1 0 ≠ 0 ∧
        SameOrb M.F (List.ofFn fun i : Fin M.F => (M.t0 i : ℕ))
          (List.ofFn fun i : Fin M.F => (M.t1 i : ℕ)) w a) :
    (∀ i : Fin b, vis2.getD (faces i).1 0 ≠ 0) ∧
    (∀ z : Fin M.F, M.real z = true → vis2.getD z.1 0 ≠ 0) ∧
    (0 < tl2 → ∀ z : Fin M.F, vis2.getD z.1 0 ≠ 0 →
      (∃ i : Fin b, M.SameFace (faces i) z) ∨ (∃ w : Fin M.F, M.SameFace z w ∧ M.real w = true)) ∧
    (tl2 = 0 → b = 0 ∧ ∀ z : Fin M.F, M.real z = false) := by
  have hreal_ne : ∀ z : Fin M.F, M.real z = true ↔
      (List.ofFn fun j : Fin M.F => (M.real j).toNat).getD z.1 0 ≠ 0 := fun z => by
    rw [getD_ofFn' _ z.2]; cases M.real z <;> simp
  have h1 : ∀ i : Fin b, vis2.getD (faces i).1 0 ≠ 0 := fun i => by
    have h := hdv1 i.1 i.2
    rw [hvf_eq i] at h
    exact hvo1 _ (faces i).2 h
  have h2 : ∀ z : Fin M.F, M.real z = true → vis2.getD z.1 0 ≠ 0 :=
    fun z hz => hdp2 z.1 z.2 ((hreal_ne z).mp hz)
  refine ⟨h1, h2, ?_, ?_⟩
  · intro _ z hvz
    rcases hos2 z hvz with h1v | ⟨w, hw_r, horb⟩
    · rcases hos1 z h1v with h0 | ⟨j, hj, horb⟩
      · exact absurd (replicate_zero_getD M.F z.1) h0
      · left; refine ⟨j, ?_⟩
        have hsf := (sameOrb_face_iff M.toMap ⟨vFaces.getD j.1 0, hj⟩ z).mp horb
        have hfin : (⟨vFaces.getD j.1 0, hj⟩ : Fin M.F) = faces j := Fin.ext (hvf_eq j)
        rwa [hfin] at hsf
    · right
      exact ⟨w, ((sameOrb_face_iff M.toMap w z).mp horb).symm, (hreal_ne w).mpr hw_r⟩
  · intro htl0
    constructor
    · by_contra hb0
      have hi : 0 < b := Nat.pos_of_ne_zero hb0
      have hv := h1 ⟨0, hi⟩
      have hmem := (hgood2.2.2.2.2.2 _ (faces ⟨0, hi⟩).2).mp hv
      rw [htl0] at hmem; simp at hmem
    · intro z
      cases hr : M.real z
      · rfl
      · have hv := h2 z hr
        have hmem := (hgood2.2.2.2.2.2 z.1 z.2).mp hv
        rw [htl0] at hmem; simp at hmem

/-- Completed Pass-2 BFS forest facts: proves `tl' = M.F` (by `dual_forest_complete`) and
extracts `ForestData` plus the seed hypotheses required by `pass2_forest_ind`. -/
private theorem pass2_bfs_complete {M : BaseMap} (hM : M.IsValid) {b : ℕ}
    {faces : Fin b → Fin M.F}
    {vis0 val0 q0 eList0 orbLo0 orbHi0 vis val q eList orbLo orbHi : List ℕ} {tl0 eCnt : ℕ}
    (htl0_pos : 0 < tl0)
    (hseed_cl : ∀ i < M.F, vis0.getD i 0 ≠ 0 →
      vis0.getD ((List.ofFn fun j : Fin M.F => (M.t0 j : ℕ)).getD i 0) 0 ≠ 0 ∧
      vis0.getD ((List.ofFn fun j : Fin M.F => (M.t1 j : ℕ)).getD i 0) 0 ≠ 0)
    (hseed_good : FloodQueueGood M.F vis0 q0 tl0)
    (hseed_faces : ∀ i : Fin b, vis0.getD (faces i).1 0 ≠ 0)
    (hseed_real : ∀ z : Fin M.F, M.real z = true → vis0.getD z.1 0 ≠ 0)
    (hseed_kind :
      (∀ z : Fin M.F, vis0.getD z.1 0 ≠ 0 →
        (∃ i : Fin b, M.SameFace (faces i) z) ∨ (∃ w : Fin M.F, M.SameFace z w ∧ M.real w = true)) ∨
      (∀ a b : Fin M.F, vis0.getD a.1 0 ≠ 0 → vis0.getD b.1 0 ≠ 0 → M.SameFace a b))
    (hbfs : ∃ tl', BfsForestInv
      ⟨M.F,
        List.ofFn fun j : Fin M.F => (M.t0 j : ℕ),
        List.ofFn fun j : Fin M.F => (M.t1 j : ℕ),
        List.ofFn fun j : Fin M.F => (M.t2 j : ℕ),
        List.ofFn fun j : Fin M.F => (M.real j).toNat,
        vis0, val0, q0, tl0, eList0, orbLo0, orbHi0⟩
      vis val q eList orbLo orbHi tl' tl' eCnt)
    (hstep : ∀ i < M.F, vis.getD i 0 ≠ 0 →
      (List.ofFn fun j : Fin M.F => (M.real j).toNat).getD i 0 = 0 →
      vis.getD ((List.ofFn fun j : Fin M.F => (M.t2 j : ℕ)).getD i 0) 0 ≠ 0) :
    let t0 := List.ofFn fun j : Fin M.F => (M.t0 j : ℕ)
    let t1 := List.ofFn fun j : Fin M.F => (M.t1 j : ℕ)
    let t2 := List.ofFn fun j : Fin M.F => (M.t2 j : ℕ)
    let real := List.ofFn fun j : Fin M.F => (M.real j).toNat
    ForestData M.F t0 t1 t2 real tl0 q eList orbLo orbHi eCnt ∧
    (∀ a b : Fin M.F, M.SameFace a b → (a.1 ∈ q.take tl0 ↔ b.1 ∈ q.take tl0)) ∧
    (∀ i : Fin b, (faces i).1 ∈ q.take tl0) ∧
    ((∀ z : Fin M.F, z.1 ∈ q.take tl0 →
      (∃ i : Fin b, M.SameFace (faces i) z) ∨ (∃ w : Fin M.F, M.SameFace z w ∧ M.real w = true)) ∨
      (∀ a b : Fin M.F, a.1 ∈ q.take tl0 → b.1 ∈ q.take tl0 → M.SameFace a b)) := by
  intro t0 t1 t2 real
  obtain ⟨tl', hinv⟩ := hbfs
  have hgood := hinv.good
  have htl_le : tl' ≤ M.F := hgood.2.2.1
  have htl_pos : 0 < tl' := lt_of_lt_of_le htl0_pos hinv.tl_ge
  let visB : Fin M.F → Bool := fun z => decide (vis.getD z.1 0 ≠ 0)
  have hne : ∃ z : Fin M.F, visB z = true := by
    have h0_lt := hgood.2.2.2.2.1 0 htl_pos
    have hmem : q.getD 0 0 ∈ q.take tl' := by
      rw [getD_eq_getElem' (by rw [hgood.2.1]; omega)]
      have hidx : 0 < (q.take tl').length := by simp [hgood.2.1]; omega
      have := List.getElem_mem hidx
      rwa [List.getElem_take] at this
    exact ⟨⟨q.getD 0 0, h0_lt⟩, decide_eq_true ((hgood.2.2.2.2.2 _ h0_lt).mpr hmem)⟩
  have hinvB : ∀ a b : Fin M.F, M.SameFace a b → visB a = visB b := by
    intro a b hab
    have hcl_step : ∀ u v : Fin M.F, M.fStep u v → visB u = visB v := by
      rintro u _ (rfl | rfl)
      · cases hu : visB u
        · cases h0 : visB (M.t0 u)
          · rfl
          · have h0' : vis.getD (M.t0 u).1 0 ≠ 0 := of_decide_eq_true h0
            have h2 := (hinv.closed (M.t0 u).1 (M.t0 u).2 h0').1
            simp only [getD_ofFn' _ (M.t0 u).2, hM.1.1.2.1 u] at h2
            have : visB u = true := decide_eq_true h2; rw [this] at hu; cases hu
        · have hu' : vis.getD u.1 0 ≠ 0 := of_decide_eq_true hu
          have h0 := (hinv.closed u.1 u.2 hu').1
          simp only [getD_ofFn' _ u.2] at h0
          exact (decide_eq_true h0).symm
      · cases hu : visB u
        · cases h1 : visB (M.t1 u)
          · rfl
          · have h1' : vis.getD (M.t1 u).1 0 ≠ 0 := of_decide_eq_true h1
            have h2 := (hinv.closed (M.t1 u).1 (M.t1 u).2 h1').2
            simp only [getD_ofFn' _ (M.t1 u).2, hM.1.1.2.1 u] at h2
            have : visB u = true := decide_eq_true h2; rw [this] at hu; cases hu
        · have hu' : vis.getD u.1 0 ≠ 0 := of_decide_eq_true hu
          have h1 := (hinv.closed u.1 u.2 hu').2
          simp only [getD_ofFn' _ u.2] at h1
          exact (decide_eq_true h1).symm
    exact eqvGen_cls_eq visB hcl_step (Quot.eq.mp hab)
  have hq0_iff : ∀ z : Fin M.F, z.1 ∈ q.take tl0 ↔ vis0.getD z.1 0 ≠ 0 := fun z => by
    rw [hinv.q_pref, ← hseed_good.2.2.2.2.2 z.1 z.2]
  have hrealB : ∀ z : Fin M.F, M.real z = true → visB z = true := by
    intro z hrz
    have hmem0 : z.1 ∈ q.take tl0 := (hq0_iff z).mpr (hseed_real z hrz)
    have hmem : z.1 ∈ q.take tl' := by
      have h1 : q.take tl0 = (q.take tl').take tl0 := by
        rw [List.take_take, Nat.min_eq_left hinv.tl_ge]
      rw [h1] at hmem0
      exact List.mem_of_mem_take hmem0
    exact decide_eq_true ((hgood.2.2.2.2.2 z.1 z.2).mpr hmem)
  have hstepB : ∀ z : Fin M.F, M.real z = false → visB z = true → visB (M.t2 z) = true := by
    intro z hrz hvz
    have hvz' : vis.getD z.1 0 ≠ 0 := of_decide_eq_true hvz
    have hrz' : real.getD z.1 0 = 0 := by rw [getD_ofFn' _ z.2, hrz]; rfl
    have h2 := hstep z.1 z.2 hvz' hrz'
    simp only [getD_ofFn' _ z.2] at h2
    exact decide_eq_true h2
  have hallB : ∀ z : Fin M.F, visB z = true :=
    dual_forest_complete hM hne hinvB hrealB hstepB
  have htl_eq : tl' = M.F := by
    by_contra hneF
    have hltF : tl' < M.F := by omega
    have hcard_le : (q.take tl').toFinset.card ≤ tl' :=
      (List.toFinset_card_le _).trans (by simp [hgood.2.1])
    have hsub : Finset.range M.F ⊆ (q.take tl').toFinset := by
      intro z hz
      have hz' : z < M.F := Finset.mem_range.mp hz
      exact List.mem_toFinset.mpr ((hgood.2.2.2.2.2 z hz').mp (of_decide_eq_true (hallB ⟨z, hz'⟩)))
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    omega
  subst htl_eq
  have hfd : ForestData M.F t0 t1 t2 real tl0 q eList orbLo orbHi eCnt :=
    bfsForestInv_to_forestData hinv htl0_pos
  have hseed_closed : ∀ a b : Fin M.F, M.SameFace a b → (a.1 ∈ q.take tl0 ↔ b.1 ∈ q.take tl0) := by
    intro a b hab
    rw [hq0_iff a, hq0_iff b]
    let vis0B : Fin M.F → Bool := fun z => decide (vis0.getD z.1 0 ≠ 0)
    have hcl0_step : ∀ u v : Fin M.F, M.fStep u v → vis0B u = vis0B v := by
      rintro u _ (rfl | rfl)
      · cases hu : vis0B u
        · cases h0 : vis0B (M.t0 u)
          · rfl
          · have h0' : vis0.getD (M.t0 u).1 0 ≠ 0 := of_decide_eq_true h0
            have h2 := (hseed_cl (M.t0 u).1 (M.t0 u).2 h0').1
            simp only [getD_ofFn' _ (M.t0 u).2, hM.1.1.2.1 u] at h2
            have : vis0B u = true := decide_eq_true h2; rw [this] at hu; cases hu
        · have hu' : vis0.getD u.1 0 ≠ 0 := of_decide_eq_true hu
          have h0 := (hseed_cl u.1 u.2 hu').1
          simp only [getD_ofFn' _ u.2] at h0
          exact (decide_eq_true h0).symm
      · cases hu : vis0B u
        · cases h1 : vis0B (M.t1 u)
          · rfl
          · have h1' : vis0.getD (M.t1 u).1 0 ≠ 0 := of_decide_eq_true h1
            have h2 := (hseed_cl (M.t1 u).1 (M.t1 u).2 h1').2
            simp only [getD_ofFn' _ (M.t1 u).2, hM.1.1.2.1 u] at h2
            have : vis0B u = true := decide_eq_true h2; rw [this] at hu; cases hu
        · have hu' : vis0.getD u.1 0 ≠ 0 := of_decide_eq_true hu
          have h1 := (hseed_cl u.1 u.2 hu').2
          simp only [getD_ofFn' _ u.2] at h1
          exact (decide_eq_true h1).symm
    have heq := eqvGen_cls_eq vis0B hcl0_step (Quot.eq.mp hab)
    constructor <;> intro h
    · exact of_decide_eq_true (heq.symm.trans (decide_eq_true h))
    · exact of_decide_eq_true (heq.trans (decide_eq_true h))
  refine ⟨hfd, hseed_closed, fun i => (hq0_iff (faces i)).mpr (hseed_faces i), ?_⟩
  rcases hseed_kind with hA | hB
  · exact Or.inl fun z hz => hA z ((hq0_iff z).mp hz)
  · exact Or.inr fun a b ha hb => hB a b ((hq0_iff a).mp ha) ((hq0_iff b).mp hb)

/-- Preconditions for `mapApplyForest` in Pass 2 (derived from `pass2_forest_ind`). -/
private theorem pass2_apply_pre {M : BaseMap} (hM : M.IsValid) {b tl0 eCnt : ℕ}
    {faces : Fin b → Fin M.F} {ωs : Fin b → List ℕ}
    (hω_nd : ∀ i : Fin b, (ωs i).Nodup)
    (hω_app : ∀ i : Fin b, M.AppearsAround (faces i) (ωs i))
    (hfaces_disj : ∀ i j : Fin b, i ≠ j → ¬ M.SameFace (faces i) (faces j))
    {faceId q eList orbLo orbHi : List ℕ}
    (hfaceId_len : faceId.length = M.F)
    (hfaceId_lt : ∀ z < M.F, faceId.getD z 0 < M.F)
    (hfaceId_iff : ∀ a b : Fin M.F, faceId.getD a.1 0 = faceId.getD b.1 0 ↔ M.SameFace a b)
    (hf : ForestData M.F
      (List.ofFn fun j : Fin M.F => (M.t0 j : ℕ))
      (List.ofFn fun j : Fin M.F => (M.t1 j : ℕ))
      (List.ofFn fun j : Fin M.F => (M.t2 j : ℕ))
      (List.ofFn fun j : Fin M.F => (M.real j).toNat)
      tl0 q eList orbLo orbHi eCnt)
    (hseed_closed : ∀ a b : Fin M.F, M.SameFace a b → (a.1 ∈ q.take tl0 ↔ b.1 ∈ q.take tl0))
    (hseed_faces : ∀ i : Fin b, (faces i).1 ∈ q.take tl0)
    (hseed_kind :
      (∀ z : Fin M.F, z.1 ∈ q.take tl0 →
        (∃ i : Fin b, M.SameFace (faces i) z) ∨ (∃ w : Fin M.F, M.SameFace z w ∧ M.real w = true)) ∨
      (∀ a b : Fin M.F, a.1 ∈ q.take tl0 → b.1 ∈ q.take tl0 → M.SameFace a b)) :
    let t0 := List.ofFn fun j : Fin M.F => (M.t0 j : ℕ)
    let t1 := List.ofFn fun j : Fin M.F => (M.t1 j : ℕ)
    let t2 := List.ofFn fun j : Fin M.F => (M.t2 j : ℕ)
    let real := List.ofFn fun j : Fin M.F => (M.real j).toNat
    let dead0 := List.replicate M.F 0
    ∀ k < eCnt,
      let st := applyForestState t0 t1 t2 dead0 faceId q eList orbLo orbHi 1 M.F k
      4 < st.2.2.2 →
        eList.getD k 0 < M.F ∧ st.2.2.1.length = M.F ∧
        (∀ i < M.F, st.1.getD i 0 < M.F) ∧
        ∃ (Mk : BaseMap) (xk : Fin Mk.F) (lg : LiveGeom M.F t0 st.1 t2 real st.2.1 Mk),
          Mk.IsClosed ∧ eList.getD k 0 = (lg.equiv xk).1.1 := by
  intro t0 t1 t2 real dead0 k hk st hal
  have hlo_eq : forestPrefix tl0 orbHi k = orbLo.getD k 0 := forestPrefix_eq_lo hf hk
  have hlo_lt_hi : orbLo.getD k 0 < orbHi.getD k 0 := (hf.slice_bounds k hk).1
  have hhi_le : orbHi.getD k 0 ≤ M.F := (hf.slice_bounds k hk).2
  have hzx_in_prev : eList.getD k 0 ∈ q.take (orbLo.getD k 0) := hf.edge_in_prev k hk
  have hzx_lt : eList.getD k 0 < M.F := by
    obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hzx_in_prev
    simp only [List.length_take, hf.q_len] at hidx
    rw [List.getElem_take] at heq
    rw [← heq, ← getD_eq_getElem' (by rw [hf.q_len]; omega)]
    exact hf.q_lt idx (by omega)
  have hzy_lt : t2.getD (eList.getD k 0) 0 < M.F := by
    simp only [t2, getD_ofFn' _ hzx_lt]; exact (M.t2 ⟨eList.getD k 0, hzx_lt⟩).2
  have hzy_in_slice : t2.getD (eList.getD k 0) 0 ∈
      (q.drop (orbLo.getD k 0)).take (orbHi.getD k 0 - orbLo.getD k 0) :=
    (hf.slice_is_orb k hk ⟨t2.getD (eList.getD k 0) 0, hzy_lt⟩ hzy_lt).mpr (Relation.EqvGen.refl _)
  have hzy_not_prev : t2.getD (eList.getD k 0) 0 ∉ q.take (orbLo.getD k 0) := fun hm =>
    q_disjoint_prefix_slice hf.q_nodup hlo_lt_hi.le (by rw [hf.q_len]; omega) hm hzy_in_slice
  obtain ⟨Mk, lg, hMk, _, _, _, _, _, _, _, _, ht1_lt, hval_len, _, _, _, hdead_out, _, _, _, _⟩ :=
    pass2_forest_ind hM hω_nd hω_app hfaces_disj hfaceId_len hfaceId_lt hfaceId_iff
      hf hseed_closed hseed_faces hseed_kind (Nat.le_of_lt hk)
  have hzy_alive : st.2.1.getD (t2.getD (eList.getD k 0) 0) 0 = 0 :=
    hdead_out ⟨t2.getD (eList.getD k 0) 0, hzy_lt⟩ (hlo_eq.symm ▸ hzy_not_prev)
  let yk : Fin Mk.F := lg.equiv.symm ⟨⟨t2.getD (eList.getD k 0) 0, hzy_lt⟩, hzy_alive⟩
  let xk : Fin Mk.F := Mk.t2 yk
  have hxk_eq : (lg.equiv xk).1.1 = eList.getD k 0 := by
    rw [lg.map_t2 yk]
    have hyk_eq : (lg.equiv yk).1.1 = t2.getD (eList.getD k 0) 0 := by simp [yk]
    rw [hyk_eq]
    exact ((baseMap_arr_facts hM).2 (eList.getD k 0) hzx_lt).2.2
  exact ⟨hzx_lt, hval_len, ht1_lt, Mk, xk, lg, hMk.1.1, hxk_eq.symm⟩

/-- Full Pass-2 correctness after `applyForestState`, `mapCompact`, and `mapRemapFaces`. -/
private theorem pass2_finish_correct {M : BaseMap} (hM : M.IsValid) {b tl0 eCnt : ℕ}
    {faces : Fin b → Fin M.F} {ωs : Fin b → List ℕ}
    (hω_nd : ∀ i : Fin b, (ωs i).Nodup)
    (hω_app : ∀ i : Fin b, M.AppearsAround (faces i) (ωs i))
    (hfaces_disj : ∀ i j : Fin b, i ≠ j → ¬ M.SameFace (faces i) (faces j))
    {faceId q eList orbLo orbHi : List ℕ}
    (hfaceId_len : faceId.length = M.F)
    (hfaceId_lt : ∀ z < M.F, faceId.getD z 0 < M.F)
    (hfaceId_iff : ∀ a b : Fin M.F, faceId.getD a.1 0 = faceId.getD b.1 0 ↔ M.SameFace a b)
    (hf : ForestData M.F
      (List.ofFn fun j : Fin M.F => (M.t0 j : ℕ))
      (List.ofFn fun j : Fin M.F => (M.t1 j : ℕ))
      (List.ofFn fun j : Fin M.F => (M.t2 j : ℕ))
      (List.ofFn fun j : Fin M.F => (M.real j).toNat)
      tl0 q eList orbLo orbHi eCnt)
    (hseed_closed : ∀ a b : Fin M.F, M.SameFace a b → (a.1 ∈ q.take tl0 ↔ b.1 ∈ q.take tl0))
    (hseed_faces : ∀ i : Fin b, (faces i).1 ∈ q.take tl0)
    (hseed_kind :
      (∀ z : Fin M.F, z.1 ∈ q.take tl0 →
        (∃ i : Fin b, M.SameFace (faces i) z) ∨ (∃ w : Fin M.F, M.SameFace z w ∧ M.real w = true)) ∨
      (∀ a b : Fin M.F, a.1 ∈ q.take tl0 → b.1 ∈ q.take tl0 → M.SameFace a b)) :
    let t0 := List.ofFn fun j : Fin M.F => (M.t0 j : ℕ)
    let t1 := List.ofFn fun j : Fin M.F => (M.t1 j : ℕ)
    let t2 := List.ofFn fun j : Fin M.F => (M.t2 j : ℕ)
    let lab := List.ofFn fun j : Fin M.F => labCode (M.lab j)
    let real := List.ofFn fun j : Fin M.F => (M.real j).toNat
    let dead0 := List.replicate M.F 0
    let st := applyForestState t0 t1 t2 dead0 faceId q eList orbLo orbHi 1 M.F eCnt
    ∃ (M_mid : BaseMap) (lg : LiveGeom M.F t0 st.1 t2 real st.2.1 M_mid),
      st.2.2.1.length = M.F ∧
      (∀ z < M.F, st.2.2.1.getD z 0 < M.F) ∧
      (∀ i : Fin M_mid.F, labCode (M_mid.lab i) = lab.getD (lg.equiv i).1.1 0) ∧
      (∀ i : Fin b, ∃ z < M.F, st.2.1.getD z 0 = 0 ∧
        st.2.2.1.getD z 0 = st.2.2.1.getD (faces i).1 0) ∧
      (∀ (M2 : BaseMap) (newIdx vFaces2 : List ℕ),
        (∃ (iso : BaseMap.Iso M_mid M2) (lg' : LiveGeom M.F t0 st.1 t2 real st.2.1 M_mid),
          (∀ i : Fin M_mid.F, newIdx.getD (lg'.equiv i).1.1 0 = (iso.equiv i).1) ∧
          (∀ i : Fin M_mid.F, labCode (M_mid.lab i) = lab.getD (lg'.equiv i).1.1 0)) →
        vFaces2.length = b →
        (∀ i (hi : i < b), ∃ z < M.F, st.2.1.getD z 0 = 0 ∧
          st.2.2.1.getD z 0 = st.2.2.1.getD (faces ⟨i, hi⟩).1 0 ∧ vFaces2.getD i 0 = newIdx.getD z 0) →
        M2.IsValid ∧ M2.F ≤ M.F ∧
        M2.eulerChar = M.eulerChar ∧ (M2.IsOrientable ↔ M.IsOrientable) ∧
        (∀ v, M2.IsNode v ↔ M.IsNode v) ∧ (∀ u v, M2.BaseAdj u v ↔ M.BaseAdj u v) ∧
        Nat.card (Quot M2.vStep) = Nat.card (Quot M.vStep) ∧
        ((∀ z : Fin M.F, M.lab z ≠ none) → ∀ z : Fin M2.F, M2.lab z ≠ none) ∧
        ∃ faces2 : Fin b → Fin M2.F,
          (∀ i : Fin b, (faces2 i).1 = vFaces2.getD i.1 0) ∧
          (∀ i : Fin b, M2.AppearsAround (faces2 i) (ωs i)) ∧
          (∀ i j : Fin b, i ≠ j → ¬ M2.SameFace (faces2 i) (faces2 j)) ∧
          (4 < M2.F → Nat.card (Quot M2.fStep) ≤ 1 ∨
            ∀ z : Fin M2.F, (∃ i : Fin b, M2.SameFace (faces2 i) z) ∨
              (∃ w : Fin M2.F, M2.SameFace z w ∧ M2.real w = true))) := by
  intro t0 t1 t2 lab real dead0 st
  obtain ⟨Mk, lg, hMk, hMkF, hχ, hor, hnode, hadj, hVcard, hall_lab, hlab_pres, _,
    hval_len, hval_lt, hval_tl0, hval_sf, _, _, hface_surv, hface_app, hcol_in⟩ :=
    pass2_forest_ind hM hω_nd hω_app hfaces_disj hfaceId_len hfaceId_lt hfaceId_iff
      hf hseed_closed hseed_faces hseed_kind (le_refl eCnt)
  have hpref_F : forestPrefix tl0 orbHi eCnt = M.F := by
    by_cases he0 : eCnt = 0
    · subst he0; exact hf.slice_empty rfl
    · cases eCnt with
      | zero => exact absurd rfl he0
      | succ e => exact hf.slice_last (Nat.zero_lt_succ e)
  have hlab_eq : ∀ i : Fin Mk.F, labCode (Mk.lab i) = lab.getD (lg.equiv i).1.1 0 := fun i => by
    rw [hlab_pres i, getD_ofFn' (fun j : Fin M.F => labCode (M.lab j)) (lg.equiv i).1.2]
  have hfi_val : ∀ i : Fin b, st.2.2.1.getD (faces i).1 0 = faceId.getD (faces i).1 0 :=
    fun i => hval_tl0 (faces i) (hseed_faces i)
  refine ⟨Mk, lg, hval_len, hval_lt, hlab_eq, ?_, ?_⟩
  · intro i
    obtain ⟨z, hz⟩ := hface_surv i
    exact ⟨(lg.equiv z).1.1, (lg.equiv z).1.2, (lg.equiv z).2, hz.trans (hfi_val i).symm⟩
  · intro M2 newIdx vFaces2 hiso _ hremap
    obtain ⟨iso, lg', hidx', hlab'⟩ := hiso
    obtain ⟨e2, he2⟩ := baseMap_iso_of_liveGeom lg hlab_eq iso lg' hidx' hlab'
    have hM2_F : M2.F = Mk.F := by
      have := Fintype.card_congr e2.equiv; simpa using this.symm
    have hM2_le : M2.F ≤ M.F := by
      rw [hM2_F]
      have := Fintype.card_congr lg.equiv; rw [Fintype.card_fin] at this
      calc Mk.F = Fintype.card {z : Fin M.F // st.2.1.getD z.1 0 = 0} := this
        _ ≤ Fintype.card (Fin M.F) := Fintype.card_subtype_le _
        _ = M.F := Fintype.card_fin M.F
    have hM2_val : M2.IsValid := e2.isValid_iff.mp hMk
    have hfaces2_ex : ∀ i : Fin b, ∃ f2 : Fin M2.F,
        f2.1 = vFaces2.getD i.1 0 ∧ M2.AppearsAround f2 (ωs i) ∧
        ∃ zk : Fin Mk.F, f2 = e2.equiv zk ∧ st.2.2.1.getD (lg.equiv zk).1.1 0 = faceId.getD (faces i).1 0 := by
      intro i
      obtain ⟨z, hz, hdz, hval_z, hvf⟩ := hremap i.1 i.2
      let zk : Fin Mk.F := lg.equiv.symm ⟨⟨z, hz⟩, hdz⟩
      have hzk_eq : (lg.equiv zk).1 = ⟨z, hz⟩ := by simp [zk]
      have hval_zk : st.2.2.1.getD (lg.equiv zk).1.1 0 = faceId.getD (faces i).1 0 := by
        rw [hzk_eq]; exact hval_z.trans (hfi_val i)
      refine ⟨e2.equiv zk, ?_, (e2.appearsAround_iff zk (ωs i)).mp (hface_app i zk hval_zk),
        zk, rfl, hval_zk⟩
      rw [he2 zk, hzk_eq, hvf]
    choose faces2 hfaces2_val hfaces2_app hfaces2_zk using hfaces2_ex
    refine ⟨hM2_val, hM2_le,
      (e2.toIso.eulerChar_eq.symm).trans hχ,
      e2.toIso.isOrientable_iff.symm.trans hor,
      fun v => (e2.isNode_iff v).symm.trans (hnode v),
      fun u v => (e2.baseAdj_iff u v).symm.trans (hadj u v),
      (card_vStep_eq_of_iso e2.toIso).symm.trans hVcard,
      fun hall z => by
        obtain ⟨x, rfl⟩ := e2.equiv.surjective z
        rw [e2.map_lab]; exact hall_lab hall x,
      faces2, hfaces2_val, hfaces2_app, ?_, ?_⟩
    · intro i j hij hsf
      obtain ⟨z_i, hfi, hval_i⟩ := hfaces2_zk i
      obtain ⟨z_j, hfj, hval_j⟩ := hfaces2_zk j
      rw [hfi, hfj] at hsf
      have hsf_k : Mk.SameFace z_i z_j := e2.toIso.sameFace_iff.mpr hsf
      have heq : faceId.getD (faces i).1 0 = faceId.getD (faces j).1 0 :=
        hval_i.symm.trans (((hval_sf z_i z_j).mpr hsf_k).trans hval_j)
      exact hfaces_disj i j hij ((hfaceId_iff (faces i) (faces j)).mp heq)
    · intro hgt
      have hgt' : 4 < st.2.2.2 := by rw [← hMkF, ← hM2_F]; exact hgt
      have htakeF : q.take M.F = q := List.take_of_length_le (by rw [hf.q_len])
      have hall_q : ∀ z : Fin M.F, z.1 ∈ q.take (forestPrefix tl0 orbHi eCnt) := fun z => by
        rw [hpref_F, htakeF]; exact q_mem_all hf.q_len hf.q_nodup hf.q_lt z
      rcases hcol_in hgt' with hA | hB
      · right; intro z
        obtain ⟨a, rfl⟩ := e2.equiv.surjective z
        rcases hA a (hall_q (lg.equiv a).1) with ⟨i, hi_eq⟩ | ⟨w, haw, hrw⟩
        · left; refine ⟨i, ?_⟩
          obtain ⟨z_i, hfi, hval_i⟩ := hfaces2_zk i
          rw [hfi]
          exact e2.toIso.sameFace_iff.mp ((hval_sf z_i a).mp (hval_i.trans hi_eq.symm))
        · right
          exact ⟨e2.equiv w, e2.toIso.sameFace_iff.mp haw, (e2.map_real w).trans hrw⟩
      · left
        rw [← card_fStep_eq_of_iso e2.toIso]
        have : Subsingleton (Quot Mk.fStep) := ⟨fun q1 q2 => by
          obtain ⟨a, rfl⟩ := Quot.exists_rep q1
          obtain ⟨b, rfl⟩ := Quot.exists_rep q2
          exact hB a b (hall_q (lg.equiv a).1) (hall_q (lg.equiv b).1)⟩
        rw [Nat.card_of_subsingleton (Quot.mk Mk.fStep ⟨0, hMk.1.1.1⟩)]

/-! ## 3. Pass 1 Word-RAM procedures (`mapPass1Setup`, `mapPass1Finish`, `mapPass1`) -/

/-- Pass-1 setup: load `M.encode`, zero `dead`, label faces into `faceId`, seed labeled vertices
(or flag `0`), and compute the primal non-real BFS forest. Returns `eCnt`. -/
wram_def mapPass1Setup (loadP fillP labelP seedPredP floodP bfsP : ℕ) (F, mapIn, work) {
  p0 := work
  p1 := p0 + F
  p2 := p1 + F
  p3 := p2 + F
  p4 := p3 + F
  p5 := p4 + F
  p6 := p5 + F
  p7 := p6 + F
  p8 := p7 + F
  p9 := p8 + F
  p10 := p9 + F
  p11 := p10 + F
  p12 := p11 + F
  p13 := p12 + F
  tmp := loadP(F, mapIn, p0, p1, p2, p3, p4)
  tmp := fillP(p5, F, 0)
  tmp := labelP(F, p0, p1, p7, p12, p8)
  tmp := fillP(p7, F, 0)
  tl := seedPredP(F, p1, p2, p3, p7, p13, p8, 0)
  if tl == 0 {
    tl := floodP(p1, p2, p7, p13, p8, 0, 0, 0)
  }
  eCnt := bfsP(F, p1, p2, p0, p4, p7, p13, p8, tl, p9, p10, p11)
  return eCnt
}

/-- Input bundle for `mapPass1Setup`. -/
structure MapPass1SetupInput where
  M : BaseMap

/-- Specification for `mapPass1Setup`. -/
def mapPass1SetupSpec (w : ℕ) : Spec MapPass1SetupInput where
  pre := fun s args => ⨆ (pIn : ℕ) (pW : ℕ),
    ⌜args = [s.M.F, pIn, pW] ∧ s.M.IsValid ∧
      pIn + (1 + 5 * s.M.F) < 2 ^ w ∧ pW + 14 * s.M.F < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list pIn s.M.encode * Assn.block pW (14 * s.M.F)
  post := fun s args eCnt => ⨆ (pIn : ℕ) (pW : ℕ)
      (newIdx0 : List ℕ) (vis' : List ℕ) (q' : List ℕ) (eList' : List ℕ) (orbLo' : List ℕ)
      (orbHi' : List ℕ) (faceId : List ℕ) (dummy : List ℕ),
    let t0 := List.ofFn fun j : Fin s.M.F => (s.M.t0 j : ℕ)
    let t1 := List.ofFn fun j : Fin s.M.F => (s.M.t1 j : ℕ)
    let t2 := List.ofFn fun j : Fin s.M.F => (s.M.t2 j : ℕ)
    let lab := List.ofFn fun j : Fin s.M.F => labCode (s.M.lab j)
    let real := List.ofFn fun j : Fin s.M.F => (s.M.real j).toNat
    ⌜args = [s.M.F, pIn, pW] ∧
      newIdx0.length = s.M.F ∧ vis'.length = s.M.F ∧ dummy.length = s.M.F ∧ faceId.length = s.M.F ∧
      (∀ z < s.M.F, faceId.getD z 0 < s.M.F) ∧
      (∀ a b : Fin s.M.F, faceId.getD a.1 0 = faceId.getD b.1 0 ↔ s.M.SameFace a b) ∧
      (∃ tl0,
        ForestData s.M.F t1 t2 t0 real tl0 q' eList' orbLo' orbHi' eCnt ∧
        (∀ a b : Fin s.M.F, s.M.SameVertex a b → (a.1 ∈ q'.take tl0 ↔ b.1 ∈ q'.take tl0)) ∧
        (∀ z : Fin s.M.F, s.M.lab z ≠ none → z.1 ∈ q'.take tl0) ∧
        ((∀ z : Fin s.M.F, z.1 ∈ q'.take tl0 → s.M.lab z ≠ none) ∨
          (∀ a b : Fin s.M.F, a.1 ∈ q'.take tl0 → b.1 ∈ q'.take tl0 → s.M.SameVertex a b)))⌝ *
    Assn.list pIn s.M.encode *
    work14Assn pW s.M.F t0 t1 t2 lab real (List.replicate s.M.F 0) newIdx0
      vis' q' eList' orbLo' orbHi' faceId dummy

private lemma se_ret_reg' {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {r v : ℕ} {Q : Outcome → Regs → Assn}
    (hv : argRegs l r = v)
    (hQ : $ (c - 2) * Hs.prod ≤ Q (.returned v) (argRegs l) * Assn.gc) :
    SE w p names l c Hs (.ret (.reg r)) Q :=
  SE.ret (hv ▸ EvalsTo.reg r) rfl rfl hQ

set_option maxHeartbeats 2400000 in
theorem mapPass1Setup_meets {w : ℕ} {p : Program} {f loadP fillP labelP seedPredP floodP bfsP : ℕ}
    (hp : p.procs[f]? = some (mapPass1Setup loadP fillP labelP seedPredP floodP bfsP))
    (hload : Meets w p loadP ((mapLoadEncSpec w).withCost fun s _ => 100 * s.M.F + 150))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hlabel : Meets w p labelP ((mapLabelOrbitsSpec w).withCost fun s _ => 350 * s.F + 180))
    (hseed : Meets w p seedPredP (mapSeedPredSpec w))
    (hflood : Meets w p floodP (mapFloodOrbitSpec w))
    (hbfs : Meets w p bfsP (mapBfsForestSpec w)) :
    Meets w p f ((mapPass1SetupSpec w).withCost fun s _ => 1400 * s.M.F + 1000) := by
  sep_enter s with hM hIn_fit hW_fit hw4
  have hF_pos : 0 < s.M.F := hM.1.1.1
  obtain ⟨hw1, hF_fit, h0_fit, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hp13⟩ :=
    work14_fits hW_fit hw4
  obtain ⟨hlt_all, hinv_all⟩ := baseMap_arr_facts hM
  set t0 := List.ofFn fun j : Fin s.M.F => (s.M.t0 j : ℕ)
  set t1 := List.ofFn fun j : Fin s.M.F => (s.M.t1 j : ℕ)
  set t2 := List.ofFn fun j : Fin s.M.F => (s.M.t2 j : ℕ)
  set lab := List.ofFn fun j : Fin s.M.F => labCode (s.M.lab j)
  set real := List.ofFn fun j : Fin s.M.F => (s.M.real j).toNat
  have ht0_l : t0.length = s.M.F := by simp [t0]
  have ht1_l : t1.length = s.M.F := by simp [t1]
  have ht2_l : t2.length = s.M.F := by simp [t2]
  have hlb_l : lab.length = s.M.F := by simp [lab]
  have hrl_l : real.length = s.M.F := by simp [real]
  have hlt01 : ∀ i < s.M.F, t0.getD i 0 < s.M.F ∧ t1.getD i 0 < s.M.F := fun i hi => ⟨(hlt_all i hi).1, (hlt_all i hi).2.1⟩
  have hinv01 : ∀ i < s.M.F, t0.getD (t0.getD i 0) 0 = i ∧ t1.getD (t1.getD i 0) 0 = i := fun i hi => ⟨(hinv_all i hi).1, (hinv_all i hi).2.1⟩
  have hlt12 : ∀ i < s.M.F, t1.getD i 0 < s.M.F ∧ t2.getD i 0 < s.M.F := fun i hi => ⟨(hlt_all i hi).2.1, (hlt_all i hi).2.2⟩
  have hinv12 : ∀ i < s.M.F, t1.getD (t1.getD i 0) 0 = i ∧ t2.getD (t2.getD i 0) 0 = i := fun i hi => ⟨(hinv_all i hi).2.1, (hinv_all i hi).2.2⟩
  have hlt120 : ∀ i < s.M.F, t1.getD i 0 < s.M.F ∧ t2.getD i 0 < s.M.F ∧ t0.getD i 0 < s.M.F := fun i hi => ⟨(hlt_all i hi).2.1, (hlt_all i hi).2.2, (hlt_all i hi).1⟩
  sep_step -- p0 := work
  sep_step with h_p1; subst h_p1
  sep_step with h_p2; subst h_p2
  sep_step with h_p3; subst h_p3
  sep_step with h_p4; subst h_p4
  sep_step with h_p5; subst h_p5
  sep_step with h_p6; subst h_p6
  sep_step with h_p7; subst h_p7
  sep_step with h_p8; subst h_p8
  sep_step with h_p9; subst h_p9
  sep_step with h_p10; subst h_p10
  sep_step with h_p11; subst h_p11
  sep_step with h_p12; subst h_p12
  sep_step with h_p13; subst h_p13
  sep_apply block_le_work14 pW s.M.F
  have h0 := wSlice_len h (k := 0) (by omega); have h1 := wSlice_len h (k := 1) (by omega)
  have h2 := wSlice_len h (k := 2) (by omega); have h3 := wSlice_len h (k := 3) (by omega)
  have h4 := wSlice_len h (k := 4) (by omega); have h5 := wSlice_len h (k := 5) (by omega)
  have h6 := wSlice_len h (k := 6) (by omega); have h7 := wSlice_len h (k := 7) (by omega)
  have h8 := wSlice_len h (k := 8) (by omega); have h9 := wSlice_len h (k := 9) (by omega)
  have h10 := wSlice_len h (k := 10) (by omega); have h11 := wSlice_len h (k := 11) (by omega)
  have h12 := wSlice_len h (k := 12) (by omega); have h13 := wSlice_len h (k := 13) (by omega)
  sep_apply work14_unfold pW s.M.F (wSlice l 0 s.M.F) (wSlice l 1 s.M.F) (wSlice l 2 s.M.F)
    (wSlice l 3 s.M.F) (wSlice l 4 s.M.F) (wSlice l 5 s.M.F) (wSlice l 6 s.M.F) (wSlice l 7 s.M.F)
    (wSlice l 8 s.M.F) (wSlice l 9 s.M.F) (wSlice l 10 s.M.F) (wSlice l 11 s.M.F) (wSlice l 12 s.M.F)
    (wSlice l 13 s.M.F)
  sep_step from ⟨s.M, wSlice l 0 s.M.F, wSlice l 1 s.M.F, wSlice l 2 s.M.F, wSlice l 3 s.M.F, wSlice l 4 s.M.F⟩ -- loadP
  sep_step from (wSlice l 5 s.M.F, 0) -- fill(dead, F, 0)
  rw [h5]
  sep_step from ⟨s.M.F, t0, t1, wSlice l 7 s.M.F, wSlice l 12 s.M.F, wSlice l 8 s.M.F⟩
    with hvis1_l hfid_l hq1_l hfid_lt hfid_orb -- labelP
  have hfid_sf : ∀ a b : Fin s.M.F, val'.getD a.1 0 = val'.getD b.1 0 ↔ s.M.SameFace a b := fun a b =>
    (hfid_orb a b).trans (sameOrb_face_iff s.M.toMap a b)
  sep_step from (vis', 0) <;> try exact hvis1_l.symm -- fill(vis, F, 0)
  rw [hvis1_l]
  have hgood0 : FloodQueueGood s.M.F (List.replicate s.M.F 0) q' 0 := floodQueueGood_zero' hq1_l
  have hcl0 : ∀ i < s.M.F, (List.replicate s.M.F 0).getD i 0 ≠ 0 →
      (List.replicate s.M.F 0).getD (t1.getD i 0) 0 ≠ 0 ∧ (List.replicate s.M.F 0).getD (t2.getD i 0) 0 ≠ 0 :=
    fun i _ h => absurd (replicate_zero_getD s.M.F i) h
  sep_step from ⟨s.M.F, t1, t2, lab, List.replicate s.M.F 0, wSlice l 13 s.M.F, q', 0⟩
    with htl_ge hgood_s hval_s_l hqp_s hcl_s hvo_s hdp_s hos_s -- seedPredP
  obtain ⟨hs_lab, hs_pos, hs_zero⟩ := pass1_seed_facts hM hgood_s hcl_s hdp_s hos_s
  sep_step -- if tl == 0
  · subst hcond
    have h0_vis : vis'_1.getD 0 0 = 0 := by
      by_contra hne; have hmem := (hgood_s.2.2.2.2.2 0 hF_pos).mp hne; simp at hmem
    sep_step from ⟨s.M.F, t1, t2, vis'_1, val'_1, q'_1, 0, 0, 0⟩
      with htl_fb_pos hgood_fb hval_fb_l hqp_fb hvo_fb hvalo_fb hvaln_fb hnew_fb hcl_fb -- floodP(0)
    have hseed_fb_lab : ∀ z : Fin s.M.F, s.M.lab z ≠ none → vis'_2.getD z.1 0 ≠ 0 :=
      fun z hz => absurd (hs_zero rfl z) hz
    have hseed_fb_same : ∀ a b : Fin s.M.F, vis'_2.getD a.1 0 ≠ 0 → vis'_2.getD b.1 0 ≠ 0 →
        s.M.SameVertex a b := by
      intro a b ha hb
      have hma : a.1 ∈ (q'_2.drop 0).take (tl - 0) := by
        simpa using (hgood_fb.2.2.2.2.2 a.1 a.2).mp ha
      have hmb : b.1 ∈ (q'_2.drop 0).take (tl - 0) := by
        simpa using (hgood_fb.2.2.2.2.2 b.1 b.2).mp hb
      have h0a := (sameOrb_vertex_iff s.M.toMap ⟨0, hF_pos⟩ a).mp ((hnew_fb a hF_pos).mp hma)
      have h0b := (sameOrb_vertex_iff s.M.toMap ⟨0, hF_pos⟩ b).mp ((hnew_fb b hF_pos).mp hmb)
      exact h0a.symm.trans h0b
    sep_step from ⟨s.M.F, t1, t2, t0, real, vis'_2, val'_2, q'_2, tl, wSlice l 9 s.M.F, wSlice l 10 s.M.F, wSlice l 11 s.M.F⟩
      with hbfs_ex hbfs_step -- bfsP
    have hcomp := pass1_bfs_complete hM htl_fb_pos hcl_fb hgood_fb hseed_fb_lab (Or.inr hseed_fb_same)
      hbfs_ex hbfs_step
    have hvis_fin_l : vis'_3.length = s.M.F := by obtain ⟨_, h⟩ := hbfs_ex; exact h.good.1
    have hval_fin_l : val'_3.length = s.M.F := by obtain ⟨_, h⟩ := hbfs_ex; exact h.val_len
    have hex_tl0 : ∃ tl0, ForestData s.M.F t1 t2 t0 real tl0 q'_3 eList' orbLo' orbHi' eCnt ∧
        (∀ a b : Fin s.M.F, s.M.SameVertex a b → (a.1 ∈ q'_3.take tl0 ↔ b.1 ∈ q'_3.take tl0)) ∧
        (∀ z : Fin s.M.F, s.M.lab z ≠ none → z.1 ∈ q'_3.take tl0) ∧
        ((∀ z : Fin s.M.F, z.1 ∈ q'_3.take tl0 → s.M.lab z ≠ none) ∨
          (∀ a b : Fin s.M.F, a.1 ∈ q'_3.take tl0 → b.1 ∈ q'_3.take tl0 → s.M.SameVertex a b)) :=
      ⟨tl, hcomp⟩
    have htl_fb_le : tl ≤ s.M.F := hgood_fb.2.2.1
    clear hbfs_ex hbfs_step hcomp hseed_fb_lab hseed_fb_same hnew_fb hcl_fb hgood_fb
      hvo_fb hvalo_fb hvaln_fb hqp_fb hs_lab hs_pos hs_zero hgood_s hcl_s hvo_s hdp_s hos_s
      hqp_s hgood0 hcl0 hfid_orb hlt_all hinv_all hlt01 hinv01 hlt12 hinv12 hlt120
    sep_apply (work14_unfold pW s.M.F t0 t1 t2 lab real (List.replicate s.M.F 0) (wSlice l 6 s.M.F)
      vis'_3 q'_3 eList' orbLo' orbHi' val' val'_3).symm
    refine se_ret_reg' (v := eCnt) rfl ?_
    dsimp only [Spec.withCost, mapPass1SetupSpec]
    sep_exists pIn, pW, (wSlice l 6 s.M.F), vis'_3, q'_3, eList', orbLo', orbHi', val', val'_3
    clear_value t0 t1 t2 lab real; clear * - htl_fb_le; omega
  · have htl_pos : 0 < tl := Nat.pos_of_ne_zero hcond
    sep_step -- nop
    sep_step from ⟨s.M.F, t1, t2, t0, real, vis'_1, val'_1, q'_1, tl, wSlice l 9 s.M.F, wSlice l 10 s.M.F, wSlice l 11 s.M.F⟩
      with hbfs_ex hbfs_step -- bfsP
    have hcomp := pass1_bfs_complete hM htl_pos hcl_s hgood_s hs_lab (Or.inl (hs_pos htl_pos))
      hbfs_ex hbfs_step
    have hvis_fin_l : vis'_2.length = s.M.F := by obtain ⟨_, h⟩ := hbfs_ex; exact h.good.1
    have hval_fin_l : val'_2.length = s.M.F := by obtain ⟨_, h⟩ := hbfs_ex; exact h.val_len
    have hex_tl0 : ∃ tl0, ForestData s.M.F t1 t2 t0 real tl0 q'_2 eList' orbLo' orbHi' eCnt ∧
        (∀ a b : Fin s.M.F, s.M.SameVertex a b → (a.1 ∈ q'_2.take tl0 ↔ b.1 ∈ q'_2.take tl0)) ∧
        (∀ z : Fin s.M.F, s.M.lab z ≠ none → z.1 ∈ q'_2.take tl0) ∧
        ((∀ z : Fin s.M.F, z.1 ∈ q'_2.take tl0 → s.M.lab z ≠ none) ∨
          (∀ a b : Fin s.M.F, a.1 ∈ q'_2.take tl0 → b.1 ∈ q'_2.take tl0 → s.M.SameVertex a b)) :=
      ⟨tl, hcomp⟩
    have htl_s_le : tl ≤ s.M.F := hgood_s.2.2.1
    clear hbfs_ex hbfs_step hcomp hs_lab hs_pos hs_zero hgood_s hcl_s hvo_s hdp_s hos_s
      hqp_s hgood0 hcl0 hfid_orb hlt_all hinv_all hlt01 hinv01 hlt12 hinv12 hlt120
    sep_apply (work14_unfold pW s.M.F t0 t1 t2 lab real (List.replicate s.M.F 0) (wSlice l 6 s.M.F)
      vis'_2 q'_2 eList' orbLo' orbHi' val' val'_2).symm
    refine se_ret_reg' (v := eCnt) rfl ?_
    dsimp only [Spec.withCost, mapPass1SetupSpec]
    sep_exists pIn, pW, (wSlice l 6 s.M.F), vis'_2, q'_2, eList', orbLo', orbHi', val', val'_2
    clear_value t0 t1 t2 lab real; clear * - htl_s_le; omega

/-- Pass-1 finish: apply the primal forest (`mode = 0`), compact into `mapOut`, and remap `vFaces`. -/
wram_def mapPass1Finish (applyP compactP remapP : ℕ) (F, b, mapOut, vFaces, work, eCnt) {
  p0 := work
  p1 := p0 + F
  p2 := p1 + F
  p3 := p2 + F
  p4 := p3 + F
  p5 := p4 + F
  p6 := p5 + F
  p7 := p6 + F
  p8 := p7 + F
  p9 := p8 + F
  p10 := p9 + F
  p11 := p10 + F
  p12 := p11 + F
  p13 := p12 + F
  alive := applyP(F, p0, p1, p2, p5, p3, p8, p9, p10, p11, eCnt, 0)
  nf := compactP(F, p0, p1, p2, p3, p4, p5, p6, mapOut)
  tmp := remapP(F, b, p5, p6, p12, p13, vFaces)
  return nf
}

/-- Input bundle for `mapPass1Finish`. -/
structure MapPass1FinishInput where
  M : BaseMap
  b : ℕ
  faces : Fin b → Fin M.F
  ωs : Fin b → List ℕ
  vFaces : List ℕ
  out0 : List ℕ
  newIdx0 : List ℕ
  vis : List ℕ
  q : List ℕ
  eList : List ℕ
  orbLo : List ℕ
  orbHi : List ℕ
  faceId : List ℕ
  surv0 : List ℕ
  eCnt : ℕ

/-- Specification for `mapPass1Finish`. -/
def mapPass1FinishSpec (w : ℕ) : Spec MapPass1FinishInput where
  pre := fun s args => ⨆ (pOut : ℕ) (pVF : ℕ) (pW : ℕ),
    let t0 := List.ofFn fun j : Fin s.M.F => (s.M.t0 j : ℕ)
    let t1 := List.ofFn fun j : Fin s.M.F => (s.M.t1 j : ℕ)
    let t2 := List.ofFn fun j : Fin s.M.F => (s.M.t2 j : ℕ)
    let lab := List.ofFn fun j : Fin s.M.F => labCode (s.M.lab j)
    let real := List.ofFn fun j : Fin s.M.F => (s.M.real j).toNat
    ⌜args = [s.M.F, s.b, pOut, pVF, pW, s.eCnt] ∧ s.M.IsValid ∧
      (∀ i : Fin s.b, (s.ωs i).Nodup) ∧
      (∀ i : Fin s.b, s.M.AppearsAround (s.faces i) (s.ωs i)) ∧
      (∀ i j : Fin s.b, i ≠ j → ¬ s.M.SameFace (s.faces i) (s.faces j)) ∧
      s.vFaces.length = s.b ∧ (∀ i : Fin s.b, s.vFaces.getD i.1 0 = (s.faces i).1) ∧
      s.out0.length = 1 + 5 * s.M.F ∧
      s.newIdx0.length = s.M.F ∧ s.vis.length = s.M.F ∧ s.faceId.length = s.M.F ∧ s.surv0.length = s.M.F ∧
      (∀ z < s.M.F, s.faceId.getD z 0 < s.M.F) ∧
      (∀ a b : Fin s.M.F, s.faceId.getD a.1 0 = s.faceId.getD b.1 0 ↔ s.M.SameFace a b) ∧
      (∃ tl0,
        ForestData s.M.F t1 t2 t0 real tl0 s.q s.eList s.orbLo s.orbHi s.eCnt ∧
        (∀ a b : Fin s.M.F, s.M.SameVertex a b → (a.1 ∈ s.q.take tl0 ↔ b.1 ∈ s.q.take tl0)) ∧
        (∀ z : Fin s.M.F, s.M.lab z ≠ none → z.1 ∈ s.q.take tl0) ∧
        ((∀ z : Fin s.M.F, z.1 ∈ s.q.take tl0 → s.M.lab z ≠ none) ∨
          (∀ a b : Fin s.M.F, a.1 ∈ s.q.take tl0 → b.1 ∈ s.q.take tl0 → s.M.SameVertex a b))) ∧
      pOut + (1 + 5 * s.M.F) < 2 ^ w ∧ pW + 14 * s.M.F < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list pOut s.out0 * Assn.list pVF s.vFaces *
    work14Assn pW s.M.F t0 t1 t2 lab real (List.replicate s.M.F 0) s.newIdx0
      s.vis s.q s.eList s.orbLo s.orbHi s.faceId s.surv0
  post := fun s args nf => ⨆ (pOut : ℕ) (pVF : ℕ) (pW : ℕ)
      (M1 : BaseMap) (vFaces1 : List ℕ),
    ⌜args = [s.M.F, s.b, pOut, pVF, pW, s.eCnt] ∧ nf = M1.F ∧
      M1.IsValid ∧ M1.F ≤ s.M.F ∧
      M1.eulerChar = s.M.eulerChar ∧ (M1.IsOrientable ↔ s.M.IsOrientable) ∧
      (∀ v, M1.IsNode v ↔ s.M.IsNode v) ∧ (∀ u v, M1.BaseAdj u v ↔ s.M.BaseAdj u v) ∧
      (4 < M1.F → Nat.card (Quot M1.vStep) ≤ 1 ∨ ∀ z : Fin M1.F, M1.lab z ≠ none) ∧
      vFaces1.length = s.b ∧
      (∃ faces1 : Fin s.b → Fin M1.F,
        (∀ i : Fin s.b, (faces1 i).1 = vFaces1.getD i.1 0) ∧
        (∀ i : Fin s.b, M1.AppearsAround (faces1 i) (s.ωs i)) ∧
        (∀ i j : Fin s.b, i ≠ j → ¬ M1.SameFace (faces1 i) (faces1 j)))⌝ *
    Assn.list pOut M1.encode * Assn.block (pOut + (1 + 5 * M1.F)) (5 * (s.M.F - M1.F)) *
    Assn.list pVF vFaces1 * Assn.block pW (14 * s.M.F)

set_option maxHeartbeats 1200000 in
theorem mapPass1Finish_meets {w : ℕ} {p : Program} {f applyP compactP remapP : ℕ}
    (hp : p.procs[f]? = some (mapPass1Finish applyP compactP remapP))
    (happly : Meets w p applyP ((mapApplyForestSpec w).withCost fun s _ => 780 * s.F + 80))
    (hcompact : Meets w p compactP ((mapCompactSpec w).withCost fun s _ => 380 * s.F + 300))
    (hremap : Meets w p remapP ((mapRemapFacesSpec w).withCost fun s _ => 50 * s.F + 50 * s.vFaces0.length + 50)) :
    Meets w p f ((mapPass1FinishSpec w).withCost fun s _ => 1300 * s.M.F + 60 * s.b + 600) := by
  sep_enter s with hM hω_nd hω_app hfaces_disj hvf_len hvf_eq hout_len hidx_len hvis_len hfid_len
    hsurv_len hfid_lt hfid_sf hfor_ex hOut_fit hW_fit hw4
  obtain ⟨tl0, hf, hseed_cl, hseed_lab, hseed_kind⟩ := hfor_ex
  obtain ⟨hw1, hF_fit, _, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hp13⟩ :=
    work14_fits hW_fit hw4
  set t0 := List.ofFn fun j : Fin s.M.F => (s.M.t0 j : ℕ)
  set t1 := List.ofFn fun j : Fin s.M.F => (s.M.t1 j : ℕ)
  set t2 := List.ofFn fun j : Fin s.M.F => (s.M.t2 j : ℕ)
  set lab := List.ofFn fun j : Fin s.M.F => labCode (s.M.lab j)
  set real := List.ofFn fun j : Fin s.M.F => (s.M.real j).toNat
  set dead0 := List.replicate s.M.F 0
  have ht0_l : t0.length = s.M.F := by simp [t0]
  have ht1_l : t1.length = s.M.F := by simp [t1]
  have ht2_l : t2.length = s.M.F := by simp [t2]
  have hlb_l : lab.length = s.M.F := by simp [lab]
  have hrl_l : real.length = s.M.F := by simp [real]
  have hdead0_l : dead0.length = s.M.F := by simp [dead0]
  have hq_l := hf.q_len; have he_l := hf.eList_len; have hlo_l := hf.orbLo_len; have hhi_l := hf.orbHi_len
  have heCnt_le := hf.eCnt_le
  have hlt02 : ∀ i < s.M.F, t0.getD i 0 < s.M.F ∧ t2.getD i 0 < s.M.F := fun i hi =>
    ⟨((baseMap_arr_facts hM).1 i hi).1, ((baseMap_arr_facts hM).1 i hi).2.2⟩
  have hq_lt := hf.q_lt
  have hbd := hf.slice_bounds
  have hchain : ∀ k, k + 1 < s.eCnt → s.orbHi.getD k 0 ≤ s.orbLo.getD (k + 1) 0 :=
    fun k hk => le_of_eq (hf.slice_chain k hk).symm
  have hok := pass1_apply_pre hM hf hseed_cl hseed_lab hseed_kind
  have hfin_raw := pass1_finish_correct hM hω_nd hω_app hfaces_disj hfid_sf hf hseed_cl hseed_lab hseed_kind
  dsimp only at hfin_raw
  rcases hst : applyForestState t0 t1 t2 dead0 lab s.q s.eList s.orbLo s.orbHi 0 s.M.F s.eCnt
    with ⟨st1, st2, st3, st4⟩
  rw [hst] at hfin_raw
  obtain ⟨M_mid, lg_mid, hval_fin_l, hlab_mid, hsurv_mid, hfin_ok⟩ := hfin_raw
  dsimp only at lg_mid hval_fin_l hlab_mid hsurv_mid hfin_ok
  have hst1_l : st1.length = s.M.F := lg_mid.len_t1
  have hst2_l : st2.length = s.M.F := lg_mid.len_dead
  have hvf_lt : ∀ i < s.vFaces.length, s.vFaces.getD i 0 < s.M.F := fun i hi => by
    rw [hvf_eq ⟨i, hvf_len ▸ hi⟩]; exact (s.faces ⟨i, hvf_len ▸ hi⟩).2
  have hsurv_vf : ∀ i < s.vFaces.length,
      ∃ z < s.M.F, st2.getD z 0 = 0 ∧ s.faceId.getD z 0 = s.faceId.getD (s.vFaces.getD i 0) 0 := by
    intro i hi; rw [hvf_eq ⟨i, hvf_len ▸ hi⟩]; exact hsurv_mid ⟨i, hvf_len ▸ hi⟩
  have hlg_ex : ∃ lg : LiveGeom s.M.F t0 st1 t2 real st2 M_mid,
      ∀ i : Fin M_mid.F, labCode (M_mid.lab i) = st3.getD (lg.equiv i).1.1 0 :=
    ⟨lg_mid, hlab_mid⟩
  sep_step -- p0 := work
  sep_step with h_p1; subst h_p1
  sep_step with h_p2; subst h_p2
  sep_step with h_p3; subst h_p3
  sep_step with h_p4; subst h_p4
  sep_step with h_p5; subst h_p5
  sep_step with h_p6; subst h_p6
  sep_step with h_p7; subst h_p7
  sep_step with h_p8; subst h_p8
  sep_step with h_p9; subst h_p9
  sep_step with h_p10; subst h_p10
  sep_step with h_p11; subst h_p11
  sep_step with h_p12; subst h_p12
  sep_step with h_p13; subst h_p13
  sep_apply work14_unfold pW s.M.F t0 t1 t2 lab real dead0 s.newIdx0 s.vis s.q s.eList s.orbLo s.orbHi s.faceId s.surv0
  sep_step from ⟨s.M.F, t0, t1, t2, real, dead0, lab, s.q, s.eList, s.orbLo, s.orbHi, s.eCnt, 0⟩ -- applyP
  rw [hst]
  dsimp only
  sep_step from ⟨s.M.F, t0, st1, t2, st3, real, st2, s.newIdx0, s.out0, M_mid⟩
    with hM1_le hidx'_l hidx'_get hiso_ex hnf_eq -- compactP
  subst hnf_eq
  sep_step from ⟨s.M.F, st2, newIdx, s.faceId, s.surv0, s.vFaces⟩
    with _ hsurv'_l hvf'_l hremap_post -- remapP
  have hremap' : ∀ i (hi : i < s.b), ∃ z < s.M.F, st2.getD z 0 = 0 ∧
      s.faceId.getD z 0 = s.faceId.getD (s.faces ⟨i, hi⟩).1 0 ∧ vFaces'.getD i 0 = newIdx.getD z 0 := by
    intro i hi
    have h := hremap_post i (hvf_len.symm ▸ hi)
    rwa [hvf_eq ⟨i, hi⟩] at h
  obtain ⟨hM1_val, hM1_le', hχ1, hor1, hnode1, hadj1, hV1, hfaces1_ex⟩ :=
    hfin_ok M_out newIdx vFaces' hiso_ex (hvf'_l.trans hvf_len) hremap'
  have hvf'_b : vFaces'.length = s.b := hvf'_l.trans hvf_len
  sep_apply (work14_unfold pW s.M.F t0 st1 t2 st3 real st2 newIdx s.vis s.q s.eList s.orbLo s.orbHi s.faceId surv').symm
  sep_apply work14_le_block (p := pW) (F := s.M.F) ht0_l hst1_l ht2_l hval_fin_l hrl_l
    hst2_l hidx'_l hvis_len hq_l he_l hlo_l hhi_l hfid_len hsurv'_l
  clear hfin_ok hremap' hremap_post hiso_ex hidx'_get hsurv_vf hsurv_mid hlab_mid hlg_ex
    hok hbd hchain hq_lt hlt02 hseed_cl hseed_lab hseed_kind hf hfid_sf hfid_lt hvf_lt
    hfaces_disj hω_app hω_nd hM hvf_eq hst
  sep_run
  rw [hvf_len]; clear * -; omega

/-- Complete Pass 1 (primal contraction): calls `mapPass1Setup` then `mapPass1Finish`. -/
wram_def mapPass1 (setupP finishP : ℕ) (F, b, mapIn, mapOut, vFaces, work) {
  eCnt := setupP(F, mapIn, work)
  nf := finishP(F, b, mapOut, vFaces, work, eCnt)
  return nf
}

/-- Input bundle for `mapPass1`. -/
structure MapPass1Input where
  M : BaseMap
  b : ℕ
  faces : Fin b → Fin M.F
  ωs : Fin b → List ℕ
  vFaces : List ℕ

/-- Specification for `mapPass1`. -/
def mapPass1Spec (w : ℕ) : Spec MapPass1Input where
  pre := fun s args => ⨆ (pIn : ℕ) (pOut : ℕ) (pVF : ℕ) (pW : ℕ),
    ⌜args = [s.M.F, s.b, pIn, pOut, pVF, pW] ∧ s.M.IsValid ∧
      (∀ i : Fin s.b, (s.ωs i).Nodup) ∧
      (∀ i : Fin s.b, s.M.AppearsAround (s.faces i) (s.ωs i)) ∧
      (∀ i j : Fin s.b, i ≠ j → ¬ s.M.SameFace (s.faces i) (s.faces j)) ∧
      s.vFaces.length = s.b ∧ (∀ i : Fin s.b, s.vFaces.getD i.1 0 = (s.faces i).1) ∧
      pIn + (1 + 5 * s.M.F) < 2 ^ w ∧ pOut + (1 + 5 * s.M.F) < 2 ^ w ∧
      pW + 14 * s.M.F < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list pIn s.M.encode * Assn.block pOut (1 + 5 * s.M.F) *
    Assn.list pVF s.vFaces * Assn.block pW (14 * s.M.F)
  post := fun s args nf => ⨆ (pIn : ℕ) (pOut : ℕ) (pVF : ℕ) (pW : ℕ)
      (M1 : BaseMap) (vFaces1 : List ℕ),
    ⌜args = [s.M.F, s.b, pIn, pOut, pVF, pW] ∧ nf = M1.F ∧
      M1.IsValid ∧ M1.F ≤ s.M.F ∧
      M1.eulerChar = s.M.eulerChar ∧ (M1.IsOrientable ↔ s.M.IsOrientable) ∧
      (∀ v, M1.IsNode v ↔ s.M.IsNode v) ∧ (∀ u v, M1.BaseAdj u v ↔ s.M.BaseAdj u v) ∧
      (4 < M1.F → Nat.card (Quot M1.vStep) ≤ 1 ∨ ∀ z : Fin M1.F, M1.lab z ≠ none) ∧
      vFaces1.length = s.b ∧
      (∃ faces1 : Fin s.b → Fin M1.F,
        (∀ i : Fin s.b, (faces1 i).1 = vFaces1.getD i.1 0) ∧
        (∀ i : Fin s.b, M1.AppearsAround (faces1 i) (s.ωs i)) ∧
        (∀ i j : Fin s.b, i ≠ j → ¬ M1.SameFace (faces1 i) (faces1 j)))⌝ *
    Assn.list pIn s.M.encode *
    Assn.list pOut M1.encode * Assn.block (pOut + (1 + 5 * M1.F)) (5 * (s.M.F - M1.F)) *
    Assn.list pVF vFaces1 * Assn.block pW (14 * s.M.F)

private lemma block_to_list (p n : ℕ) :
    Assn.block p n ≤ ⨆ l : List ℕ, ⌜l.length = n⌝ * Assn.list p l := le_rfl

theorem mapPass1_meets {w : ℕ} {p : Program} {f setupP finishP : ℕ}
    (hp : p.procs[f]? = some (mapPass1 setupP finishP))
    (hsetup : Meets w p setupP ((mapPass1SetupSpec w).withCost fun s _ => 1400 * s.M.F + 1000))
    (hfinish : Meets w p finishP ((mapPass1FinishSpec w).withCost fun s _ => 1300 * s.M.F + 60 * s.b + 600)) :
    Meets w p f ((mapPass1Spec w).withCost fun s _ => 2800 * s.M.F + 70 * s.b + 1700) := by
  sep_enter s with hM hω_nd hω_app hfaces_disj hvf_len hvf_eq hIn_fit hOut_fit hW_fit hw4
  sep_apply block_to_list pOut (1 + 5 * s.M.F)
  sep_step from ⟨s.M⟩
    with hidx0_l hvis_l hdummy_l hfid_l hfid_lt hfid_sf hfor_ex
  sep_step from ⟨s.M, s.b, s.faces, s.ωs, s.vFaces, l, newIdx0, vis', q', eList', orbLo', orbHi', faceId, dummy, eCnt⟩
    with hM1_val hM1_le hχ1 hor1 hnode1 hadj1 hV1 hvf1_l hfaces1_ex hnf_eq
  subst hnf_eq
  sep_run

/-! ## 4. Pass 2 Word-RAM procedures (`mapPass2Setup`, `mapPass2Finish`, `mapPass2`) -/

/-- Pass-2 setup: load `M.encode`, zero `dead`, label faces into `curFace` (`p12`), zero `vis`,
seed all marked vortex faces (`vFaces`) and real-edge faces (`real ≠ 0`) with fallback flag `0`,
and compute the dual non-real BFS forest across `t2`. Returns `eCnt`. -/
wram_def mapPass2Setup (loadP fillP labelP seedVortP seedPredP floodP bfsP : ℕ)
    (F, b, mapIn, vFaces, work) {
  p0 := work
  p1 := p0 + F
  p2 := p1 + F
  p3 := p2 + F
  p4 := p3 + F
  p5 := p4 + F
  p6 := p5 + F
  p7 := p6 + F
  p8 := p7 + F
  p9 := p8 + F
  p10 := p9 + F
  p11 := p10 + F
  p12 := p11 + F
  p13 := p12 + F
  tmp := loadP(F, mapIn, p0, p1, p2, p3, p4)
  tmp := fillP(p5, F, 0)
  tmp := labelP(F, p0, p1, p7, p12, p8)
  tmp := fillP(p7, F, 0)
  tl := seedVortP(F, b, p0, p1, vFaces, p7, p13, p8, 0)
  tl := seedPredP(F, p0, p1, p4, p7, p13, p8, tl)
  if tl == 0 {
    tl := floodP(p0, p1, p7, p13, p8, 0, 0, 0)
  }
  eCnt := bfsP(F, p0, p1, p2, p4, p7, p13, p8, tl, p9, p10, p11)
  return eCnt
}

/-- Input bundle for `mapPass2Setup`. -/
structure MapPass2SetupInput where
  M : BaseMap
  b : ℕ
  faces : Fin b → Fin M.F
  vFaces : List ℕ

/-- Specification for `mapPass2Setup`. -/
def mapPass2SetupSpec (w : ℕ) : Spec MapPass2SetupInput where
  pre := fun s args => ⨆ (pIn : ℕ) (pVF : ℕ) (pW : ℕ),
    ⌜args = [s.M.F, s.b, pIn, pVF, pW] ∧ s.M.IsValid ∧
      s.vFaces.length = s.b ∧ (∀ i : Fin s.b, s.vFaces.getD i.1 0 = (s.faces i).1) ∧
      pIn + (1 + 5 * s.M.F) < 2 ^ w ∧ pW + 14 * s.M.F < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list pIn s.M.encode * Assn.list pVF s.vFaces *
    Assn.block pW (14 * s.M.F)
  post := fun s args eCnt => ⨆ (pIn : ℕ) (pVF : ℕ) (pW : ℕ) (newIdx0 : List ℕ)
      (vis' : List ℕ) (q' : List ℕ) (eList' : List ℕ) (orbLo' : List ℕ) (orbHi' : List ℕ)
      (faceId : List ℕ) (dummy : List ℕ),
    let t0 := List.ofFn fun j : Fin s.M.F => (s.M.t0 j : ℕ)
    let t1 := List.ofFn fun j : Fin s.M.F => (s.M.t1 j : ℕ)
    let t2 := List.ofFn fun j : Fin s.M.F => (s.M.t2 j : ℕ)
    let lab := List.ofFn fun j : Fin s.M.F => labCode (s.M.lab j)
    let real := List.ofFn fun j : Fin s.M.F => (s.M.real j).toNat
    ⌜args = [s.M.F, s.b, pIn, pVF, pW] ∧
      newIdx0.length = s.M.F ∧
      vis'.length = s.M.F ∧ dummy.length = s.M.F ∧ faceId.length = s.M.F ∧
      (∀ z < s.M.F, faceId.getD z 0 < s.M.F) ∧
      (∀ a b : Fin s.M.F, faceId.getD a.1 0 = faceId.getD b.1 0 ↔ s.M.SameFace a b) ∧
      (∃ tl0,
        ForestData s.M.F t0 t1 t2 real tl0 q' eList' orbLo' orbHi' eCnt ∧
        (∀ a b : Fin s.M.F, s.M.SameFace a b → (a.1 ∈ q'.take tl0 ↔ b.1 ∈ q'.take tl0)) ∧
        (∀ i : Fin s.b, (s.faces i).1 ∈ q'.take tl0) ∧
        ((∀ z : Fin s.M.F, z.1 ∈ q'.take tl0 →
          (∃ i : Fin s.b, s.M.SameFace (s.faces i) z) ∨ (∃ w : Fin s.M.F, s.M.SameFace z w ∧ s.M.real w = true)) ∨
          (∀ a b : Fin s.M.F, a.1 ∈ q'.take tl0 → b.1 ∈ q'.take tl0 → s.M.SameFace a b)))⌝ *
    Assn.list pIn s.M.encode * Assn.list pVF s.vFaces *
    work14Assn pW s.M.F t0 t1 t2 lab real (List.replicate s.M.F 0) newIdx0
      vis' q' eList' orbLo' orbHi' faceId dummy

set_option maxHeartbeats 2400000 in
theorem mapPass2Setup_meets {w : ℕ} {p : Program}
    {f loadP fillP labelP seedVortP seedPredP floodP bfsP : ℕ}
    (hp : p.procs[f]? = some (mapPass2Setup loadP fillP labelP seedVortP seedPredP floodP bfsP))
    (hload : Meets w p loadP ((mapLoadEncSpec w).withCost fun s _ => 100 * s.M.F + 150))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hlabel : Meets w p labelP ((mapLabelOrbitsSpec w).withCost fun s _ => 350 * s.F + 180))
    (hseedV : Meets w p seedVortP (mapSeedVorticesSpec w))
    (hseedP : Meets w p seedPredP (mapSeedPredSpec w))
    (hflood : Meets w p floodP (mapFloodOrbitSpec w))
    (hbfs : Meets w p bfsP (mapBfsForestSpec w)) :
    Meets w p f ((mapPass2SetupSpec w).withCost fun s _ => 1600 * s.M.F + 180 * s.b + 1200) := by
  sep_enter s with hM hvf_len hvf_eq hIn_fit hW_fit hw4
  have hF_pos : 0 < s.M.F := hM.1.1.1
  obtain ⟨hw1, hF_fit, h0_fit, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hp13⟩ :=
    work14_fits hW_fit hw4
  obtain ⟨hlt_all, hinv_all⟩ := baseMap_arr_facts hM
  set t0 := List.ofFn fun j : Fin s.M.F => (s.M.t0 j : ℕ)
  set t1 := List.ofFn fun j : Fin s.M.F => (s.M.t1 j : ℕ)
  set t2 := List.ofFn fun j : Fin s.M.F => (s.M.t2 j : ℕ)
  set lab := List.ofFn fun j : Fin s.M.F => labCode (s.M.lab j)
  set real := List.ofFn fun j : Fin s.M.F => (s.M.real j).toNat
  have ht0_l : t0.length = s.M.F := by simp [t0]
  have ht1_l : t1.length = s.M.F := by simp [t1]
  have ht2_l : t2.length = s.M.F := by simp [t2]
  have hlb_l : lab.length = s.M.F := by simp [lab]
  have hrl_l : real.length = s.M.F := by simp [real]
  have hlt01 : ∀ i < s.M.F, t0.getD i 0 < s.M.F ∧ t1.getD i 0 < s.M.F := fun i hi => ⟨(hlt_all i hi).1, (hlt_all i hi).2.1⟩
  have hinv01 : ∀ i < s.M.F, t0.getD (t0.getD i 0) 0 = i ∧ t1.getD (t1.getD i 0) 0 = i := fun i hi => ⟨(hinv_all i hi).1, (hinv_all i hi).2.1⟩
  have hvf_lt : ∀ j < s.vFaces.length, s.vFaces.getD j 0 < s.M.F := fun j hj => by
    rw [hvf_eq ⟨j, hvf_len ▸ hj⟩]; exact (s.faces ⟨j, hvf_len ▸ hj⟩).2
  sep_step
  sep_step with h_p1; subst h_p1
  sep_step with h_p2; subst h_p2
  sep_step with h_p3; subst h_p3
  sep_step with h_p4; subst h_p4
  sep_step with h_p5; subst h_p5
  sep_step with h_p6; subst h_p6
  sep_step with h_p7; subst h_p7
  sep_step with h_p8; subst h_p8
  sep_step with h_p9; subst h_p9
  sep_step with h_p10; subst h_p10
  sep_step with h_p11; subst h_p11
  sep_step with h_p12; subst h_p12
  sep_step with h_p13; subst h_p13
  sep_apply block_le_work14 pW s.M.F
  have h0 := wSlice_len h (k := 0) (by omega); have h1 := wSlice_len h (k := 1) (by omega)
  have h2 := wSlice_len h (k := 2) (by omega); have h3 := wSlice_len h (k := 3) (by omega)
  have h4 := wSlice_len h (k := 4) (by omega); have h5 := wSlice_len h (k := 5) (by omega)
  have h6 := wSlice_len h (k := 6) (by omega); have h7 := wSlice_len h (k := 7) (by omega)
  have h8 := wSlice_len h (k := 8) (by omega); have h9 := wSlice_len h (k := 9) (by omega)
  have h10 := wSlice_len h (k := 10) (by omega); have h11 := wSlice_len h (k := 11) (by omega)
  have h12 := wSlice_len h (k := 12) (by omega); have h13 := wSlice_len h (k := 13) (by omega)
  sep_apply work14_unfold pW s.M.F (wSlice l 0 s.M.F) (wSlice l 1 s.M.F) (wSlice l 2 s.M.F)
    (wSlice l 3 s.M.F) (wSlice l 4 s.M.F) (wSlice l 5 s.M.F) (wSlice l 6 s.M.F) (wSlice l 7 s.M.F)
    (wSlice l 8 s.M.F) (wSlice l 9 s.M.F) (wSlice l 10 s.M.F) (wSlice l 11 s.M.F) (wSlice l 12 s.M.F)
    (wSlice l 13 s.M.F)
  sep_step from ⟨s.M, wSlice l 0 s.M.F, wSlice l 1 s.M.F, wSlice l 2 s.M.F, wSlice l 3 s.M.F, wSlice l 4 s.M.F⟩ -- loadP
  sep_step from (wSlice l 5 s.M.F, 0) -- fill(dead, F, 0)
  rw [h5]
  sep_step from ⟨s.M.F, t0, t1, wSlice l 7 s.M.F, wSlice l 12 s.M.F, wSlice l 8 s.M.F⟩ with hvis1_l hfid_l hq1_l hfid_lt hfid_orb -- labelP
  have hfid_sf : ∀ a b : Fin s.M.F, val'.getD a.1 0 = val'.getD b.1 0 ↔ s.M.SameFace a b := fun a b =>
    (hfid_orb a b).trans (sameOrb_face_iff s.M.toMap a b)
  sep_step from (vis', 0) <;> try exact hvis1_l.symm -- fill(vis, F, 0)
  rw [hvis1_l]
  have hgood0 : FloodQueueGood s.M.F (List.replicate s.M.F 0) q' 0 := floodQueueGood_zero' hq1_l
  have hcl0 : ∀ i < s.M.F, (List.replicate s.M.F 0).getD i 0 ≠ 0 →
      (List.replicate s.M.F 0).getD (t0.getD i 0) 0 ≠ 0 ∧ (List.replicate s.M.F 0).getD (t1.getD i 0) 0 ≠ 0 :=
    fun i _ h => absurd (replicate_zero_getD s.M.F i) h
  sep_step from ⟨s.M.F, t0, t1, s.vFaces, List.replicate s.M.F 0, wSlice l 13 s.M.F, q', 0⟩
    with _ htl1_ge hgood1 hval1_l hcl1 hvo1 hdv1 hos1 -- seedVortP
  sep_step from ⟨s.M.F, t0, t1, real, vis'_1, val'_1, q'_1, tl⟩
    with htl2_ge hgood2 hval2_l hqp2 hcl2 hvo2 hdp2 hos2 -- seedPredP
  have hdv1' : ∀ j < s.b, vis'_1.getD (s.vFaces.getD j 0) 0 ≠ 0 := fun j hj => hdv1 j (hvf_len.symm ▸ hj)
  have hos1' : ∀ a : Fin s.M.F, vis'_1.getD a.1 0 ≠ 0 →
      (List.replicate s.M.F 0).getD a.1 0 ≠ 0 ∨
      ∃ (j : Fin s.b) (hj : s.vFaces.getD j.1 0 < s.M.F),
        SameOrb s.M.F t0 t1 ⟨s.vFaces.getD j.1 0, hj⟩ a := by
    intro a ha
    rcases hos1 a ha with h0 | ⟨j, hj, horb⟩
    · exact Or.inl h0
    · exact Or.inr ⟨⟨j.1, hvf_len ▸ j.2⟩, hj, horb⟩
  obtain ⟨hs_faces, hs_real, hs_pos, hs_zero⟩ :=
    pass2_seed_facts hM hvf_len hvf_eq hgood2 hvo2 hdv1' hos1' hdp2 hos2
  sep_step -- if tl == 0
  · subst hcond
    have h0_vis : vis'_2.getD 0 0 = 0 := by
      by_contra hne; have hmem := (hgood2.2.2.2.2.2 0 hF_pos).mp hne; simp at hmem
    sep_step from ⟨s.M.F, t0, t1, vis'_2, val'_2, q'_2, 0, 0, 0⟩
      with htl_fb_pos hgood_fb hval_fb_l hqp_fb hvo_fb hvalo_fb hvaln_fb hnew_fb hcl_fb -- floodP(0)
    obtain ⟨hb0, hreal0⟩ := hs_zero rfl
    have hseed_fb_faces : ∀ i : Fin s.b, vis'_3.getD (s.faces i).1 0 ≠ 0 :=
      fun i => absurd i.2 (by omega)
    have hseed_fb_real : ∀ z : Fin s.M.F, s.M.real z = true → vis'_3.getD z.1 0 ≠ 0 :=
      fun z hz => by rw [hreal0 z] at hz; cases hz
    have hseed_fb_same : ∀ a b : Fin s.M.F, vis'_3.getD a.1 0 ≠ 0 → vis'_3.getD b.1 0 ≠ 0 →
        s.M.SameFace a b := by
      intro a b ha hb
      have hma : a.1 ∈ (q'_3.drop 0).take (tl_1 - 0) := by
        simpa using (hgood_fb.2.2.2.2.2 a.1 a.2).mp ha
      have hmb : b.1 ∈ (q'_3.drop 0).take (tl_1 - 0) := by
        simpa using (hgood_fb.2.2.2.2.2 b.1 b.2).mp hb
      have h0a := (sameOrb_face_iff s.M.toMap ⟨0, hF_pos⟩ a).mp ((hnew_fb a hF_pos).mp hma)
      have h0b := (sameOrb_face_iff s.M.toMap ⟨0, hF_pos⟩ b).mp ((hnew_fb b hF_pos).mp hmb)
      exact h0a.symm.trans h0b
    sep_step from ⟨s.M.F, t0, t1, t2, real, vis'_3, val'_3, q'_3, tl_1, wSlice l 9 s.M.F, wSlice l 10 s.M.F, wSlice l 11 s.M.F⟩
      with hbfs_ex hbfs_step -- bfsP
    have hcomp := pass2_bfs_complete hM htl_fb_pos hcl_fb hgood_fb hseed_fb_faces hseed_fb_real
      (Or.inr hseed_fb_same) hbfs_ex hbfs_step
    have hvis_fin_l : vis'_4.length = s.M.F := by obtain ⟨_, h⟩ := hbfs_ex; exact h.good.1
    have hval_fin_l : val'_4.length = s.M.F := by obtain ⟨_, h⟩ := hbfs_ex; exact h.val_len
    have hex_tl0 : ∃ tl0, ForestData s.M.F t0 t1 t2 real tl0 q'_4 eList' orbLo' orbHi' eCnt ∧
        (∀ a b : Fin s.M.F, s.M.SameFace a b → (a.1 ∈ q'_4.take tl0 ↔ b.1 ∈ q'_4.take tl0)) ∧
        (∀ i : Fin s.b, (s.faces i).1 ∈ q'_4.take tl0) ∧
        ((∀ z : Fin s.M.F, z.1 ∈ q'_4.take tl0 →
          (∃ i : Fin s.b, s.M.SameFace (s.faces i) z) ∨ (∃ w : Fin s.M.F, s.M.SameFace z w ∧ s.M.real w = true)) ∨
          (∀ a b : Fin s.M.F, a.1 ∈ q'_4.take tl0 → b.1 ∈ q'_4.take tl0 → s.M.SameFace a b)) :=
      ⟨tl_1, hcomp⟩
    have htl_fb_le : tl_1 ≤ s.M.F := hgood_fb.2.2.1
    clear hbfs_ex hbfs_step hcomp hseed_fb_faces hseed_fb_real hseed_fb_same hnew_fb hcl_fb hgood_fb
      hvo_fb hvalo_fb hvaln_fb hqp_fb hs_faces hs_real hs_pos hs_zero hgood2 hcl2 hvo2 hdp2 hos2
      hqp2 hgood1 hcl1 hvo1 hdv1 hdv1' hos1 hos1' hgood0 hcl0 hfid_orb hlt_all hinv_all hlt01 hinv01
      hvf_lt hvf_eq
    sep_apply (work14_unfold pW s.M.F t0 t1 t2 lab real (List.replicate s.M.F 0) (wSlice l 6 s.M.F)
      vis'_4 q'_4 eList' orbLo' orbHi' val' val'_4).symm
    refine se_ret_reg' (v := eCnt) rfl ?_
    dsimp only [Spec.withCost, mapPass2SetupSpec]
    sep_exists pIn, pVF, pW, (wSlice l 6 s.M.F), vis'_4, q'_4, eList', orbLo', orbHi', val', val'_4
    clear_value t0 t1 t2 lab real; rw [hvf_len]; clear * - htl_fb_le; omega
  · have htl_pos : 0 < tl_1 := Nat.pos_of_ne_zero hcond
    sep_step -- nop
    sep_step from ⟨s.M.F, t0, t1, t2, real, vis'_2, val'_2, q'_2, tl_1, wSlice l 9 s.M.F, wSlice l 10 s.M.F, wSlice l 11 s.M.F⟩
      with hbfs_ex hbfs_step -- bfsP
    have hcomp := pass2_bfs_complete hM htl_pos hcl2 hgood2 hs_faces hs_real
      (Or.inl (hs_pos htl_pos)) hbfs_ex hbfs_step
    have hvis_fin_l : vis'_3.length = s.M.F := by obtain ⟨_, h⟩ := hbfs_ex; exact h.good.1
    have hval_fin_l : val'_3.length = s.M.F := by obtain ⟨_, h⟩ := hbfs_ex; exact h.val_len
    have hex_tl0 : ∃ tl0, ForestData s.M.F t0 t1 t2 real tl0 q'_3 eList' orbLo' orbHi' eCnt ∧
        (∀ a b : Fin s.M.F, s.M.SameFace a b → (a.1 ∈ q'_3.take tl0 ↔ b.1 ∈ q'_3.take tl0)) ∧
        (∀ i : Fin s.b, (s.faces i).1 ∈ q'_3.take tl0) ∧
        ((∀ z : Fin s.M.F, z.1 ∈ q'_3.take tl0 →
          (∃ i : Fin s.b, s.M.SameFace (s.faces i) z) ∨ (∃ w : Fin s.M.F, s.M.SameFace z w ∧ s.M.real w = true)) ∨
          (∀ a b : Fin s.M.F, a.1 ∈ q'_3.take tl0 → b.1 ∈ q'_3.take tl0 → s.M.SameFace a b)) :=
      ⟨tl_1, hcomp⟩
    have htl2_le : tl_1 ≤ s.M.F := hgood2.2.2.1
    clear hbfs_ex hbfs_step hcomp hs_faces hs_real hs_pos hs_zero hgood2 hcl2 hvo2 hdp2 hos2
      hqp2 hgood1 hcl1 hvo1 hdv1 hdv1' hos1 hos1' hgood0 hcl0 hfid_orb hlt_all hinv_all hlt01 hinv01
      hvf_lt hvf_eq
    sep_apply (work14_unfold pW s.M.F t0 t1 t2 lab real (List.replicate s.M.F 0) (wSlice l 6 s.M.F)
      vis'_3 q'_3 eList' orbLo' orbHi' val' val'_3).symm
    refine se_ret_reg' (v := eCnt) rfl ?_
    dsimp only [Spec.withCost, mapPass2SetupSpec]
    sep_exists pIn, pVF, pW, (wSlice l 6 s.M.F), vis'_3, q'_3, eList', orbLo', orbHi', val', val'_3
    clear_value t0 t1 t2 lab real; rw [hvf_len]; clear * - htl2_le; omega

/-- Pass-2 finish: apply the dual forest (`mode = 1`, updating `curFace` in `p12`), compact into
`mapOut`, and remap `vFaces` using `curFace`. -/
wram_def mapPass2Finish (applyP compactP remapP : ℕ) (F, b, mapOut, vFaces, work, eCnt) {
  p0 := work
  p1 := p0 + F
  p2 := p1 + F
  p3 := p2 + F
  p4 := p3 + F
  p5 := p4 + F
  p6 := p5 + F
  p7 := p6 + F
  p8 := p7 + F
  p9 := p8 + F
  p10 := p9 + F
  p11 := p10 + F
  p12 := p11 + F
  p13 := p12 + F
  alive := applyP(F, p0, p1, p2, p5, p12, p8, p9, p10, p11, eCnt, 1)
  nf := compactP(F, p0, p1, p2, p3, p4, p5, p6, mapOut)
  tmp := remapP(F, b, p5, p6, p12, p13, vFaces)
  return nf
}

/-- Input bundle for `mapPass2Finish`. -/
structure MapPass2FinishInput where
  M : BaseMap
  b : ℕ
  faces : Fin b → Fin M.F
  ωs : Fin b → List ℕ
  vFaces : List ℕ
  out0 : List ℕ
  newIdx0 : List ℕ
  vis : List ℕ
  q : List ℕ
  eList : List ℕ
  orbLo : List ℕ
  orbHi : List ℕ
  faceId : List ℕ
  surv0 : List ℕ
  eCnt : ℕ

/-- Specification for `mapPass2Finish`. -/
def mapPass2FinishSpec (w : ℕ) : Spec MapPass2FinishInput where
  pre := fun s args => ⨆ (pOut : ℕ) (pVF : ℕ) (pW : ℕ),
    let t0 := List.ofFn fun j : Fin s.M.F => (s.M.t0 j : ℕ)
    let t1 := List.ofFn fun j : Fin s.M.F => (s.M.t1 j : ℕ)
    let t2 := List.ofFn fun j : Fin s.M.F => (s.M.t2 j : ℕ)
    let lab := List.ofFn fun j : Fin s.M.F => labCode (s.M.lab j)
    let real := List.ofFn fun j : Fin s.M.F => (s.M.real j).toNat
    ⌜args = [s.M.F, s.b, pOut, pVF, pW, s.eCnt] ∧ s.M.IsValid ∧
      (∀ i : Fin s.b, (s.ωs i).Nodup) ∧
      (∀ i : Fin s.b, s.M.AppearsAround (s.faces i) (s.ωs i)) ∧
      (∀ i j : Fin s.b, i ≠ j → ¬ s.M.SameFace (s.faces i) (s.faces j)) ∧
      s.vFaces.length = s.b ∧ (∀ i : Fin s.b, s.vFaces.getD i.1 0 = (s.faces i).1) ∧
      s.out0.length = 1 + 5 * s.M.F ∧
      s.newIdx0.length = s.M.F ∧ s.vis.length = s.M.F ∧ s.faceId.length = s.M.F ∧ s.surv0.length = s.M.F ∧
      (∀ z < s.M.F, s.faceId.getD z 0 < s.M.F) ∧
      (∀ a b : Fin s.M.F, s.faceId.getD a.1 0 = s.faceId.getD b.1 0 ↔ s.M.SameFace a b) ∧
      (∃ tl0,
        ForestData s.M.F t0 t1 t2 real tl0 s.q s.eList s.orbLo s.orbHi s.eCnt ∧
        (∀ a b : Fin s.M.F, s.M.SameFace a b → (a.1 ∈ s.q.take tl0 ↔ b.1 ∈ s.q.take tl0)) ∧
        (∀ i : Fin s.b, (s.faces i).1 ∈ s.q.take tl0) ∧
        ((∀ z : Fin s.M.F, z.1 ∈ s.q.take tl0 →
          (∃ i : Fin s.b, s.M.SameFace (s.faces i) z) ∨ (∃ w : Fin s.M.F, s.M.SameFace z w ∧ s.M.real w = true)) ∨
          (∀ a b : Fin s.M.F, a.1 ∈ s.q.take tl0 → b.1 ∈ s.q.take tl0 → s.M.SameFace a b))) ∧
      pOut + (1 + 5 * s.M.F) < 2 ^ w ∧ pW + 14 * s.M.F < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list pOut s.out0 * Assn.list pVF s.vFaces *
    work14Assn pW s.M.F t0 t1 t2 lab real (List.replicate s.M.F 0) s.newIdx0
      s.vis s.q s.eList s.orbLo s.orbHi s.faceId s.surv0
  post := fun s args nf => ⨆ (pOut : ℕ) (pVF : ℕ) (pW : ℕ)
      (M2 : BaseMap) (vFaces2 : List ℕ),
    ⌜args = [s.M.F, s.b, pOut, pVF, pW, s.eCnt] ∧ nf = M2.F ∧
      M2.IsValid ∧ M2.F ≤ s.M.F ∧
      M2.eulerChar = s.M.eulerChar ∧ (M2.IsOrientable ↔ s.M.IsOrientable) ∧
      (∀ v, M2.IsNode v ↔ s.M.IsNode v) ∧ (∀ u v, M2.BaseAdj u v ↔ s.M.BaseAdj u v) ∧
      Nat.card (Quot M2.vStep) = Nat.card (Quot s.M.vStep) ∧
      ((∀ z : Fin s.M.F, s.M.lab z ≠ none) → ∀ z : Fin M2.F, M2.lab z ≠ none) ∧
      vFaces2.length = s.b ∧
      (∃ faces2 : Fin s.b → Fin M2.F,
        (∀ i : Fin s.b, (faces2 i).1 = vFaces2.getD i.1 0) ∧
        (∀ i : Fin s.b, M2.AppearsAround (faces2 i) (s.ωs i)) ∧
        (∀ i j : Fin s.b, i ≠ j → ¬ M2.SameFace (faces2 i) (faces2 j)) ∧
        (4 < M2.F → Nat.card (Quot M2.fStep) ≤ 1 ∨
          ∀ z : Fin M2.F, (∃ i : Fin s.b, M2.SameFace (faces2 i) z) ∨
            (∃ w : Fin M2.F, M2.SameFace z w ∧ M2.real w = true)))⌝ *
    Assn.list pOut M2.encode * Assn.block (pOut + (1 + 5 * M2.F)) (5 * (s.M.F - M2.F)) *
    Assn.list pVF vFaces2 * Assn.block pW (14 * s.M.F)

set_option maxHeartbeats 1200000 in
theorem mapPass2Finish_meets {w : ℕ} {p : Program} {f applyP compactP remapP : ℕ}
    (hp : p.procs[f]? = some (mapPass2Finish applyP compactP remapP))
    (happly : Meets w p applyP ((mapApplyForestSpec w).withCost fun s _ => 780 * s.F + 80))
    (hcompact : Meets w p compactP ((mapCompactSpec w).withCost fun s _ => 380 * s.F + 300))
    (hremap : Meets w p remapP ((mapRemapFacesSpec w).withCost fun s _ => 50 * s.F + 50 * s.vFaces0.length + 50)) :
    Meets w p f ((mapPass2FinishSpec w).withCost fun s _ => 1300 * s.M.F + 60 * s.b + 600) := by
  sep_enter s with hM hω_nd hω_app hfaces_disj hvf_len hvf_eq hout_len hidx_len hvis_len hfid_len
    hsurv_len hfid_lt hfid_sf hfor_ex hOut_fit hW_fit hw4
  obtain ⟨tl0, hf, hseed_cl, hseed_faces, hseed_kind⟩ := hfor_ex
  obtain ⟨hw1, hF_fit, _, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hp13⟩ :=
    work14_fits hW_fit hw4
  set t0 := List.ofFn fun j : Fin s.M.F => (s.M.t0 j : ℕ)
  set t1 := List.ofFn fun j : Fin s.M.F => (s.M.t1 j : ℕ)
  set t2 := List.ofFn fun j : Fin s.M.F => (s.M.t2 j : ℕ)
  set lab := List.ofFn fun j : Fin s.M.F => labCode (s.M.lab j)
  set real := List.ofFn fun j : Fin s.M.F => (s.M.real j).toNat
  set dead0 := List.replicate s.M.F 0
  have ht0_l : t0.length = s.M.F := by simp [t0]
  have ht1_l : t1.length = s.M.F := by simp [t1]
  have ht2_l : t2.length = s.M.F := by simp [t2]
  have hlb_l : lab.length = s.M.F := by simp [lab]
  have hrl_l : real.length = s.M.F := by simp [real]
  have hdead0_l : dead0.length = s.M.F := by simp [dead0]
  have hq_l := hf.q_len; have he_l := hf.eList_len; have hlo_l := hf.orbLo_len; have hhi_l := hf.orbHi_len
  have heCnt_le := hf.eCnt_le
  have hlt02 : ∀ i < s.M.F, t0.getD i 0 < s.M.F ∧ t2.getD i 0 < s.M.F := fun i hi =>
    ⟨((baseMap_arr_facts hM).1 i hi).1, ((baseMap_arr_facts hM).1 i hi).2.2⟩
  have hq_lt := hf.q_lt
  have hbd := hf.slice_bounds
  have hchain : ∀ k, k + 1 < s.eCnt → s.orbHi.getD k 0 ≤ s.orbLo.getD (k + 1) 0 :=
    fun k hk => le_of_eq (hf.slice_chain k hk).symm
  have hok := pass2_apply_pre hM hω_nd hω_app hfaces_disj hfid_len hfid_lt hfid_sf
    hf hseed_cl hseed_faces hseed_kind
  have hfin_raw := pass2_finish_correct hM hω_nd hω_app hfaces_disj hfid_len hfid_lt hfid_sf
    hf hseed_cl hseed_faces hseed_kind
  dsimp only at hfin_raw
  rcases hst : applyForestState t0 t1 t2 dead0 s.faceId s.q s.eList s.orbLo s.orbHi 1 s.M.F s.eCnt
    with ⟨st1, st2, st3, st4⟩
  rw [hst] at hfin_raw
  obtain ⟨M_mid, lg_mid, hval_fin_l, hval_fin_lt, hlab_mid, hsurv_mid, hfin_ok⟩ := hfin_raw
  dsimp only at lg_mid hval_fin_l hval_fin_lt hlab_mid hsurv_mid hfin_ok
  have hst1_l : st1.length = s.M.F := lg_mid.len_t1
  have hst2_l : st2.length = s.M.F := lg_mid.len_dead
  have hvf_lt : ∀ i < s.vFaces.length, s.vFaces.getD i 0 < s.M.F := fun i hi => by
    rw [hvf_eq ⟨i, hvf_len ▸ hi⟩]; exact (s.faces ⟨i, hvf_len ▸ hi⟩).2
  have hsurv_vf : ∀ i < s.vFaces.length,
      ∃ z < s.M.F, st2.getD z 0 = 0 ∧ st3.getD z 0 = st3.getD (s.vFaces.getD i 0) 0 := by
    intro i hi; rw [hvf_eq ⟨i, hvf_len ▸ hi⟩]; exact hsurv_mid ⟨i, hvf_len ▸ hi⟩
  have hlg_ex : ∃ lg : LiveGeom s.M.F t0 st1 t2 real st2 M_mid,
      ∀ i : Fin M_mid.F, labCode (M_mid.lab i) = lab.getD (lg.equiv i).1.1 0 :=
    ⟨lg_mid, hlab_mid⟩
  sep_step -- p0 := work
  sep_step with h_p1; subst h_p1
  sep_step with h_p2; subst h_p2
  sep_step with h_p3; subst h_p3
  sep_step with h_p4; subst h_p4
  sep_step with h_p5; subst h_p5
  sep_step with h_p6; subst h_p6
  sep_step with h_p7; subst h_p7
  sep_step with h_p8; subst h_p8
  sep_step with h_p9; subst h_p9
  sep_step with h_p10; subst h_p10
  sep_step with h_p11; subst h_p11
  sep_step with h_p12; subst h_p12
  sep_step with h_p13; subst h_p13
  sep_apply work14_unfold pW s.M.F t0 t1 t2 lab real dead0 s.newIdx0 s.vis s.q s.eList s.orbLo s.orbHi s.faceId s.surv0
  sep_step from ⟨s.M.F, t0, t1, t2, real, dead0, s.faceId, s.q, s.eList, s.orbLo, s.orbHi, s.eCnt, 1⟩ -- applyP
  rw [hst]
  dsimp only
  sep_step from ⟨s.M.F, t0, st1, t2, lab, real, st2, s.newIdx0, s.out0, M_mid⟩
    with hM2_le hidx'_l hidx'_get hiso_ex hnf_eq -- compactP
  subst hnf_eq
  sep_step from ⟨s.M.F, st2, newIdx, st3, s.surv0, s.vFaces⟩
    with _ hsurv'_l hvf'_l hremap_post -- remapP
  have hremap' : ∀ i (hi : i < s.b), ∃ z < s.M.F, st2.getD z 0 = 0 ∧
      st3.getD z 0 = st3.getD (s.faces ⟨i, hi⟩).1 0 ∧ vFaces'.getD i 0 = newIdx.getD z 0 := by
    intro i hi
    have h := hremap_post i (hvf_len.symm ▸ hi)
    rwa [hvf_eq ⟨i, hi⟩] at h
  obtain ⟨hM2_val, hM2_le', hχ2, hor2, hnode2, hadj2, hVcard2, hall_lab2, hfaces2_ex⟩ :=
    hfin_ok M_out newIdx vFaces' hiso_ex (hvf'_l.trans hvf_len) hremap'
  have hvf'_b : vFaces'.length = s.b := hvf'_l.trans hvf_len
  sep_apply (work14_unfold pW s.M.F t0 st1 t2 lab real st2 newIdx s.vis s.q s.eList s.orbLo s.orbHi st3 surv').symm
  sep_apply work14_le_block (p := pW) (F := s.M.F) ht0_l hst1_l ht2_l hlb_l hrl_l
    hst2_l hidx'_l hvis_len hq_l he_l hlo_l hhi_l hval_fin_l hsurv'_l
  clear hfin_ok hremap' hremap_post hiso_ex hidx'_get hsurv_vf hsurv_mid hlab_mid hlg_ex
    hok hbd hchain hq_lt hlt02 hseed_cl hseed_faces hseed_kind hf hfid_sf hfid_lt hvf_lt
    hfaces_disj hω_app hω_nd hM hvf_eq hval_fin_lt hst
  sep_run
  rw [hvf_len]; clear * -; omega

/-- Complete Pass 2 (dual deletion): calls `mapPass2Setup` then `mapPass2Finish`. -/
wram_def mapPass2 (setupP finishP : ℕ) (F, b, mapIn, mapOut, vFaces, work) {
  eCnt := setupP(F, b, mapIn, vFaces, work)
  nf := finishP(F, b, mapOut, vFaces, work, eCnt)
  return nf
}

/-- Input bundle for `mapPass2`. -/
structure MapPass2Input where
  M : BaseMap
  b : ℕ
  faces : Fin b → Fin M.F
  ωs : Fin b → List ℕ
  vFaces : List ℕ

/-- Specification for `mapPass2`. -/
def mapPass2Spec (w : ℕ) : Spec MapPass2Input where
  pre := fun s args => ⨆ (pIn : ℕ) (pOut : ℕ) (pVF : ℕ) (pW : ℕ),
    ⌜args = [s.M.F, s.b, pIn, pOut, pVF, pW] ∧ s.M.IsValid ∧
      (∀ i : Fin s.b, (s.ωs i).Nodup) ∧
      (∀ i : Fin s.b, s.M.AppearsAround (s.faces i) (s.ωs i)) ∧
      (∀ i j : Fin s.b, i ≠ j → ¬ s.M.SameFace (s.faces i) (s.faces j)) ∧
      s.vFaces.length = s.b ∧ (∀ i : Fin s.b, s.vFaces.getD i.1 0 = (s.faces i).1) ∧
      pIn + (1 + 5 * s.M.F) < 2 ^ w ∧ pOut + (1 + 5 * s.M.F) < 2 ^ w ∧
      pW + 14 * s.M.F < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list pIn s.M.encode * Assn.block pOut (1 + 5 * s.M.F) *
    Assn.list pVF s.vFaces * Assn.block pW (14 * s.M.F)
  post := fun s args nf => ⨆ (pIn : ℕ) (pOut : ℕ) (pVF : ℕ) (pW : ℕ)
      (M2 : BaseMap) (vFaces2 : List ℕ),
    ⌜args = [s.M.F, s.b, pIn, pOut, pVF, pW] ∧ nf = M2.F ∧
      M2.IsValid ∧ M2.F ≤ s.M.F ∧
      M2.eulerChar = s.M.eulerChar ∧ (M2.IsOrientable ↔ s.M.IsOrientable) ∧
      (∀ v, M2.IsNode v ↔ s.M.IsNode v) ∧ (∀ u v, M2.BaseAdj u v ↔ s.M.BaseAdj u v) ∧
      Nat.card (Quot M2.vStep) = Nat.card (Quot s.M.vStep) ∧
      ((∀ z : Fin s.M.F, s.M.lab z ≠ none) → ∀ z : Fin M2.F, M2.lab z ≠ none) ∧
      vFaces2.length = s.b ∧
      (∃ faces2 : Fin s.b → Fin M2.F,
        (∀ i : Fin s.b, (faces2 i).1 = vFaces2.getD i.1 0) ∧
        (∀ i : Fin s.b, M2.AppearsAround (faces2 i) (s.ωs i)) ∧
        (∀ i j : Fin s.b, i ≠ j → ¬ M2.SameFace (faces2 i) (faces2 j)) ∧
        (4 < M2.F → Nat.card (Quot M2.fStep) ≤ 1 ∨
          ∀ z : Fin M2.F, (∃ i : Fin s.b, M2.SameFace (faces2 i) z) ∨
            (∃ w : Fin M2.F, M2.SameFace z w ∧ M2.real w = true)))⌝ *
    Assn.list pIn s.M.encode *
    Assn.list pOut M2.encode * Assn.block (pOut + (1 + 5 * M2.F)) (5 * (s.M.F - M2.F)) *
    Assn.list pVF vFaces2 * Assn.block pW (14 * s.M.F)

theorem mapPass2_meets {w : ℕ} {p : Program} {f setupP finishP : ℕ}
    (hp : p.procs[f]? = some (mapPass2 setupP finishP))
    (hsetup : Meets w p setupP ((mapPass2SetupSpec w).withCost fun s _ => 1600 * s.M.F + 180 * s.b + 1200))
    (hfinish : Meets w p finishP ((mapPass2FinishSpec w).withCost fun s _ => 1300 * s.M.F + 60 * s.b + 600)) :
    Meets w p f ((mapPass2Spec w).withCost fun s _ => 3000 * s.M.F + 260 * s.b + 1900) := by
  sep_enter s with hM hω_nd hω_app hfaces_disj hvf_len hvf_eq hIn_fit hOut_fit hW_fit hw4
  sep_apply block_to_list pOut (1 + 5 * s.M.F)
  sep_step from ⟨s.M, s.b, s.faces, s.vFaces⟩
    with hidx0_l hvis_l hdummy_l hfid_l hfid_lt hfid_sf hfor_ex
  sep_step from ⟨s.M, s.b, s.faces, s.ωs, s.vFaces, l, newIdx0, vis', q', eList', orbLo', orbHi', faceId, dummy, eCnt⟩
    with hM2_val hM2_le hχ2 hor2 hnode2 hadj2 hVcard2 hall_lab2 hvf2_l hfaces2_ex hnf_eq
  subst hnf_eq
  sep_run

/-! ## 5. Top-level two-pass `mapCompress` and Euler size bound -/

/-- Scratch size in words required by `mapCompress` for an input map with `F` flags:
`1 + 5 * F` for the Pass-1 intermediate map `buf1` plus `14 * F` working arrays. -/
def mapCompressSpace (F : ℕ) : ℕ := 19 * F + 1

/-- Two-pass linear-time `BaseMap` compression: runs `mapPass1` into `buf1 = scr` using
`work = scr + 1 + 5 * F`, then runs `mapPass2` from `buf1` into `mapOut`, returning `M'.F`. -/
wram_def mapCompress (pass1P pass2P : ℕ) (F, b, mapIn, mapOut, vFaces, scr) {
  work := scr + 1 + F + F + F + F + F
  nf1 := pass1P(F, b, mapIn, scr, vFaces, work)
  nf2 := pass2P(nf1, b, scr, mapOut, vFaces, work)
  return nf2
}

/-- Input bundle for `mapCompress`. -/
structure MapCompressInput where
  M : BaseMap
  b : ℕ
  faces : Fin b → Fin M.F
  ωs : Fin b → List ℕ
  vFaces : List ℕ

/-- Post-compression structural invariants of `M'` (preserving surface, nodes, real edges, vortex
faces, and satisfying both Pass-1 vertex and Pass-2 face compression conditions). -/
def MapCompressed (s : MapCompressInput) (M' : BaseMap) (vFaces' : List ℕ) : Prop :=
  M'.IsValid ∧ M'.F ≤ s.M.F ∧
  M'.eulerChar = s.M.eulerChar ∧ (M'.IsOrientable ↔ s.M.IsOrientable) ∧
  (∀ v, M'.IsNode v ↔ s.M.IsNode v) ∧ (∀ u v, M'.BaseAdj u v ↔ s.M.BaseAdj u v) ∧
  vFaces'.length = s.b ∧
  (4 < M'.F → Nat.card (Quot M'.vStep) ≤ 1 ∨ ∀ z : Fin M'.F, M'.lab z ≠ none) ∧
  ∃ faces' : Fin s.b → Fin M'.F,
    (∀ i : Fin s.b, (faces' i).1 = vFaces'.getD i.1 0) ∧
    (∀ i : Fin s.b, M'.AppearsAround (faces' i) (s.ωs i)) ∧
    (∀ i j : Fin s.b, i ≠ j → ¬ M'.SameFace (faces' i) (faces' j)) ∧
    (4 < M'.F → Nat.card (Quot M'.fStep) ≤ 1 ∨
      ∀ z : Fin M'.F, (∃ i : Fin s.b, M'.SameFace (faces' i) z) ∨
        (∃ w : Fin M'.F, M'.SameFace z w ∧ M'.real w = true))

/-- **Euler linear-size bound corollary (`mapCompressed_F_le`):**
Any map `M'` satisfying `MapCompressed s M' vFaces'` on a surface of Euler genus `2 - χ ≤ σ`,
with labeled vertices in `P`, real edges in `edges`, and `s.b ≤ σ` marked vortex faces has
`M'.F ≤ 4 * (P.card + 2 * edges.length + 2 * σ + 1)`. -/
theorem mapCompressed_F_le {s : MapCompressInput} {M' : BaseMap} {vFaces' : List ℕ}
    (hc : MapCompressed s M' vFaces') {σ : ℕ} (hgenus : 2 - s.M.eulerChar ≤ (σ : ℤ))
    {P : Finset ℕ} (hnodes : ∀ v, s.M.IsNode v → v ∈ P)
    {edges : List (ℕ × ℕ)} (hreal : ∀ u v, s.M.BaseAdj u v → ∃ e ∈ edges, Joins e u v)
    (hb : s.b ≤ σ) :
    M'.F ≤ 4 * (P.card + 2 * edges.length + 2 * σ + 1) := by
  by_cases hgt : 4 < M'.F
  · obtain ⟨hM', _, hχ, _, hnode, hadj, _, hV, faces', _, _, _, hF⟩ := hc
    exact compressed_F_le hM' (hχ.symm ▸ hgenus) (fun v hv => hnodes v ((hnode v).mp hv))
      (fun u v huv => hreal u v ((hadj u v).mp huv)) hb faces' (hV hgt) (hF hgt)
  · omega

/-- Specification for `mapCompress`. -/
def mapCompressSpec (w : ℕ) : Spec MapCompressInput where
  pre := fun s args => ⨆ (pIn : ℕ) (pOut : ℕ) (pVF : ℕ) (pScr : ℕ),
    ⌜args = [s.M.F, s.b, pIn, pOut, pVF, pScr] ∧ s.M.IsValid ∧
      (∀ i : Fin s.b, (s.ωs i).Nodup) ∧
      (∀ i : Fin s.b, s.M.AppearsAround (s.faces i) (s.ωs i)) ∧
      (∀ i j : Fin s.b, i ≠ j → ¬ s.M.SameFace (s.faces i) (s.faces j)) ∧
      s.vFaces.length = s.b ∧ (∀ i : Fin s.b, s.vFaces.getD i.1 0 = (s.faces i).1) ∧
      pIn + (1 + 5 * s.M.F) < 2 ^ w ∧ pOut + (1 + 5 * s.M.F) < 2 ^ w ∧
      pScr + mapCompressSpace s.M.F < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list pIn s.M.encode * Assn.block pOut (1 + 5 * s.M.F) *
    Assn.list pVF s.vFaces * Assn.block pScr (mapCompressSpace s.M.F)
  post := fun s args nf => ⨆ (pIn : ℕ) (pOut : ℕ) (pVF : ℕ) (pScr : ℕ)
      (M' : BaseMap) (vFaces' : List ℕ),
    ⌜args = [s.M.F, s.b, pIn, pOut, pVF, pScr] ∧ nf = M'.F ∧ MapCompressed s M' vFaces'⌝ *
    Assn.list pIn s.M.encode *
    Assn.list pOut M'.encode * Assn.block (pOut + (1 + 5 * M'.F)) (5 * (s.M.F - M'.F)) *
    Assn.list pVF vFaces' * Assn.block pScr (mapCompressSpace s.M.F)

private lemma block_split_scr (pScr F : ℕ) :
    Assn.block pScr (mapCompressSpace F) =
      Assn.block pScr (1 + 5 * F) * Assn.block (pScr + 1 + F + F + F + F + F) (14 * F) := by
  have h1 : mapCompressSpace F = (1 + 5 * F) + 14 * F := by unfold mapCompressSpace; omega
  have h2 : pScr + (1 + 5 * F) = pScr + 1 + F + F + F + F + F := by ring
  rw [h1, Assn.block_add, h2]

private lemma block_split_le (p a b : ℕ) (hab : a ≤ b) :
    Assn.block p b = Assn.block p a * Assn.block (p + a) (b - a) := by
  conv_lhs => rw [show b = a + (b - a) by omega]
  exact Assn.block_add p a (b - a)

private lemma block_merge_two (p a b : ℕ) :
    Assn.block p a * Assn.block (p + a) b = Assn.block p (a + b) :=
  (Assn.block_add p a b).symm

private lemma baseMap_encode_le_block (p : ℕ) (M : BaseMap) :
    Assn.list p M.encode ≤ Assn.block p (1 + 5 * M.F) := by
  apply Assn.list_le_block
  simp [BaseMap.encode, NodeMap.encode, Map.encode]; omega

theorem mapCompress_meets {w : ℕ} {p : Program} {f pass1P pass2P : ℕ}
    (hp : p.procs[f]? = some (mapCompress pass1P pass2P))
    (hp1 : Meets w p pass1P ((mapPass1Spec w).withCost fun s _ => 2800 * s.M.F + 70 * s.b + 1700))
    (hp2 : Meets w p pass2P ((mapPass2Spec w).withCost fun s _ => 3000 * s.M.F + 260 * s.b + 1900)) :
    Meets w p f ((mapCompressSpec w).withCost fun s _ => 6000 * s.M.F + 350 * s.b + 3800) := by
  sep_enter s with hM hω_nd hω_app hfaces_disj hvf_len hvf_eq hIn_fit hOut_fit hScr_fit hw4
  have hsp : mapCompressSpace s.M.F = 19 * s.M.F + 1 := rfl
  have hw1 : pScr + 1 < 2 ^ w := by omega
  have hw2 : pScr + 1 + s.M.F < 2 ^ w := by omega
  have hw3 : pScr + 1 + s.M.F + s.M.F < 2 ^ w := by omega
  have hw4' : pScr + 1 + s.M.F + s.M.F + s.M.F < 2 ^ w := by omega
  have hw5 : pScr + 1 + s.M.F + s.M.F + s.M.F + s.M.F < 2 ^ w := by omega
  have hw6 : pScr + 1 + s.M.F + s.M.F + s.M.F + s.M.F + s.M.F < 2 ^ w := by omega
  have hW_fit : pScr + 1 + s.M.F + s.M.F + s.M.F + s.M.F + s.M.F + 14 * s.M.F < 2 ^ w := by omega
  have hBuf_fit : pScr + (1 + 5 * s.M.F) < 2 ^ w := by omega
  sep_apply block_split_scr pScr s.M.F
  sep_step -- work := ...
  sep_step from ⟨s.M, s.b, s.faces, s.ωs, s.vFaces⟩
    with hM1_val hM1_le hχ1 hor1 hnode1 hadj1 hV1 hvf1_l hfaces1_ex hnf1_eq
  subst hnf1_eq
  obtain ⟨faces1, hfaces1_val, hfaces1_app, hfaces1_disj⟩ := hfaces1_ex
  have hvf1_eq : ∀ i : Fin s.b, vFaces1.getD i.1 0 = (faces1 i).1 := fun i => (hfaces1_val i).symm
  have hOut_split : 1 + 5 * M1.F ≤ 1 + 5 * s.M.F := by omega
  have hW_split : 14 * M1.F ≤ 14 * s.M.F := by omega
  sep_apply block_split_le pOut (1 + 5 * M1.F) (1 + 5 * s.M.F) hOut_split
  sep_apply block_split_le (pScr + 1 + s.M.F + s.M.F + s.M.F + s.M.F + s.M.F)
    (14 * M1.F) (14 * s.M.F) hW_split
  sep_step from ⟨M1, s.b, faces1, s.ωs, vFaces1⟩
    with hM2_val hM2_le hχ2 hor2 hnode2 hadj2 hVcard2 hall_lab2 hvf2_l hfaces2_ex hnf2_eq
  subst hnf2_eq
  -- Reassemble `pOut` tail block and `pScr` block
  have htail_eq : (1 + 5 * s.M.F) - (1 + 5 * M1.F) = 5 * (s.M.F - M1.F) := by omega
  have htail_add : 5 * (M1.F - M2.F) + 5 * (s.M.F - M1.F) = 5 * (s.M.F - M2.F) := by omega
  have htail_addr : pOut + (1 + 5 * M2.F) + 5 * (M1.F - M2.F) = pOut + (1 + 5 * M1.F) := by omega
  rw [htail_eq, ← htail_addr]
  sep_apply block_merge_two (pOut + (1 + 5 * M2.F)) (5 * (M1.F - M2.F)) (5 * (s.M.F - M1.F))
  rw [htail_add]
  sep_apply baseMap_encode_le_block pScr M1
  sep_apply block_merge_two pScr (1 + 5 * M1.F) (5 * (s.M.F - M1.F))
  have hbuf_eq : 1 + 5 * M1.F + 5 * (s.M.F - M1.F) = 1 + 5 * s.M.F := by omega
  rw [hbuf_eq]
  sep_apply block_merge_two (pScr + 1 + s.M.F + s.M.F + s.M.F + s.M.F + s.M.F)
    (14 * M1.F) (14 * s.M.F - 14 * M1.F)
  have hwk_eq : 14 * M1.F + (14 * s.M.F - 14 * M1.F) = 14 * s.M.F := by omega
  rw [hwk_eq]
  sep_apply (block_split_scr pScr s.M.F).symm
  have hcomp : MapCompressed s M2 vFaces2 := by
    refine ⟨hM2_val, hM2_le.trans hM1_le, hχ2.trans hχ1, hor2.trans hor1,
      fun v => (hnode2 v).trans (hnode1 v), fun u v => (hadj2 u v).trans (hadj1 u v),
      hvf2_l, ?_, hfaces2_ex⟩
    intro hgt
    have hgt1 : 4 < M1.F := lt_of_lt_of_le hgt hM2_le
    rcases hV1 hgt1 with h1 | hall
    · left; rw [hVcard2]; exact h1
    · right; exact hall_lab2 hall
  sep_run

/-! ## 6. Linkable module `mapCompressMod` -/

/-- All Word-RAM procedures for linear-time `BaseMap` compression (depends on `arrayMod` for
`copy` and `fill`). -/
def mapCompressMod : Module String :=
  ⟨[("mapSkipDead", fun _ => mapSkipDead),
    ("mapSpliceEval", fun idx => mapSpliceEval (idx "mapSkipDead")),
    ("mapSpliceWrite", fun _ => mapSpliceWrite),
    ("mapSpliceEdge", fun idx => mapSpliceEdge (idx "mapSpliceEval") (idx "mapSpliceWrite")),
    ("mapFloodVisit", fun _ => mapFloodVisit),
    ("mapFloodOrbit", fun idx => mapFloodOrbit (idx "mapFloodVisit")),
    ("mapFillSlice", fun _ => mapFillSlice),
    ("mapBuildNewIdx", fun _ => mapBuildNewIdx),
    ("mapCompactArr", fun _ => mapCompactArr),
    ("mapCompact", fun idx => mapCompact (idx "mapBuildNewIdx") (idx "mapCompactArr")),
    ("mapLabelOrbits", fun idx => mapLabelOrbits (idx "mapFloodOrbit") (idx "fill")),
    ("mapSeedPred", fun idx => mapSeedPred (idx "mapFloodOrbit")),
    ("mapSeedVortices", fun idx => mapSeedVortices (idx "mapFloodOrbit")),
    ("mapBfsForest", fun idx => mapBfsForest (idx "mapFloodOrbit")),
    ("mapApplyStep", fun idx => mapApplyStep (idx "mapSpliceEdge") (idx "mapFillSlice")),
    ("mapApplyForest", fun idx => mapApplyForest (idx "mapApplyStep")),
    ("mapRemapFaces", fun _ => mapRemapFaces),
    ("mapLoadEnc", fun idx => mapLoadEnc (idx "copy")),
    ("mapPass1Setup", fun idx => mapPass1Setup (idx "mapLoadEnc") (idx "fill")
      (idx "mapLabelOrbits") (idx "mapSeedPred") (idx "mapFloodOrbit") (idx "mapBfsForest")),
    ("mapPass1Finish", fun idx => mapPass1Finish (idx "mapApplyForest") (idx "mapCompact")
      (idx "mapRemapFaces")),
    ("mapPass1", fun idx => mapPass1 (idx "mapPass1Setup") (idx "mapPass1Finish")),
    ("mapPass2Setup", fun idx => mapPass2Setup (idx "mapLoadEnc") (idx "fill")
      (idx "mapLabelOrbits") (idx "mapSeedVortices") (idx "mapSeedPred")
      (idx "mapFloodOrbit") (idx "mapBfsForest")),
    ("mapPass2Finish", fun idx => mapPass2Finish (idx "mapApplyForest") (idx "mapCompact")
      (idx "mapRemapFaces")),
    ("mapPass2", fun idx => mapPass2 (idx "mapPass2Setup") (idx "mapPass2Finish")),
    ("mapCompress", fun idx => mapCompress (idx "mapPass1") (idx "mapPass2"))]⟩

theorem mapCompressMod_noRand : mapCompressMod.NoRand := by
  unfold mapCompressMod
  wram_no_rand

end MinorDecomp