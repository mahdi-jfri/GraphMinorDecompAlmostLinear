module

public import MinorDecomp.Wall.FlatTransAlgoStripHelpers
public import MinorDecomp.Wall.FlatTransAlgoTxSlice
public import MinorDecomp.Society.DiskContract
public import MinorDecomp.Wram.Module
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-time block isolation & flatness test (`findFlatTransaction`)

This file implements and verifies the per-block isolation and flatness test used in
`findFlatTransaction` (`[GSW, Lemma 7.1]`):

1. `flatBuildBlockMasks`: marks vertices/edges/boundary paths of slice `lo .. hi - 1` of the
   oriented transaction `tx`, extracts boundary sub-intervals `XQ ⊆ X` and `YQ ⊆ Y`, and constructs
   the isolation masks `M_Bd, M_H', M_Core, M_HOut, M_Xoff, M_TxE`.
2. `flatRunIsoCheck`: runs `flatCheckChords`, `compOff` on `S.graph` off `H ∪ Z` (reusing the
   precomputed CSR `(o, nb)`), `flatCheckComps`, `flatBuildStripVertMaskProc`, and
   `flatBuildStripEdgeMaskProc`, returning `1 ↔ IsIsolatedTransaction (deleteVertsSociety S Z) Q XQ YQ`
   and filling `(mvOut, meOut)` with exact `(V_st, E_st)` when isolated.
3. `flatTestBlockIsoAndFlat`: composes (1), (2), `flatBuildStripSoc`, and `Disk` (`DiskContract`)
   to decide `IsIsolatedTransaction ∧ IsFlatTransaction` in linear time
   `(C_disk + O(1)) * (S.size + P.encode.length + 1)` and, on a hit, leave the compact strip
   society's vortex-free disk rendition (together with `(XQ, YQ, M_V, M_E, origV, origE)`) in
   `outBuf`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

/-! ## Local free/block helpers -/

private theorem st_free_split (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private theorem st_free_le_block (a n : ℕ) : Assn.free a n ≤ Assn.block a n :=
  Assn.list_le_block List.length_replicate

private theorem st_pt_le_block (a v : ℕ) : (a ↦ v) ≤ Assn.block a 1 := by
  simpa using (Assn.list_le_block (a := a) (l := [v]) rfl)

private theorem st_block_merge {a b n m : ℕ} (h : a + n = b) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  subst h; exact (Assn.block_add a n m).symm

private def stPack (A : Assn) : Assn := A
private lemma stPack_in (A : Assn) : A = stPack A := rfl
private lemma stPack_out (A : Assn) : stPack A = A := rfl
attribute [local irreducible] stPack

private lemma graph_encode_len_st (G : Graph) : G.encode.length = 2 + (G.m + G.m) := by
  have he : G.encode = G.n :: G.m :: edgeCells G.edges := rfl
  rw [he, List.length_cons, List.length_cons, length_edgeCells]
  change _ = 2 + (G.edges.length + G.edges.length); wr_omega

private class StPullFree (a n : ℕ) (Hs : List Assn) (Hs' : outParam (List Assn)) : Prop where
  perm : Hs.Perm (Assn.free a n :: Hs')

private instance (a n : ℕ) (Hs : List Assn) : StPullFree a n (Assn.free a n :: Hs) Hs where
  perm := List.Perm.refl _

private instance (a n : ℕ) (x : Assn) (Hs Hs' : List Assn) [h : StPullFree a n Hs Hs'] :
    StPullFree a n (x :: Hs) (x :: Hs') where
  perm := (List.Perm.cons x h.perm).trans (List.Perm.swap _ _ _)

private theorem st_pull_free_to_tank {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {a n : ℕ} {Hs Hs' : List Assn} [hp : StPullFree a n Hs Hs']
    {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : SE w p names l (c - (n : ℤ)) (Assn.tank a n :: Hs') s Q) :
    SE w p names l c Hs s Q := by
  unfold SE at h ⊢
  have hprod : Hs.prod = Assn.free a n * Hs'.prod := by
    rw [hp.perm.prod_eq, List.prod_cons]
  have heq : (fun ρ => ⌜ρ = argRegs l⌝ * $ c * Hs.prod) =
      (fun ρ => ⌜ρ = argRegs l⌝ * $ (c - (n : ℤ)) * (Assn.tank a n :: Hs').prod) := by
    funext ρ
    rw [hprod, List.prod_cons, Assn.tank]
    have hcr : $ c = $ (c - (n : ℤ)) * $ (n : ℤ) := by
      rw [← Assn.credits_add]; congr 1; wr_omega
    rw [hcr]; ac_rfl
  rwa [heq]

/-! ## Pure mask definitions for a slice `lo .. hi - 1` of an oriented transaction -/

/-- Pure bundle of masks built by `flatBuildBlockMasks` for slice `sl = (P.paths.drop lo).take (hi - lo)`. -/
def blockMaskTxV (n : ℕ) (P : Transaction) (lo hi : ℕ) : List ℕ :=
  flatMarkPathsVerts ((P.paths.drop lo).take (hi - lo)) (List.replicate n 0)

def blockMaskTxE (m : ℕ) (P : Transaction) (lo hi : ℕ) : List ℕ :=
  flatMarkPathsEdges ((P.paths.drop lo).take (hi - lo)) (List.replicate m 0)

def blockMaskBd (n : ℕ) (P : Transaction) (lo hi : ℕ) : List ℕ :=
  flatMarkPathsVerts [P.paths.getD lo ⟨[], []⟩, P.paths.getD (hi - 1) ⟨[], []⟩] (List.replicate n 0)

def blockMaskH' (n : ℕ) (P : Transaction) (lo hi : ℕ) (XQ YQ : List ℕ) : List ℕ :=
  markSlicePrefix YQ (markSlicePrefix XQ (blockMaskTxV n P lo hi) 0 XQ.length) 0 YQ.length

def blockMaskCore (n : ℕ) (P : Transaction) (lo hi : ℕ) (XQ YQ : List ℕ) : List ℕ :=
  flatDiffMask n (blockMaskH' n P lo hi XQ YQ) (blockMaskBd n P lo hi)

def blockMaskH (n : ℕ) (P : Transaction) (lo hi : ℕ) (sites : List ℕ) : List ℕ :=
  markSlicePrefix sites (blockMaskTxV n P lo hi) 0 sites.length

def blockMaskHOut (n : ℕ) (P : Transaction) (lo hi : ℕ) (sites XQ YQ : List ℕ) : List ℕ :=
  flatDiffMask n (blockMaskH n P lo hi sites) (blockMaskH' n P lo hi XQ YQ)

def blockMaskXoff (n : ℕ) (P : Transaction) (lo hi : ℕ) (sites M_Z : List ℕ) : List ℕ :=
  flatUnionMask n (blockMaskH n P lo hi sites) M_Z

lemma blockMaskTxV_length (n : ℕ) (P : Transaction) (lo hi : ℕ) :
    (blockMaskTxV n P lo hi).length = n := by
  simp [blockMaskTxV, flatMarkPathsVerts_length]

lemma blockMaskTxE_length (m : ℕ) (P : Transaction) (lo hi : ℕ) :
    (blockMaskTxE m P lo hi).length = m := by
  simp [blockMaskTxE, flatMarkPathsEdges_length]

lemma blockMaskBd_length (n : ℕ) (P : Transaction) (lo hi : ℕ) :
    (blockMaskBd n P lo hi).length = n := by
  simp [blockMaskBd, flatMarkPathsVerts_length]

lemma blockMaskH'_length (n : ℕ) (P : Transaction) (lo hi : ℕ) (XQ YQ : List ℕ) :
    (blockMaskH' n P lo hi XQ YQ).length = n := by
  simp [blockMaskH', length_markSlicePrefix, blockMaskTxV_length]

lemma blockMaskCore_length (n : ℕ) (P : Transaction) (lo hi : ℕ) (XQ YQ : List ℕ) :
    (blockMaskCore n P lo hi XQ YQ).length = n := by
  simp [blockMaskCore, flatDiffMask_length, blockMaskH'_length]

lemma blockMaskH_length (n : ℕ) (P : Transaction) (lo hi : ℕ) (sites : List ℕ) :
    (blockMaskH n P lo hi sites).length = n := by
  simp [blockMaskH, length_markSlicePrefix, blockMaskTxV_length]

lemma blockMaskHOut_length (n : ℕ) (P : Transaction) (lo hi : ℕ) (sites XQ YQ : List ℕ) :
    (blockMaskHOut n P lo hi sites XQ YQ).length = n := by
  simp [blockMaskHOut, flatDiffMask_length, blockMaskH_length]

lemma blockMaskXoff_length (n : ℕ) (P : Transaction) (lo hi : ℕ) (sites M_Z : List ℕ) :
    (blockMaskXoff n P lo hi sites M_Z).length = n := by
  simp [blockMaskXoff, flatUnionMask_length, blockMaskH_length]

private lemma markSlicePrefix_mem_iff (xs m0 : List ℕ) {v : ℕ} (hv : v < m0.length) :
    (markSlicePrefix xs m0 0 xs.length).getD v 0 ≠ 0 ↔ m0.getD v 0 ≠ 0 ∨ v ∈ xs := by
  rw [markSlicePrefix_getD_ne_zero_iff xs m0 0 xs.length v hv]
  constructor
  · rintro (h | ⟨t, ht, hteq⟩)
    · exact Or.inl h
    · rw [Nat.zero_add, List.getD_eq_getElem _ _ ht] at hteq
      exact Or.inr (hteq ▸ List.getElem_mem ht)
  · rintro (h | hmem)
    · exact Or.inl h
    · rcases List.mem_iff_getElem.mp hmem with ⟨t, ht, rfl⟩
      exact Or.inr ⟨t, ht, by rw [Nat.zero_add, List.getD_eq_getElem _ _ ht]⟩

lemma blockMaskTxV_iff (n : ℕ) (P : Transaction) (lo hi : ℕ) {v : ℕ} (hv : v < n) :
    (blockMaskTxV n P lo hi).getD v 0 ≠ 0 ↔ ∃ Q ∈ (P.paths.drop lo).take (hi - lo), v ∈ Q.verts := by
  unfold blockMaskTxV
  rw [flatMarkPathsVerts_getD_ne_zero_iff _ _ (by simp [hv])]
  simp

lemma blockMaskTxE_iff (m : ℕ) (P : Transaction) (lo hi : ℕ) {e : ℕ} (he : e < m) :
    (blockMaskTxE m P lo hi).getD e 0 ≠ 0 ↔ ∃ Q ∈ (P.paths.drop lo).take (hi - lo), e ∈ Q.edges := by
  unfold blockMaskTxE
  rw [flatMarkPathsEdges_getD_ne_zero_iff _ _ (by simp [he])]
  simp

lemma blockMaskBd_iff (n : ℕ) (P : Transaction) {lo hi : ℕ} (hlohi : lo + 1 < hi)
    (hhi : hi ≤ P.paths.length) {v : ℕ} (hv : v < n) :
    (blockMaskBd n P lo hi).getD v 0 ≠ 0 ↔
      v ∈ boundaryPathsVerts ⟨(P.paths.drop lo).take (hi - lo)⟩ := by
  unfold blockMaskBd
  rw [flatMarkPathsVerts_getD_ne_zero_iff _ _ (by simp [hv])]
  have hrep : (List.replicate n 0).getD v 0 = 0 := by simp
  simp only [hrep, ne_self_iff_false, false_or, List.mem_cons, List.not_mem_nil, or_false]
  let sl := (P.paths.drop lo).take (hi - lo)
  have hsl_len : sl.length = hi - lo := by simp [sl]; wr_omega
  have hsl_ne : sl ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
  have hhd : sl.head? = some (P.paths.getD lo ⟨[], []⟩) := by
    rw [List.head?_eq_some_head hsl_ne, List.head_eq_getElem_zero,
      List.getD_eq_getElem P.paths ⟨[], []⟩ (by wr_omega)]
    simp [sl]
  have htl : sl.getLast? = some (P.paths.getD (hi - 1) ⟨[], []⟩) := by
    rw [List.getLast?_eq_getLast_of_ne_nil hsl_ne, List.getLast_eq_getElem,
      List.getD_eq_getElem P.paths ⟨[], []⟩ (by wr_omega)]
    simp only [sl, hsl_len, List.getElem_take, List.getElem_drop]
    congr 1; congr 1; wr_omega
  unfold boundaryPathsVerts
  change (∃ Q, (Q = P.paths.getD lo ⟨[], []⟩ ∨ Q = P.paths.getD (hi - 1) ⟨[], []⟩) ∧ v ∈ Q.verts) ↔
    (∃ Q ∈ sl.head?, v ∈ Q.verts) ∨ (∃ Q ∈ sl.getLast?, v ∈ Q.verts)
  rw [hhd, htl]
  simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
  constructor
  · rintro ⟨Q, rfl | rfl, hvQ⟩
    · exact Or.inl hvQ
    · exact Or.inr hvQ
  · rintro (h | h)
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩

/-! ## 1. `flatBuildBlockMasks` -/

/-- Workspace size for `flatBuildBlockMasks`. -/
def flatBlockMasksSpace (n m : ℕ) : ℕ :=
  7 * n + m + 8

/-- Time budget for `flatBuildBlockMasks`. -/
def flatBlockMasksCost (n m sLen xLen yLen txLen : ℕ) : ℕ :=
  350 * n + 40 * m + 60 * sLen + 250 * (xLen + yLen) + 460 * txLen + 2400

/-- Mark slice `lo .. hi - 1` of oriented `tx`, extract boundary sub-intervals `XQ ⊆ X`, `YQ ⊆ Y`
into `xqBuf, yqBuf`, write `[xqLen, yqLen]` into `lensOut[0..1]`, and build the 6 isolation masks
`mBd, mH', mCore, mHOut, mXoff, mTxE` at fixed offsets in `hp`. -/
wram_def flatBuildBlockMasks (fillP copyP markP markTxP extractBankP diffP unionP : ℕ)
    (n, m, sitesPtr, sitesLen, xPtr, xLen, yPtr, yLen, tx, lo, hi, mZ, xqBuf, yqBuf, lensOut, hp) {
  mTxV := hp
  mBd := mTxV + n
  mH' := mBd + n
  mCore := mH' + n
  mH := mCore + n
  mHOut := mH + n
  mXoff := mHOut + n
  mTxE := mXoff + n
  hdr := mTxE + m
  ends := hdr + 4
  unused := fillP(mTxV, n, 0)
  unused := fillP(mBd, n, 0)
  unused := fillP(mTxE, m, 0)
  unused := markTxP(tx, lo, hi, mTxV, mTxE, mBd, ends, hdr)
  xL := mem[ends]
  yL := mem[ends + 1]
  xR := mem[ends + 2]
  yR := mem[ends + 3]
  xqLen := extractBankP(xPtr, xLen, xL, xR, xqBuf)
  yqLen := extractBankP(yPtr, yLen, yR, yL, yqBuf)
  mem[lensOut] := xqLen
  mem[lensOut + 1] := yqLen
  unused := copyP(mTxV, mH', n)
  unused := markP(xqBuf, 0, xqLen, mH')
  unused := markP(yqBuf, 0, yqLen, mH')
  unused := diffP(mH', mBd, mCore, n)
  unused := copyP(mTxV, mH, n)
  unused := markP(sitesPtr, 0, sitesLen, mH)
  unused := diffP(mH, mH', mHOut, n)
  unused := unionP(mH, mZ, mXoff, n)
  return 0
}

structure BlockMasksInput where
  n : ℕ
  m : ℕ
  sites : List ℕ
  X : List ℕ
  Y : List ℕ
  P : Transaction
  lo : ℕ
  hi : ℕ
  M_Z : List ℕ
  oldXQ : List ℕ
  oldYQ : List ℕ

def flatBuildBlockMasksSpec (w : ℕ) : Spec BlockMasksInput where
  pre := fun x args =>
    let Plo := x.P.paths.getD x.lo ⟨[], []⟩
    let Phi := x.P.paths.getD (x.hi - 1) ⟨[], []⟩
    ⨆ (sp : ℕ) (xp : ℕ) (yp : ℕ) (tx : ℕ) (zp : ℕ) (xqb : ℕ) (yqb : ℕ) (lo2 : ℕ) (hp : ℕ),
    ⌜args = [x.n, x.m, sp, x.sites.length, xp, x.X.length, yp, x.Y.length, tx, x.lo, x.hi, zp, xqb, yqb, lo2, hp] ∧
      x.lo + 1 < x.hi ∧ x.hi ≤ x.P.paths.length ∧ x.M_Z.length = x.n ∧
      (∀ v ∈ x.sites, v < x.n) ∧ (∀ v ∈ x.X, v < x.n) ∧ (∀ v ∈ x.Y, v < x.n) ∧
      x.X.Nodup ∧ x.Y.Nodup ∧
      Plo.first ∈ x.X ∧ Phi.first ∈ x.X ∧ x.X.idxOf Plo.first ≤ x.X.idxOf Phi.first ∧
      Phi.last ∈ x.Y ∧ Plo.last ∈ x.Y ∧ x.Y.idxOf Phi.last ≤ x.Y.idxOf Plo.last ∧
      x.X.length ≤ x.oldXQ.length ∧ x.Y.length ≤ x.oldYQ.length ∧
      (∀ Q ∈ x.P.paths, Q.verts ≠ [] ∧ (∀ v ∈ Q.verts, v < x.n) ∧ (∀ e ∈ Q.edges, e < x.m)) ∧
      sp + x.sites.length < 2 ^ w ∧ xp + x.X.length < 2 ^ w ∧ yp + x.Y.length < 2 ^ w ∧
      tx + x.P.encode.length < 2 ^ w ∧ zp + x.n < 2 ^ w ∧
      xqb + x.oldXQ.length < 2 ^ w ∧ yqb + x.oldYQ.length < 2 ^ w ∧
      lo2 + 2 < 2 ^ w ∧ hp + flatBlockMasksSpace x.n x.m < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list sp x.sites * Assn.list xp x.X * Assn.list yp x.Y * Assn.list tx x.P.encode *
      Assn.list zp x.M_Z * Assn.list xqb x.oldXQ * Assn.list yqb x.oldYQ *
      Assn.block lo2 2 * Assn.free hp (flatBlockMasksSpace x.n x.m)
  post := fun x args ret =>
    let Plo := x.P.paths.getD x.lo ⟨[], []⟩
    let Phi := x.P.paths.getD (x.hi - 1) ⟨[], []⟩
    let XQ := subSlice x.X (x.X.idxOf Plo.first) (x.X.idxOf Phi.first)
    let YQ := subSlice x.Y (x.Y.idxOf Phi.last) (x.Y.idxOf Plo.last)
    ⨆ (sp : ℕ) (xp : ℕ) (yp : ℕ) (tx : ℕ) (zp : ℕ) (xqb : ℕ) (yqb : ℕ) (lo2 : ℕ) (hp : ℕ),
    ⌜args = [x.n, x.m, sp, x.sites.length, xp, x.X.length, yp, x.Y.length, tx, x.lo, x.hi, zp, xqb, yqb, lo2, hp] ∧
      ret = 0⌝ *
      Assn.list sp x.sites * Assn.list xp x.X * Assn.list yp x.Y * Assn.list tx x.P.encode *
      Assn.list zp x.M_Z *
      Assn.list xqb XQ * Assn.list (xqb + XQ.length) (x.oldXQ.drop XQ.length) *
      Assn.list yqb YQ * Assn.list (yqb + YQ.length) (x.oldYQ.drop YQ.length) *
      (lo2 ↦ XQ.length) * (lo2 + 1 ↦ YQ.length) *
      Assn.block hp x.n *
      Assn.list (hp + x.n) (blockMaskBd x.n x.P x.lo x.hi) *
      Assn.list (hp + 2 * x.n) (blockMaskH' x.n x.P x.lo x.hi XQ YQ) *
      Assn.list (hp + 3 * x.n) (blockMaskCore x.n x.P x.lo x.hi XQ YQ) *
      Assn.block (hp + 4 * x.n) x.n *
      Assn.list (hp + 5 * x.n) (blockMaskHOut x.n x.P x.lo x.hi x.sites XQ YQ) *
      Assn.list (hp + 6 * x.n) (blockMaskXoff x.n x.P x.lo x.hi x.sites x.M_Z) *
      Assn.list (hp + 7 * x.n) (blockMaskTxE x.m x.P x.lo x.hi) *
      Assn.block (hp + 7 * x.n + x.m) 8

private lemma st_masks_ws_split (hp n m : ℕ) :
    Assn.free hp (flatBlockMasksSpace n m) ≤
      Assn.list hp (List.replicate n 0) *
      Assn.list (hp + n) (List.replicate n 0) *
      Assn.list (hp + n + n + n + n + n + n + n) (List.replicate m 0) *
      Assn.block (hp + n + n + n + n + n + n + n + m) 4 *
      Assn.block (hp + n + n + n + n + n + n + n + m + 4) 4 *
      stPack (Assn.list (hp + n + n) (List.replicate n 0) *
        Assn.list (hp + n + n + n) (List.replicate n 0)) *
      stPack (Assn.list (hp + n + n + n + n) (List.replicate n 0) *
        Assn.list (hp + n + n + n + n + n) (List.replicate n 0) *
        Assn.list (hp + n + n + n + n + n + n) (List.replicate n 0)) := by
  have hsp_eq : flatBlockMasksSpace n m =
      n + (n + (n + (n + (n + (n + (n + (m + (4 + 4)))))))) := by
    simp only [flatBlockMasksSpace]; wr_omega
  rw [hsp_eq, st_free_split, st_free_split, st_free_split, st_free_split, st_free_split,
      st_free_split, st_free_split, st_free_split, st_free_split, stPack_out, stPack_out]
  have hL : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Assn,
      a0 * (a1 * (a2 * (a3 * (a4 * (a5 * (a6 * (a7 * (a8 * a9)))))))) =
      (a0 * a1 * a7) * (a8 * a9) * (a2 * a3) * (a4 * a5 * a6) := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9; ac_rfl
  rw [hL]
  change (Assn.list hp (List.replicate n 0) * Assn.list (hp + n) (List.replicate n 0) *
      Assn.list (hp + n + n + n + n + n + n + n) (List.replicate m 0)) *
      (Assn.free (hp + n + n + n + n + n + n + n + m) 4 *
       Assn.free (hp + n + n + n + n + n + n + n + m + 4) 4) *
      (Assn.list (hp + n + n) (List.replicate n 0) *
       Assn.list (hp + n + n + n) (List.replicate n 0)) *
      (Assn.list (hp + n + n + n + n) (List.replicate n 0) *
       Assn.list (hp + n + n + n + n + n) (List.replicate n 0) *
       Assn.list (hp + n + n + n + n + n + n) (List.replicate n 0)) ≤ _
  have hblk : Assn.free (hp + n + n + n + n + n + n + n + m) 4 *
      Assn.free (hp + n + n + n + n + n + n + n + m + 4) 4 ≤
      Assn.block (hp + n + n + n + n + n + n + n + m) 4 *
      Assn.block (hp + n + n + n + n + n + n + n + m + 4) 4 :=
    Assn.mul_le_mul_of_le (st_free_le_block _ _) (st_free_le_block _ _)
  have hR : ∀ A B C D E F G : Assn, (A * B * C) * (D * E) * F * G = A * B * C * D * E * F * G := by
    intro A B C D E F G; simp only [mul_assoc]
  rw [← hR]
  exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hblk) le_rfl) le_rfl

set_option maxHeartbeats 1600000 in
theorem flatBuildBlockMasks_meets {w : ℕ} {p : Program}
    {f fillP copyP markP markTxP extractBankP diffP unionP : ℕ}
    (hp : p.procs[f]? = some (flatBuildBlockMasks fillP copyP markP markTxP extractBankP diffP unionP))
    (hfill : Meets w p fillP ((WordRAM.Std.fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hmark : Meets w p markP ((markSliceSpec w).withCost fun x _ => 50 * x.2.2.2 + 30))
    (hmarkTx : Meets w p markTxP ((flatMarkTxSliceSpec w).withCost fun x _ => 460 * x.1.encode.length + 1000))
    (hextr : Meets w p extractBankP ((flatExtractBankSliceSpec w).withCost fun x _ => 110 * x.1.length + 120))
    (hdiff : Meets w p diffP ((flatDiffMaskSpec w).withCost fun x _ => 60 * x.1.length + 40))
    (hunion : Meets w p unionP ((flatUnionMaskSpec w).withCost fun x _ => 60 * x.1.length + 40)) :
    Meets w p f ((flatBuildBlockMasksSpec w).withCost fun x _ =>
      flatBlockMasksCost x.n x.m x.sites.length x.X.length x.Y.length x.P.encode.length) := by
  sep_enter ⟨n, m, sites, X, Y, P, lo, hi, M_Z, oldXQ, oldYQ⟩ with
    hlohi hhi hMZlen hsitesB hXB hYB hXnd hYnd hPloX hPhiX hXord hPhiY hPloY hYord
    holdXQ holdYQ hpaths hsp hxp hyp htx hzp hxqb hyqb hlo2 hhpfit hw
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      (flatBuildBlockMasksSpec w).post ⟨n, m, sites, X, Y, P, lo, hi, M_Z, oldXQ, oldYQ⟩
        [n, m, sp, sites.length, xp, X.length, yp, Y.length, tx, lo, hi, zp, xqb, yqb, lo2, hp_1] o.value) = postFn
  wr_set Plo := P.paths.getD lo ⟨[], []⟩
  wr_set Phi := P.paths.getD (hi - 1) ⟨[], []⟩
  wr_set XQ := subSlice X (X.idxOf Plo.first) (X.idxOf Phi.first)
  wr_set YQ := subSlice Y (Y.idxOf Phi.last) (Y.idxOf Plo.last)
  have hXQ_le : XQ.length ≤ X.length := (subSlice_sublist X _ _).length_le
  have hYQ_le : YQ.length ≤ Y.length := (subSlice_sublist Y _ _).length_le
  have hXQ_lt : ∀ v ∈ XQ, v < n := fun v hv => hXB v ((subSlice_sublist X _ _).subset hv)
  have hYQ_lt : ∀ v ∈ YQ, v < n := fun v hv => hYB v ((subSlice_sublist Y _ _).subset hv)
  have hhpfit' : hp_1 + (7 * n + m + 8) < 2 ^ w := by
    simp only [flatBlockMasksSpace] at hhpfit; wr_omega
  -- Pack unused atoms during pointer arithmetic + fillP × 3 + markTxP
  sep_apply (stPack_in (Assn.list sp sites * Assn.list zp M_Z))
  sep_apply (stPack_in (Assn.list xp X * Assn.list yp Y * Assn.list xqb oldXQ * Assn.list yqb oldYQ * Assn.block lo2 2))
  sep_apply (stPack_in (Assn.list tx P.encode * Assn.free hp_1 (flatBlockMasksSpace n m)))
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  subst hmH' hmH hmXoff hhdr
  sep_apply (stPack_out (Assn.list tx P.encode * Assn.free hp_1 (flatBlockMasksSpace n m)))
  sep_apply (st_masks_ws_split hp_1 n m)
  sep_step from (List.replicate n 0, 0) -- fillP mTxV
  sep_step from (List.replicate n 0, 0) -- fillP mBd
  sep_step from (List.replicate m 0, 0) -- fillP mTxE
  have hrepm : (List.replicate m 0).length = m := List.length_replicate
  have hrepn : (List.replicate n 0).length = n := List.length_replicate
  have htake_le : 1 + ((P.paths.take hi).flatMap Path.encode).length ≤ P.encode.length := by
    have h1 : P.paths = P.paths.take hi ++ P.paths.drop hi := (List.take_append_drop hi P.paths).symm
    have h2 : P.encode.length = 1 + ((P.paths.take hi).flatMap Path.encode).length +
        ((P.paths.drop hi).flatMap Path.encode).length := by
      simp only [Transaction.encode, List.length_cons]
      conv_lhs => rw [h1]
      rw [List.flatMap_append, List.length_append]; wr_omega
    wr_omega
  sep_step from (P, lo, hi, List.replicate n 0, List.replicate m 0, List.replicate n 0) -- markTxP
  sep_step; sep_step; sep_step; sep_step -- xL, yL, xR, yR
  have hends_blk : (hp_1 + n + n + n + n + n + n + n + m + 4 ↦ Plo.first) *
      (hp_1 + n + n + n + n + n + n + n + m + 4 + 1 ↦ Plo.last) *
      (hp_1 + n + n + n + n + n + n + n + m + 4 + 2 ↦ Phi.first) *
      (hp_1 + n + n + n + n + n + n + n + m + 4 + 3 ↦ Phi.last) *
      Assn.block (hp_1 + n + n + n + n + n + n + n + m) 4 ≤ Assn.block (hp_1 + 7 * n + m) 8 := by
    have he1 : hp_1 + n + n + n + n + n + n + n + m = hp_1 + 7 * n + m := by wr_omega
    rw [he1]
    calc _ ≤ (Assn.block (hp_1 + 7 * n + m + 4) 1 * Assn.block (hp_1 + 7 * n + m + 5) 1 *
              Assn.block (hp_1 + 7 * n + m + 6) 1 * Assn.block (hp_1 + 7 * n + m + 7) 1) *
              Assn.block (hp_1 + 7 * n + m) 4 := by
          refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
            (Assn.mul_le_mul_of_le (st_pt_le_block _ _) (st_pt_le_block _ _))
            (st_pt_le_block _ _)) (st_pt_le_block _ _)) le_rfl
      _ = Assn.block (hp_1 + 7 * n + m) 4 * Assn.block (hp_1 + 7 * n + m + 4) 4 := by
          rw [st_block_merge (by wr_omega), st_block_merge (by wr_omega), st_block_merge (by wr_omega), mul_comm]
      _ = Assn.block (hp_1 + 7 * n + m) 8 := st_block_merge rfl
  sep_apply hends_blk
  -- Pack finished `tx`, `mTxE`, `ends/hdr` block; unpack bank extraction atoms
  sep_apply (stPack_in (Assn.list tx P.encode *
    Assn.list (hp_1 + n + n + n + n + n + n + n) (blockMaskTxE m P lo hi) *
    Assn.block (hp_1 + 7 * n + m) 8))
  sep_apply (stPack_in (Assn.list hp_1 (blockMaskTxV n P lo hi) * Assn.list (hp_1 + n) (blockMaskBd n P lo hi)))
  sep_apply (stPack_out (Assn.list xp X * Assn.list yp Y * Assn.list xqb oldXQ * Assn.list yqb oldYQ * Assn.block lo2 2))
  sep_step from (X, Plo.first, Phi.first, oldXQ) -- extractBankP XQ
  sep_step from (Y, Phi.last, Plo.last, oldYQ) -- extractBankP YQ
  sep_apply (Assn.block_succ lo2 1)
  sep_apply (Assn.block_succ (lo2 + 1) 0)
  simp only [Assn.block_zero]
  sep_step; sep_step -- mem[lensOut] := xqLen; mem[lensOut + 1] := yqLen
  -- Split `xqb` and `yqb` lists into `XQ ++ drop` and `YQ ++ drop`
  have hxq_sp : Assn.list xqb (XQ ++ oldXQ.drop XQ.length) =
      Assn.list xqb XQ * Assn.list (xqb + XQ.length) (oldXQ.drop XQ.length) := Assn.list_append ..
  have hyq_sp : Assn.list yqb (YQ ++ oldYQ.drop YQ.length) =
      Assn.list yqb YQ * Assn.list (yqb + YQ.length) (oldYQ.drop YQ.length) := Assn.list_append ..
  sep_apply hxq_sp
  sep_apply hyq_sp
  -- Pack finished `xp, yp, xqb_tail, yqb_tail, lo2, lo2+1`; unpack `mTxV, mBd, mH', mCore`
  sep_apply (stPack_in (Assn.list xp X * Assn.list yp Y *
    Assn.list (xqb + XQ.length) (oldXQ.drop XQ.length) *
    Assn.list (yqb + YQ.length) (oldYQ.drop YQ.length) *
    (lo2 ↦ XQ.length) * (lo2 + 1 ↦ YQ.length)))
  sep_apply (stPack_out (Assn.list hp_1 (blockMaskTxV n P lo hi) * Assn.list (hp_1 + n) (blockMaskBd n P lo hi)))
  sep_apply (stPack_out (Assn.list (hp_1 + n + n) (List.replicate n 0) *
    Assn.list (hp_1 + n + n + n) (List.replicate n 0)))
  -- Build `mH'` and `mCore`
  have htxV_len : (blockMaskTxV n P lo hi).length = n := blockMaskTxV_length n P lo hi
  have hbd_len : (blockMaskBd n P lo hi).length = n := blockMaskBd_length n P lo hi
  sep_step from (blockMaskTxV n P lo hi, List.replicate n 0) -- copyP(mTxV, mH', n)
  have hxq_gd : ∀ t < XQ.length, XQ.getD (0 + t) 0 < (blockMaskTxV n P lo hi).length := fun t ht => by
    rw [Nat.zero_add, List.getD_eq_getElem _ _ ht, htxV_len]; exact hXQ_lt _ (List.getElem_mem ht)
  sep_step from (XQ, blockMaskTxV n P lo hi, 0, XQ.length) -- markP(xqBuf, 0, xqLen, mH')
  have hmH'1_len : (markSlicePrefix XQ (blockMaskTxV n P lo hi) 0 XQ.length).length = n := by
    rw [length_markSlicePrefix, htxV_len]
  have hyq_gd : ∀ t < YQ.length, YQ.getD (0 + t) 0 < (markSlicePrefix XQ (blockMaskTxV n P lo hi) 0 XQ.length).length :=
    fun t ht => by rw [Nat.zero_add, List.getD_eq_getElem _ _ ht, hmH'1_len]; exact hYQ_lt _ (List.getElem_mem ht)
  sep_step from (YQ, markSlicePrefix XQ (blockMaskTxV n P lo hi) 0 XQ.length, 0, YQ.length) -- markP(yqBuf, 0, yqLen, mH')
  have hmH'_len : (blockMaskH' n P lo hi XQ YQ).length = n := blockMaskH'_length n P lo hi XQ YQ
  sep_step from (blockMaskH' n P lo hi XQ YQ, blockMaskBd n P lo hi, List.replicate n 0) -- diffP(mH', mBd, mCore, n)
  sep_apply (congrArg (Assn.list (hp_1 + n + n + n))
    (show flatDiffMask (blockMaskH' n P lo hi XQ YQ).length (blockMaskH' n P lo hi XQ YQ) (blockMaskBd n P lo hi) =
        blockMaskCore n P lo hi XQ YQ by rw [hmH'_len]; rfl))
  -- Pack finished `xqb XQ, yqb YQ, mBd, mCore`; unpack `sp, zp, mH, mHOut, mXoff`
  sep_apply (stPack_in (Assn.list xqb XQ * Assn.list yqb YQ *
    Assn.list (hp_1 + n) (blockMaskBd n P lo hi) *
    Assn.list (hp_1 + n + n + n) (blockMaskCore n P lo hi XQ YQ)))
  sep_apply (stPack_out (Assn.list sp sites * Assn.list zp M_Z))
  sep_apply (stPack_out (Assn.list (hp_1 + n + n + n + n) (List.replicate n 0) *
    Assn.list (hp_1 + n + n + n + n + n) (List.replicate n 0) *
    Assn.list (hp_1 + n + n + n + n + n + n) (List.replicate n 0)))
  -- Build `mH`, `mHOut`, `mXoff`
  sep_step from (blockMaskTxV n P lo hi, List.replicate n 0) -- copyP(mTxV, mH, n)
  have hs_gd : ∀ t < sites.length, sites.getD (0 + t) 0 < (blockMaskTxV n P lo hi).length := fun t ht => by
    rw [Nat.zero_add, List.getD_eq_getElem _ _ ht, htxV_len]; exact hsitesB _ (List.getElem_mem ht)
  sep_step from (sites, blockMaskTxV n P lo hi, 0, sites.length) -- markP(sitesPtr, 0, sitesLen, mH)
  have hmH_len : (blockMaskH n P lo hi sites).length = n := blockMaskH_length n P lo hi sites
  sep_step from (blockMaskH n P lo hi sites, blockMaskH' n P lo hi XQ YQ, List.replicate n 0) -- diffP
  sep_step from (blockMaskH n P lo hi sites, M_Z, List.replicate n 0) -- unionP
  -- Collapse scratch atoms (`mTxV`, `mH`), unpack finished boxes, and normalize addresses
  sep_apply (Assn.list_le_block htxV_len)
  sep_apply (Assn.list_le_block hmH_len)
  sep_apply (stPack_out (Assn.list tx P.encode *
    Assn.list (hp_1 + n + n + n + n + n + n + n) (blockMaskTxE m P lo hi) *
    Assn.block (hp_1 + 7 * n + m) 8))
  sep_apply (stPack_out (Assn.list xp X * Assn.list yp Y *
    Assn.list (xqb + XQ.length) (oldXQ.drop XQ.length) *
    Assn.list (yqb + YQ.length) (oldYQ.drop YQ.length) *
    (lo2 ↦ XQ.length) * (lo2 + 1 ↦ YQ.length)))
  sep_apply (stPack_out (Assn.list xqb XQ * Assn.list yqb YQ *
    Assn.list (hp_1 + n) (blockMaskBd n P lo hi) *
    Assn.list (hp_1 + n + n + n) (blockMaskCore n P lo hi XQ YQ)))
  have he7 : hp_1 + n + n + n + n + n + n + n = hp_1 + 7 * n := by wr_omega
  have he6 : hp_1 + n + n + n + n + n + n = hp_1 + 6 * n := by wr_omega
  have he5 : hp_1 + n + n + n + n + n = hp_1 + 5 * n := by wr_omega
  have he4 : hp_1 + n + n + n + n = hp_1 + 4 * n := by wr_omega
  have he3 : hp_1 + n + n + n = hp_1 + 3 * n := by wr_omega
  have he2 : hp_1 + n + n = hp_1 + 2 * n := by wr_omega
  rw [he7, he6, he5, he4, he3, he2]
  subst hPost
  sep_run
  · rw [hmH_len]; rfl
  · rw [hmH_len]; rfl
  · simp only [flatBlockMasksCost, htxV_len, hmH'_len, hmH_len, List.length_replicate]
    wr_omega

/-! ## 2. `flatRunIsoCheck` -/

/-- Workspace size for `flatRunIsoCheck` (beyond the `flatBlockMasksSpace` arrays): `compOff` tank +
`hitCore` (`n`) + `res2` (`2`). -/
def flatIsoCheckSpace (n m : ℕ) : ℕ :=
  5 * n + 2 * m + 4

/-- Time budget for `flatRunIsoCheck`. -/
def flatIsoCheckCost (n m : ℕ) : ℕ :=
  700 * n + 650 * m + 600

/-- Run `flatCheckChords`, `compOff`, `flatCheckComps`, `flatBuildStripVertMaskProc`, and
`flatBuildStripEdgeMaskProc` on the precomputed isolation masks, writing `(mvOut, meOut)` and
returning `1` iff the candidate block is isolated in `deleteVertsSociety S Z`. -/
wram_def flatRunIsoCheck (chordsP compOffP checkCompsP vertMaskP edgeMaskP : ℕ)
    (g, o, nb, mZ, mBd, mH', mCore, mHOut, mXoff, mTxE, mvOut, meOut, hp) {
  n := mem[g]
  m := mem[g + 1]
  pCO := hp
  pHit := pCO + 4 * n + m + m + 2
  res2 := pHit + n
  ok1 := chordsP(g, mZ, mCore, mHOut)
  numComp := compOffP(o, nb, n, mXoff, pCO)
  ok2 := checkCompsP(numComp, pCO + n, pCO + n + n + 1, mCore, mHOut, pHit, res2)
  unused := vertMaskP(mH', mXoff, pCO, pHit, mvOut, n)
  unused := edgeMaskP(g, mTxE, mvOut, mBd, meOut)
  if ok1 == 0 { return 0 }
  return ok2
}

structure IsoCheckInput where
  S : Society
  Z : Finset ℕ
  Q_orig : Transaction
  XQ : List ℕ
  YQ : List ℕ
  M_Z : List ℕ
  M_Bd : List ℕ
  M_H' : List ℕ
  M_Core : List ℕ
  M_HOut : List ℕ
  M_Xoff : List ℕ
  M_TxE : List ℕ
  oldMV : List ℕ
  oldME : List ℕ

def flatRunIsoCheckSpec (w : ℕ) : Spec IsoCheckInput where
  pre := fun x args =>
    let SZ := deleteVertsSociety x.S x.Z
    let Q := canonicalLiftTx x.S.graph x.Z x.Q_orig
    let H := stripBaseH SZ Q
    let H' := stripBaseH' Q x.XQ x.YQ
    let Core := stripInnerCore Q x.XQ x.YQ
    let Bd := boundaryPathsVerts Q
    ⨆ (g : ℕ) (o : ℕ) (nb : ℕ) (zp : ℕ) (bdp : ℕ) (hp' : ℕ) (cp : ℕ) (hop : ℕ)
      (xp : ℕ) (tep : ℕ) (mvp : ℕ) (mep : ℕ) (hp : ℕ),
    ⌜args = [g, o, nb, zp, bdp, hp', cp, hop, xp, tep, mvp, mep, hp] ∧
      x.S.IsValid ∧ (∀ z ∈ x.Z, z ∉ x.S.sites) ∧
      (∀ q ∈ x.Q_orig.paths, ∀ v ∈ q.verts, v ∉ x.Z) ∧
      (∀ q ∈ x.Q_orig.paths, q.IsPathIn x.S.graph {v | v < x.S.graph.n} {e | e < x.S.graph.m}) ∧
      IsPlanarWithSegments SZ Q x.XQ x.YQ ∧
      x.M_Z.length = x.S.graph.n ∧ Wram.markSet x.M_Z = (x.Z : Set ℕ) ∧
      x.M_Bd.length = x.S.graph.n ∧ (∀ v < x.S.graph.n, x.M_Bd.getD v 0 ≠ 0 ↔ v ∈ Bd) ∧
      x.M_H'.length = x.S.graph.n ∧ (∀ v < x.S.graph.n, x.M_H'.getD v 0 ≠ 0 ↔ v ∈ H'.verts) ∧
      x.M_Core.length = x.S.graph.n ∧ (∀ v < x.S.graph.n, x.M_Core.getD v 0 ≠ 0 ↔ v ∈ Core) ∧
      x.M_HOut.length = x.S.graph.n ∧ (∀ v < x.S.graph.n, x.M_HOut.getD v 0 ≠ 0 ↔ v ∈ H.verts ∧ v ∉ H'.verts) ∧
      x.M_Xoff.length = x.S.graph.n ∧ Wram.markSet x.M_Xoff = H.verts ∪ (x.Z : Set ℕ) ∧
      x.M_TxE.length = x.S.graph.m ∧ (∀ e < x.S.graph.m, x.M_TxE.getD e 0 ≠ 0 ↔ ∃ q ∈ x.Q_orig.paths, e ∈ q.edges) ∧
      x.oldMV.length = x.S.graph.n ∧ x.oldME.length = x.S.graph.m ∧
      g + x.S.graph.encode.length < 2 ^ w ∧
      o + x.S.graph.n + 1 < 2 ^ w ∧ nb + (x.S.graph.m + x.S.graph.m) < 2 ^ w ∧
      zp + x.S.graph.n < 2 ^ w ∧ bdp + x.S.graph.n < 2 ^ w ∧ hp' + x.S.graph.n < 2 ^ w ∧
      cp + x.S.graph.n < 2 ^ w ∧ hop + x.S.graph.n < 2 ^ w ∧ xp + x.S.graph.n < 2 ^ w ∧
      tep + x.S.graph.m < 2 ^ w ∧ mvp + x.S.graph.n < 2 ^ w ∧ mep + x.S.graph.m < 2 ^ w ∧
      hp + flatIsoCheckSpace x.S.graph.n x.S.graph.m < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list g x.S.graph.encode * Assn.adj o nb x.S.graph.n (incNbrList x.S.graph) *
      Assn.list zp x.M_Z * Assn.list bdp x.M_Bd * Assn.list hp' x.M_H' *
      Assn.list cp x.M_Core * Assn.list hop x.M_HOut * Assn.list xp x.M_Xoff *
      Assn.list tep x.M_TxE * Assn.list mvp x.oldMV * Assn.list mep x.oldME *
      Assn.free hp (flatIsoCheckSpace x.S.graph.n x.S.graph.m)
  post := fun x args ret =>
    let SZ := deleteVertsSociety x.S x.Z
    let Q := canonicalLiftTx x.S.graph x.Z x.Q_orig
    ⨆ (g : ℕ) (o : ℕ) (nb : ℕ) (zp : ℕ) (bdp : ℕ) (hp' : ℕ) (cp : ℕ) (hop : ℕ)
      (xp : ℕ) (tep : ℕ) (mvp : ℕ) (mep : ℕ) (hp : ℕ) (M_V : List ℕ) (M_E : List ℕ),
    ⌜args = [g, o, nb, zp, bdp, hp', cp, hop, xp, tep, mvp, mep, hp] ∧
      (ret = 0 ∨ ret = 1) ∧
      (ret = 1 ↔ IsIsolatedTransaction SZ Q x.XQ x.YQ) ∧
      M_V.length = x.S.graph.n ∧ M_E.length = x.S.graph.m ∧
      (ret = 1 →
        (∀ v < x.S.graph.n, M_V.getD v 0 ≠ 0 ↔ v ∈ (stripSubgraph SZ Q x.XQ x.YQ).verts) ∧
        (∀ e < x.S.graph.m, M_E.getD e 0 ≠ 0 ↔
          ∃ (_ : edgeMissesZ x.S.graph x.Z e = true),
            delEdgeNewId x.S.graph x.Z e ∈ (stripSubgraph SZ Q x.XQ x.YQ).edges))⌝ *
      Assn.list g x.S.graph.encode * Assn.adj o nb x.S.graph.n (incNbrList x.S.graph) *
      Assn.list zp x.M_Z * Assn.list bdp x.M_Bd * Assn.list hp' x.M_H' *
      Assn.list cp x.M_Core * Assn.list hop x.M_HOut * Assn.list xp x.M_Xoff *
      Assn.list tep x.M_TxE * Assn.list mvp M_V * Assn.list mep M_E *
      Assn.block hp (flatIsoCheckSpace x.S.graph.n x.S.graph.m)

private lemma iso_co_collapse {hp n m numComp : ℕ} {L_comp hitCore : List ℕ}
    {N_comp : ℕ → List ℕ}
    (hnum : numComp ≤ n) (hL : L_comp.length = n) (hst : start N_comp numComp ≤ m + m)
    (hhit : hitCore.length = numComp) :
    Assn.list hp L_comp *
    Assn.adj (hp + n) (hp + n + n + 1) numComp N_comp *
    Assn.block (hp + n + (numComp + 1)) (n - numComp) *
    Assn.block (hp + n + n + 1 + start N_comp numComp) (m + m - start N_comp numComp) *
    Assn.block (hp + n + n + 1 + (m + m)) (n + n + 1) *
    Assn.list (hp + 4 * n + m + m + 2) hitCore *
    Assn.free (hp + 4 * n + m + m + 2 + numComp) (n - numComp) *
    Assn.block (hp + 4 * n + m + m + 2 + n) 2 ≤
    Assn.block hp (flatIsoCheckSpace n m) := by
  have h1 : Assn.list hp L_comp ≤ Assn.block hp n := Assn.list_le_block hL
  have h2 : Assn.adj (hp + n) (hp + n + n + 1) numComp N_comp ≤
      Assn.block (hp + n) (numComp + 1) *
      Assn.block (hp + n + n + 1) (start N_comp numComp) := by
    rw [← adj_eq]
    exact Assn.mul_le_mul_of_le (Assn.list_le_block (length_offsets numComp N_comp))
      (Assn.list_le_block (length_targets numComp N_comp))
  have hhit_blk : Assn.list (hp + 4 * n + m + m + 2) hitCore *
      Assn.free (hp + 4 * n + m + m + 2 + numComp) (n - numComp) ≤
      Assn.block (hp + 4 * n + m + m + 2) n := by
    calc _ ≤ Assn.block (hp + 4 * n + m + m + 2) numComp *
          Assn.block (hp + 4 * n + m + m + 2 + numComp) (n - numComp) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block hhit) (st_free_le_block _ _)
      _ = Assn.block (hp + 4 * n + m + m + 2) n := by rw [st_block_merge rfl]; congr 1; wr_omega
  have hstep : Assn.list hp L_comp *
      Assn.adj (hp + n) (hp + n + n + 1) numComp N_comp *
      Assn.block (hp + n + (numComp + 1)) (n - numComp) *
      Assn.block (hp + n + n + 1 + start N_comp numComp) (m + m - start N_comp numComp) *
      Assn.block (hp + n + n + 1 + (m + m)) (n + n + 1) ≤
      Assn.block hp (4 * n + m + m + 2) := by
      calc _ ≤ Assn.block hp n *
          (Assn.block (hp + n) (numComp + 1) * Assn.block (hp + n + n + 1) (start N_comp numComp)) *
          Assn.block (hp + n + (numComp + 1)) (n - numComp) *
          Assn.block (hp + n + n + 1 + start N_comp numComp) (m + m - start N_comp numComp) *
          Assn.block (hp + n + n + 1 + (m + m)) (n + n + 1) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 h2) le_rfl) le_rfl) le_rfl
      _ = Assn.block hp n *
          (Assn.block (hp + n) (numComp + 1) * Assn.block (hp + n + (numComp + 1)) (n - numComp)) *
          (Assn.block (hp + n + n + 1) (start N_comp numComp) *
            Assn.block (hp + n + n + 1 + start N_comp numComp) (m + m - start N_comp numComp)) *
          Assn.block (hp + n + n + 1 + (m + m)) (n + n + 1) := by ac_rfl
      _ = Assn.block hp (4 * n + m + m + 2) := by
        rw [st_block_merge (a := hp + n) rfl, show numComp + 1 + (n - numComp) = n + 1 by wr_omega,
          st_block_merge (a := hp + n + n + 1) rfl, show start N_comp numComp + (m + m - start N_comp numComp) = m + m by wr_omega,
          st_block_merge (a := hp) rfl, st_block_merge (a := hp) (by wr_omega), st_block_merge (a := hp) (by wr_omega)]
        congr 1; wr_omega
  calc _ ≤ Assn.block hp (4 * n + m + m + 2) * Assn.block (hp + 4 * n + m + m + 2) n *
        Assn.block (hp + 4 * n + m + m + 2 + n) 2 := by
        have hre : Assn.list hp L_comp * Assn.adj (hp + n) (hp + n + n + 1) numComp N_comp *
            Assn.block (hp + n + (numComp + 1)) (n - numComp) *
            Assn.block (hp + n + n + 1 + start N_comp numComp) (m + m - start N_comp numComp) *
            Assn.block (hp + n + n + 1 + (m + m)) (n + n + 1) *
            Assn.list (hp + 4 * n + m + m + 2) hitCore *
            Assn.free (hp + 4 * n + m + m + 2 + numComp) (n - numComp) *
            Assn.block (hp + 4 * n + m + m + 2 + n) 2 =
            (Assn.list hp L_comp * Assn.adj (hp + n) (hp + n + n + 1) numComp N_comp *
              Assn.block (hp + n + (numComp + 1)) (n - numComp) *
              Assn.block (hp + n + n + 1 + start N_comp numComp) (m + m - start N_comp numComp) *
              Assn.block (hp + n + n + 1 + (m + m)) (n + n + 1)) *
            (Assn.list (hp + 4 * n + m + m + 2) hitCore *
              Assn.free (hp + 4 * n + m + m + 2 + numComp) (n - numComp)) *
            Assn.block (hp + 4 * n + m + m + 2 + n) 2 := by ac_rfl
        rw [hre]
        exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hstep hhit_blk) le_rfl
    _ = Assn.block hp (flatIsoCheckSpace n m) := by
      rw [st_block_merge (by wr_omega), st_block_merge (by wr_omega)]
      congr 1; simp only [flatIsoCheckSpace]; wr_omega

set_option maxHeartbeats 1600000 in
theorem flatRunIsoCheck_meets {w : ℕ} {p : Program}
    {f chordsP compOffP checkCompsP vertMaskP edgeMaskP : ℕ}
    (hp : p.procs[f]? = some (flatRunIsoCheck chordsP compOffP checkCompsP vertMaskP edgeMaskP))
    (hchords : Meets w p chordsP ((flatCheckChordsSpec w).withCost fun x _ => 100 * x.1.m + 60))
    (hco : Meets w p compOffP ((compOffSpec w).withCost fun x _ => 260 * x.1.n + 150 * x.1.m + 130))
    (hcc : Meets w p checkCompsP ((flatCheckCompsSpec w).withCost fun x _ => 130 * x.1 + 70 * start x.2.1 x.1 + 60))
    (hvm : Meets w p vertMaskP ((flatBuildStripVertMaskSpec w).withCost fun x _ => 80 * x.1.length + 50))
    (hem : Meets w p edgeMaskP ((flatBuildStripEdgeMaskSpec w).withCost fun x _ => 100 * x.1.m + 60)) :
    Meets w p f ((flatRunIsoCheckSpec w).withCost fun x _ =>
      flatIsoCheckCost x.S.graph.n x.S.graph.m) := by
  sep_enter ⟨S, Z, Q_orig, XQ, YQ, M_Z, M_Bd, M_H', M_Core, M_HOut, M_Xoff, M_TxE, oldMV, oldME⟩ with
    hS hZsites hQnoZ hQpaths hPl hMZlen hMZset hBdlen hBdiff hH'len hH'iff hCorelen hCoreiff
    hHOutlen hHOutiff hXofflen hXoffSet hTxElen hTxEiff holdMV holdME
    hgfit hofit hnbfit hzp hbdp hhp' hcp hhop hxp htep hmvp hmep hhpfit hw
  wr_set n := S.graph.n
  wr_set m := S.graph.m
  wr_set SZ := deleteVertsSociety S Z
  wr_set Q := canonicalLiftTx S.graph Z Q_orig
  have hGval : S.graph.IsValid := hS.1
  have hGenc_len : S.graph.encode.length = 2 + (m + m) := graph_encode_len_st S.graph
  have hG0 : S.graph.encode[0]'(by wr_omega) = n := rfl
  have hG1 : S.graph.encode[1]'(by wr_omega) = m := rfl
  wr_set sCO := 4 * n + m + m + 2
  have hsp_eq : flatIsoCheckSpace n m = sCO + (n + 2) := by
    simp only [flatIsoCheckSpace, sCO]; wr_omega
  sep_apply (congrArg (Assn.free hp_1) hsp_eq)
  sep_apply st_free_split hp_1 sCO (n + 2)
  sep_apply st_free_split (hp_1 + sCO) n 2
  sep_apply st_free_le_block (hp_1 + sCO + n) 2
  apply st_pull_free_to_tank (a := hp_1) (n := sCO)
  sep_step; rw [hG0] at hn_1; subst hn_1
  sep_step; rw [hG1] at hm_1; subst hm_1
  sep_step; sep_step; sep_step -- pCO, pHit, res2
  sep_step from (S.graph, M_Z, M_Core, M_HOut) -- ok1 := chordsP(...)
  have hco_tank : Assn.tank hp_1 sCO = Assn.tank hp_1 (4 * n + 2 * m + 2 + 0) := by
    congr 1; dsimp only [sCO]; wr_omega
  sep_apply hco_tank
  unfold compOffSpec compOffAssn at hco
  sep_step from (S.graph, M_Xoff, 0) with hCO hstCO -- numComp := compOffP(...)
  have hLlen : L.length = n := hCO.1
  have hnum_le : numComp ≤ n := hCO.2.1
  have htank0 : Assn.tank (hp_1 + (4 * n + 2 * m + 2)) 0 = 1 := by simp [Assn.tank, Assn.free]
  sep_apply htank0
  have hhit_sp : Assn.free (hp_1 + sCO) n = Assn.list pHit (List.replicate numComp 0) *
      Assn.free (hp_1 + sCO + numComp) (n - numComp) := by
    change Assn.free (hp_1 + sCO) n = Assn.free pHit numComp * Assn.free (hp_1 + sCO + numComp) (n - numComp)
    rw [show pHit = hp_1 + sCO by dsimp only [sCO]; wr_omega, ← st_free_split, Nat.add_sub_cancel' hnum_le]
  sep_apply hhit_sp
  have hN_bound : ∀ c < numComp, ∀ x ∈ N c, x < M_Core.length := fun c hc x hx =>
    hCorelen.symm ▸ (((hCO.2.2.2.2.2.2.2 c hc).2 x).mp hx).1
  sep_step from (numComp, N, M_Core, M_HOut, List.replicate numComp 0) -- ok2 := checkCompsP(...)
  wr_set hitCore := flatHitCorePrefix N M_Core (List.replicate numComp 0) numComp
  have hhitLen : hitCore.length = numComp := by simp [hitCore, flatHitCorePrefix_length]
  have hL_bound : ∀ v < M_H'.length, M_Xoff.getD v 0 = 0 → L.getD v 0 < hitCore.length := fun v hv hx0 => by
    rw [hhitLen]
    refine hCO.2.2.2.1 v (by rw [hH'len] at hv; exact hv) fun hmem => hmem.2 hx0
  sep_step from (M_H', M_Xoff, L, hitCore, oldMV) -- vertMaskP
  wr_set M_V := flatStripVertMask M_H'.length M_H' M_Xoff L hitCore
  have hMV_len : M_V.length = n := by rw [flatStripVertMask_length, hH'len]
  sep_step from (S.graph, M_TxE, M_V, M_Bd, oldME) -- edgeMaskP
  wr_set M_E := flatStripEdgeMask S.graph M_TxE M_V M_Bd
  have hME_len : M_E.length = m := flatStripEdgeMask_length S.graph M_TxE M_V M_Bd
  -- Collapse workspace
  have hws := iso_co_collapse (hp := hp_1) (n := n) (m := m) (numComp := numComp)
    (L_comp := L) (hitCore := hitCore) (N_comp := N) hnum_le hLlen hstCO hhitLen
  have hpHit_eq : pHit = hp_1 + 4 * n + m + m + 2 := by wr_omega
  have hhit_rem_eq : hp_1 + sCO + numComp = hp_1 + 4 * n + m + m + 2 + numComp := by dsimp only [sCO]; wr_omega
  rw [hpHit_eq, hhit_rem_eq]
  sep_apply hws
  -- Pure equivalence: `ok1 = 1 ∧ ok2 = 1 ↔ IsIsolatedTransaction SZ Q XQ YQ`
  have hCO_set : IsCompOff S.graph ((stripBaseH SZ Q).verts ∪ (Z : Set ℕ)) numComp L N := by
    rwa [← hXoffSet]
  have hok1_le : flatNoBadChordPrefix S.graph M_Z M_Core M_HOut m ≤ 1 :=
    flatNoBadChordPrefix_le_one S.graph M_Z M_Core M_HOut m
  have hok2_le : flatNoBadCompPrefix N M_Core M_HOut numComp ≤ 1 := by
    have : ∀ k, flatNoBadCompPrefix N M_Core M_HOut k ≤ 1 := fun k => by
      induction k with | zero => simp [flatNoBadCompPrefix] | succ k ih => simp only [flatNoBadCompPrefix]; split_ifs <;> wr_omega
    exact this numComp
  have hok1_iff : flatNoBadChordPrefix S.graph M_Z M_Core M_HOut m = 1 ↔
      ∀ (j : Fin m) (u v : ℕ), Joins (S.graph.edge j) u v →
        u ∉ Z → v ∉ Z → u ∈ stripInnerCore Q XQ YQ → v ∈ (stripBaseH SZ Q).verts →
        v ∈ (stripBaseH' Q XQ YQ).verts := by
    rw [flatNoBadChordPrefix_eq_one_iff]
    constructor
    · intro hall j u v hjo huZ hvZ huCore hvH
      by_contra hvNotH'
      have hlt := hS.1 (S.graph.edge j) (List.getElem_mem j.2)
      have hbad := hall j.1 j.2
      have hedge : S.graph.edges.getD j.1 (0, 0) = S.graph.edge j := List.getD_eq_getElem _ _ j.2
      rw [hedge] at hbad
      have hu_lt : u < n := by rcases hjo with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact h1 ▸ hlt.1; exact h2 ▸ hlt.2]
      have hv_lt : v < n := by rcases hjo with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact h2 ▸ hlt.2; exact h1 ▸ hlt.1]
      have huZ0 : M_Z.getD u 0 = 0 := by by_contra hne; exact huZ (Finset.mem_coe.mp (hMZset ▸ ⟨hMZlen.symm ▸ hu_lt, hne⟩))
      have hvZ0 : M_Z.getD v 0 = 0 := by by_contra hne; exact hvZ (Finset.mem_coe.mp (hMZset ▸ ⟨hMZlen.symm ▸ hv_lt, hne⟩))
      have huC : M_Core.getD u 0 ≠ 0 := (hCoreiff u hu_lt).mpr huCore
      have hvO : M_HOut.getD v 0 ≠ 0 := (hHOutiff v hv_lt).mpr ⟨hvH, hvNotH'⟩
      rcases hjo with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hbad ⟨h1.symm ▸ huZ0, h2.symm ▸ hvZ0, Or.inl ⟨h1.symm ▸ huC, h2.symm ▸ hvO⟩⟩
      · exact hbad ⟨h1.symm ▸ hvZ0, h2.symm ▸ huZ0, Or.inr ⟨h2.symm ▸ huC, h1.symm ▸ hvO⟩⟩
    · rintro hch i hi ⟨hz1, hz2, h12 | h21⟩
      · have hlt := hS.1 (S.graph.edges.getD i (0, 0)) (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
        have h1Z : (S.graph.edges.getD i (0, 0)).1 ∉ Z := fun h => by
          have : (S.graph.edges.getD i (0, 0)).1 ∈ Wram.markSet M_Z := hMZset.symm ▸ h
          exact this.2 hz1
        have h2Z : (S.graph.edges.getD i (0, 0)).2 ∉ Z := fun h => by
          have : (S.graph.edges.getD i (0, 0)).2 ∈ Wram.markSet M_Z := hMZset.symm ▸ h
          exact this.2 hz2
        have huC := (hCoreiff _ hlt.1).mp h12.1
        have hvO := (hHOutiff _ hlt.2).mp h12.2
        have hjo : Joins (S.graph.edge ⟨i, hi⟩) (S.graph.edges.getD i (0, 0)).1 (S.graph.edges.getD i (0, 0)).2 := by
          rw [List.getD_eq_getElem _ _ hi]; exact Or.inl ⟨rfl, rfl⟩
        exact hvO.2 (hch ⟨i, hi⟩ _ _ hjo h1Z h2Z huC hvO.1)
      · have hlt := hS.1 (S.graph.edges.getD i (0, 0)) (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
        have h1Z : (S.graph.edges.getD i (0, 0)).1 ∉ Z := fun h => by
          have : (S.graph.edges.getD i (0, 0)).1 ∈ Wram.markSet M_Z := hMZset.symm ▸ h
          exact this.2 hz1
        have h2Z : (S.graph.edges.getD i (0, 0)).2 ∉ Z := fun h => by
          have : (S.graph.edges.getD i (0, 0)).2 ∈ Wram.markSet M_Z := hMZset.symm ▸ h
          exact this.2 hz2
        have hvC := (hCoreiff _ hlt.2).mp h21.1
        have huO := (hHOutiff _ hlt.1).mp h21.2
        have hjo : Joins (S.graph.edge ⟨i, hi⟩) (S.graph.edges.getD i (0, 0)).2 (S.graph.edges.getD i (0, 0)).1 := by
          rw [List.getD_eq_getElem _ _ hi]; exact Or.inr ⟨rfl, rfl⟩
        exact huO.2 (hch ⟨i, hi⟩ _ _ hjo h2Z h1Z hvC huO.1)
  have hok2_iff : flatNoBadCompPrefix N M_Core M_HOut numComp = 1 ↔
      ∀ c < numComp, ¬ ((∃ x ∈ N c, x ∈ stripInnerCore Q XQ YQ) ∧
        (∃ y ∈ N c, y ∈ (stripBaseH SZ Q).verts ∧ y ∉ (stripBaseH' Q XQ YQ).verts)) := by
    rw [flatNoBadCompPrefix_eq_one_iff]
    constructor
    · intro hall c hc ⟨⟨x, hxN, hxC⟩, ⟨y, hyN, hyH, hyNot⟩⟩
      have hxlt := (((hCO.2.2.2.2.2.2.2 c hc).2 x).mp hxN).1
      have hylt := (((hCO.2.2.2.2.2.2.2 c hc).2 y).mp hyN).1
      exact hall c hc ⟨⟨x, hxN, (hCoreiff x hxlt).mpr hxC⟩, ⟨y, hyN, (hHOutiff y hylt).mpr ⟨hyH, hyNot⟩⟩⟩
    · intro hall c hc ⟨⟨x, hxN, hxC⟩, ⟨y, hyN, hyO⟩⟩
      have hxlt := (((hCO.2.2.2.2.2.2.2 c hc).2 x).mp hxN).1
      have hylt := (((hCO.2.2.2.2.2.2.2 c hc).2 y).mp hyN).1
      exact hall c hc ⟨⟨x, hxN, (hCoreiff x hxlt).mp hxC⟩, ⟨y, hyN, (hHOutiff y hylt).mp hyO⟩⟩
  have hQ_noZ' : ∀ q ∈ Q.paths, ∀ v ∈ q.verts, v ∉ Z := by
    intro q hq v hv; rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩; exact hQnoZ q0 hq0 v hv
  have hiso_iff : (flatNoBadChordPrefix S.graph M_Z M_Core M_HOut m = 1 ∧
      flatNoBadCompPrefix N M_Core M_HOut numComp = 1) ↔ IsIsolatedTransaction SZ Q XQ YQ := by
    have hst := strip_isolation_test_iff hS hZsites hPl hQ_noZ' hCO_set
    dsimp only at hst
    rw [hst, hok1_iff, hok2_iff]
  have hMV_ME_of_iso : IsIsolatedTransaction SZ Q XQ YQ →
      (∀ v < n, M_V.getD v 0 ≠ 0 ↔ v ∈ (stripSubgraph SZ Q XQ YQ).verts) ∧
      (∀ e < m, M_E.getD e 0 ≠ 0 ↔
        ∃ (_ : edgeMissesZ S.graph Z e = true),
          delEdgeNewId S.graph Z e ∈ (stripSubgraph SZ Q XQ YQ).edges) := by
    intro hIso
    obtain ⟨hV_char, hE_char⟩ := strip_verts_edges_of_isolated hS hZsites hQnoZ hQpaths hPl hIso hCO_set
    have hMV_ok : ∀ v < n, M_V.getD v 0 ≠ 0 ↔ v ∈ (stripSubgraph SZ Q XQ YQ).verts := by
      intro v hv
      rw [hV_char v, flatStripVertMask_getD_ne_zero_iff M_H'.length M_H' M_Xoff L hitCore (hH'len.symm ▸ hv),
        hH'iff v hv]
      simp only [show v < S.graph.n from hv, true_and]
      have hX0_iff : M_Xoff.getD v 0 = 0 ↔ v ∉ (stripBaseH SZ Q).verts ∧ v ∉ Z := by
        constructor
        · intro h0; exact ⟨fun h => (hXoffSet.symm ▸ Or.inl h : v ∈ Wram.markSet M_Xoff).2 h0,
            fun h => (hXoffSet.symm ▸ Or.inr h : v ∈ Wram.markSet M_Xoff).2 h0⟩
        · rintro ⟨h1, h2⟩; by_contra hne
          have hmem : v ∈ (stripBaseH SZ Q).verts ∪ (Z : Set ℕ) := hXoffSet ▸ ⟨hXofflen.symm ▸ hv, hne⟩
          exact hmem.elim h1 h2
      have hhitCore_iff : ∀ c < numComp, hitCore.getD c 0 ≠ 0 ↔ ∃ x ∈ N c, M_Core.getD x 0 ≠ 0 := by
        intro c hc
        rw [flatHitCorePrefix_getD N M_Core (List.replicate numComp 0) hc (by simp [hc])]
        have hle : flatScanNbrCore (N c) M_Core (N c).length ≤ 1 := by
          generalize (N c).length = l
          induction l with
          | zero => simp [flatScanNbrCore]
          | succ l ih => simp only [flatScanNbrCore]; split_ifs <;> wr_omega
        constructor
        · intro hne
          obtain ⟨j, hj, hm⟩ := (flatScanNbrCore_eq_one_iff (N c) M_Core (N c).length le_rfl).mp (by wr_omega)
          exact ⟨(N c)[j]'hj, List.getElem_mem hj, by rwa [← List.getD_eq_getElem _ 0 hj]⟩
        · rintro ⟨x, hxN, hxC⟩
          rcases List.mem_iff_getElem.mp hxN with ⟨j, hj, rfl⟩
          have h1 := (flatScanNbrCore_eq_one_iff (N c) M_Core (N c).length le_rfl).mpr
            ⟨j, hj, by rwa [List.getD_eq_getElem _ _ hj]⟩
          wr_omega
      constructor
      · rintro (h | ⟨hx0, hhit⟩)
        · exact Or.inl h
        · obtain ⟨hvH, hvZ⟩ := hX0_iff.mp hx0
          have hc_lt : L.getD v 0 < numComp := hCO.2.2.2.1 v hv (fun hm => hm.2 hx0)
          obtain ⟨x, hxN, hxC⟩ := (hhitCore_iff _ hc_lt).mp hhit
          have hxlt := (((hCO.2.2.2.2.2.2.2 _ hc_lt).2 x).mp hxN).1
          exact Or.inr ⟨hvH, hvZ, x, hxN, (hCoreiff x hxlt).mp hxC⟩
      · rintro (h | ⟨hvH, hvZ, x, hxN, hxC⟩)
        · exact Or.inl h
        · have hx0 := hX0_iff.mpr ⟨hvH, hvZ⟩
          have hc_lt : L.getD v 0 < numComp := hCO.2.2.2.1 v hv (fun hm => hm.2 hx0)
          have hxlt := (((hCO.2.2.2.2.2.2.2 _ hc_lt).2 x).mp hxN).1
          refine Or.inr ⟨hx0, (hhitCore_iff _ hc_lt).mpr ⟨x, hxN, (hCoreiff x hxlt).mpr hxC⟩⟩
    refine ⟨hMV_ok, fun e he => ?_⟩
    rw [flatStripEdgeMask_getD_ne_zero_iff S.graph M_TxE M_V M_Bd he, hTxEiff e he]
    have hlt := hS.1 (S.graph.edges.getD e (0, 0)) (by rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he)
    rw [hMV_ok _ hlt.1, hMV_ok _ hlt.2]
    have hbd1 : M_Bd.getD (S.graph.edges.getD e (0, 0)).1 0 = 0 ↔ (S.graph.edges.getD e (0, 0)).1 ∉ boundaryPathsVerts Q := by
      rw [← hBdiff _ hlt.1]; simp
    have hbd2 : M_Bd.getD (S.graph.edges.getD e (0, 0)).2 0 = 0 ↔ (S.graph.edges.getD e (0, 0)).2 ∉ boundaryPathsVerts Q := by
      rw [← hBdiff _ hlt.2]; simp
    rw [hbd1, hbd2]
    have hEc := hE_char e
    constructor
    · intro h; obtain ⟨_, hm, hmem⟩ := hEc.mp ⟨he, h⟩; exact ⟨hm, hmem⟩
    · rintro ⟨hm, hmem⟩; exact (hEc.mpr ⟨he, hm, hmem⟩).2
  sep_step -- if ok1 == 0
  · rw [hok1] at hcond
    have hok1_zero : flatNoBadChordPrefix S.graph M_Z M_Core M_HOut m = 0 := hcond
    have h0_iff : (0 : ℕ) = 1 ↔ IsIsolatedTransaction SZ Q XQ YQ :=
      ⟨fun h => by wr_omega, fun h => by have := (hiso_iff.mpr h).1; wr_omega⟩
    have h0_imp : (0 : ℕ) = 1 → (∀ v < n, M_V.getD v 0 ≠ 0 ↔ v ∈ (stripSubgraph SZ Q XQ YQ).verts) ∧
        (∀ e < m, M_E.getD e 0 ≠ 0 ↔
          ∃ (_ : edgeMissesZ S.graph Z e = true),
            delEdgeNewId S.graph Z e ∈ (stripSubgraph SZ Q XQ YQ).edges) := fun h => by wr_omega
    sep_run
    simp only [flatIsoCheckCost, sCO, hH'len, List.length_replicate, n, m] at *
    wr_omega
  · rw [hok1] at hcond
    have hok1_ne : flatNoBadChordPrefix S.graph M_Z M_Core M_HOut m ≠ 0 := hcond
    have hok1_eq : flatNoBadChordPrefix S.graph M_Z M_Core M_HOut m = 1 := by wr_omega
    have hok2_01 : flatNoBadCompPrefix N M_Core M_HOut numComp = 0 ∨
        flatNoBadCompPrefix N M_Core M_HOut numComp = 1 := by wr_omega
    have hok2_iff' : flatNoBadCompPrefix N M_Core M_HOut numComp = 1 ↔ IsIsolatedTransaction SZ Q XQ YQ := by
      rw [← hiso_iff]; simp [hok1_eq]
    have hok2_imp : flatNoBadCompPrefix N M_Core M_HOut numComp = 1 →
        (∀ v < n, M_V.getD v 0 ≠ 0 ↔ v ∈ (stripSubgraph SZ Q XQ YQ).verts) ∧
        (∀ e < m, M_E.getD e 0 ≠ 0 ↔
          ∃ (_ : edgeMissesZ S.graph Z e = true),
            delEdgeNewId S.graph Z e ∈ (stripSubgraph SZ Q XQ YQ).edges) := fun h => hMV_ME_of_iso (hok2_iff'.mp h)
    sep_run
    simp only [flatIsoCheckCost, sCO, hH'len, List.length_replicate, n, m] at *
    wr_omega

/-! ## 3. `flatDrawStripSoc` (shared helper of `findFlatTransaction` and `stripCuts`) -/

/-- Scratch workspace size for `flatDrawStripSoc` (`outG` + `newId` + `soc`). -/
def flatDrawStripSocSpace (n m xqLen yqLen : ℕ) : ℕ :=
  n + 4 * m + xqLen + yqLen + 5

/-- Time budget for `flatDrawStripSoc` (linear in `S_st.size + G.n + G.m + |XQ| + |YQ|`). -/
def flatDrawStripSocCost (C_disk n m xqLen yqLen : ℕ) : ℕ :=
  C_disk * (n + m + xqLen + yqLen + 1) + 120 * n + 200 * m + 80 * (xqLen + yqLen) + 800

/-- Build the compact renumbered society `S_st = stripRenumberedSociety G M_V M_E XQ YQ`, invoke
`Disk` (`diskP`) on `curHp`, and write `[flag, origV.length, origE.length, rendPtr, rendLen, newHp]`
into `hdrOut[0..5]`. Returns `newHp`. -/
wram_def flatDrawStripSoc (fillP socP diskP : ℕ)
    (g, mv, me, xq, xqLen, yq, yqLen, ovOut, oeOut, hdrOut, pSoc, curHp) {
  n := mem[g]
  m := mem[g + 1]
  unused := fillP(ovOut, n, 0)
  unused := fillP(oeOut, m, 0)
  outG := pSoc
  nid := outG + 2 + m + m
  soc := nid + n
  sLen := socP(g, mv, me, xq, xqLen, yq, yqLen, outG, nid, ovOut, oeOut, soc)
  newHp := diskP(soc, sLen, curHp)
  flag := mem[curHp]
  nV := mem[soc]
  nE := mem[soc + 1]
  rPtr := mem[curHp + 2]
  rLen := mem[curHp + 3]
  mem[hdrOut] := flag
  mem[hdrOut + 1] := nV
  mem[hdrOut + 2] := nE
  mem[hdrOut + 3] := rPtr
  mem[hdrOut + 4] := rLen
  mem[hdrOut + 5] := newHp
  return newHp
}

structure DrawStripInput where
  G : Graph
  M_V : List ℕ
  M_E : List ℕ
  XQ : List ℕ
  YQ : List ℕ
  rem : ℕ

def flatDrawStripSocSpec (w C_disk : ℕ) : Spec DrawStripInput where
  pre := fun x args =>
    let S_st := stripRenumberedSociety x.G x.M_V x.M_E x.XQ x.YQ
    ⨆ (g : ℕ) (mvp : ℕ) (mep : ℕ) (xp : ℕ) (yp : ℕ)
      (ov : ℕ) (oe : ℕ) (hdr : ℕ) (ps : ℕ) (hp : ℕ),
    ⌜args = [g, mvp, mep, xp, x.XQ.length, yp, x.YQ.length, ov, oe, hdr, ps, hp] ∧
      x.G.IsValid ∧ x.M_V.length = x.G.n ∧ x.M_E.length = x.G.m ∧
      (∀ e < x.G.m, x.M_E.getD e 0 ≠ 0 →
        x.M_V.getD (x.G.edges.getD e (0, 0)).1 0 ≠ 0 ∧ x.M_V.getD (x.G.edges.getD e (0, 0)).2 0 ≠ 0) ∧
      (∀ v ∈ x.XQ ++ x.YQ, v < x.G.n ∧ x.M_V.getD v 0 ≠ 0) ∧
      (x.XQ ++ x.YQ).Nodup ∧
      g + x.G.encode.length < 2 ^ w ∧ mvp + x.G.n < 2 ^ w ∧ mep + x.G.m < 2 ^ w ∧
      xp + x.XQ.length < 2 ^ w ∧ yp + x.YQ.length < 2 ^ w ∧
      ov + x.G.n < 2 ^ w ∧ oe + x.G.m < 2 ^ w ∧ hdr + 6 < 2 ^ w ∧
      ps + flatDrawStripSocSpace x.G.n x.G.m x.XQ.length x.YQ.length < 2 ^ w ∧
      hp + C_disk * (S_st.size + 1) + x.rem < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list g x.G.encode * Assn.list mvp x.M_V * Assn.list mep x.M_E *
      Assn.list xp x.XQ * Assn.list yp x.YQ *
      Assn.block ov x.G.n * Assn.block oe x.G.m * Assn.block hdr 6 *
      Assn.free ps (flatDrawStripSocSpace x.G.n x.G.m x.XQ.length x.YQ.length) *
      Assn.free hp (C_disk * (S_st.size + 1) + x.rem)
  post := fun x args ret =>
    let S_st := stripRenumberedSociety x.G x.M_V x.M_E x.XQ x.YQ
    let origV := subOrigV x.G.n (markPred x.M_V)
    let origE := maskOrigE x.G x.M_E
    ⨆ (g : ℕ) (mvp : ℕ) (mep : ℕ) (xp : ℕ) (yp : ℕ)
      (ov : ℕ) (oe : ℕ) (hdr : ℕ) (ps : ℕ) (hp : ℕ)
      (res : Option Rendition) (rPtr : ℕ),
    ⌜args = [g, mvp, mep, xp, x.XQ.length, yp, x.YQ.length, ov, oe, hdr, ps, hp] ∧
      ret ≤ hp + C_disk * (S_st.size + 1) ∧
      (diskFlag res = 1 ↔ S_st.HasOrdinaryRendition) ∧
      (match res with
       | some R_st => R_st.IsRendition S_st ∧ R_st.IsOrdinary ∧
           (liftRendition origV origE R_st).IsRenditionOn x.G (Wram.markSet x.M_V)
             {e | e < x.G.m ∧ x.M_E.getD e 0 ≠ 0} (x.XQ ++ x.YQ) ∧
           (liftRendition origV origE R_st).IsOrdinary
       | none => S_st.HasProperCross)⌝ *
      Assn.list g x.G.encode * Assn.list mvp x.M_V * Assn.list mep x.M_E *
      Assn.list xp x.XQ * Assn.list yp x.YQ *
      Assn.list ov origV * Assn.block (ov + origV.length) (x.G.n - origV.length) *
      Assn.list oe origE * Assn.block (oe + origE.length) (x.G.m - origE.length) *
      (hdr ↦ diskFlag res) * (hdr + 1 ↦ origV.length) * (hdr + 2 ↦ origE.length) *
      (hdr + 3 ↦ rPtr) * (hdr + 4 ↦ (diskWords res).length) * (hdr + 5 ↦ ret) *
      Assn.list rPtr (diskWords res) *
      Assn.block ps (flatDrawStripSocSpace x.G.n x.G.m x.XQ.length x.YQ.length) *
      Assn.free ret x.rem

private lemma block_six_split (a : ℕ) :
    Assn.block a 6 = (⨆ v0, a ↦ v0) * (⨆ v1, a + 1 ↦ v1) * (⨆ v2, a + 2 ↦ v2) *
      (⨆ v3, a + 3 ↦ v3) * (⨆ v4, a + 4 ↦ v4) * (⨆ v5, a + 5 ↦ v5) := by
  have h1 : ∀ p : ℕ, Assn.block p 1 = ⨆ v, p ↦ v := fun p => by
    rw [Assn.block_succ, Assn.block_zero]; simp
  rw [show (6 : ℕ) = 1 + 1 + 1 + 1 + 1 + 1 by rfl,
    Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add,
    h1, h1, h1, h1, h1, h1]

set_option maxHeartbeats 1600000 in
theorem flatDrawStripSoc_meets {w C_disk : ℕ} {p : Program} {f fillP socP diskP : ℕ}
    (hp : p.procs[f]? = some (flatDrawStripSoc fillP socP diskP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hsoc : Meets w p socP ((flatBuildStripSocSpec w).withCost fun (G, _, _, XQ, YQ) _ =>
      60 * G.n + 140 * G.m + 50 * (XQ.length + YQ.length) + 500))
    (hdisk : Meets w p diskP (diskSpec w C_disk)) :
    Meets w p f ((flatDrawStripSocSpec w C_disk).withCost fun x _ =>
      flatDrawStripSocCost C_disk x.G.n x.G.m x.XQ.length x.YQ.length) := by
  sep_enter ⟨G, M_V, M_E, XQ, YQ, rem⟩ with
    hG hMV hME hclosed hXY hnd hgfit hmvp hmep hxp hyp hov hoe hhdr hps hhp hw
  wr_set n := G.n
  wr_set m := G.m
  wr_set S_st := stripRenumberedSociety G M_V M_E XQ YQ
  wr_set origV := subOrigV n (markPred M_V)
  wr_set origE := maskOrigE G M_E
  have hSst_val : S_st.IsValid :=
    stripRenumberedSociety_isValid (S := ⟨G, []⟩) ⟨hG, List.nodup_nil, by simp⟩ hclosed hnd hXY
  have hSst_sz : S_st.size ≤ n + m + XQ.length + YQ.length := by
    have hV : S_st.graph.n ≤ n := subOrigV_length_le n (markPred M_V)
    have hE : S_st.graph.m ≤ m := by
      change (maskSubGraph G M_V M_E).m ≤ m; rw [maskSubGraph_m]; exact maskOrigE_length_le G M_E
    have hSi : S_st.sites.length = XQ.length + YQ.length := by
      simp [S_st, stripRenumberedSociety]
    simp only [Society.size, Graph.size]; wr_omega
  have hGenc_len : G.encode.length = 2 + (m + m) := graph_encode_len_st G
  have hG0 : G.encode[0]'(by wr_omega) = n := rfl
  have hG1 : G.encode[1]'(by wr_omega) = m := rfl
  -- Unpack `ov`, `oe`, `hdr` blocks and split `ps`
  sep_apply (show Assn.block ov n = ⨆ oldOV : List ℕ, ⌜oldOV.length = n⌝ * Assn.list ov oldOV from rfl)
  sep_apply (show Assn.block oe m = ⨆ oldOE : List ℕ, ⌜oldOE.length = m⌝ * Assn.list oe oldOE from rfl)
  sep_apply block_six_split hdr
  have hps_eq : flatDrawStripSocSpace n m XQ.length YQ.length =
      (2 + (m + m)) + (n + (3 + (m + m) + XQ.length + YQ.length)) := by
    simp only [flatDrawStripSocSpace]; wr_omega
  sep_apply (congrArg (Assn.free ps) hps_eq)
  sep_apply st_free_split ps (2 + (m + m)) _
  sep_apply st_free_split (ps + (2 + (m + m))) n (3 + (m + m) + XQ.length + YQ.length)
  sep_step; rw [hG0] at hn_1; subst hn_1
  sep_step; rw [hG1] at hm_1; subst hm_1
  sep_step from (oldOV, 0) -- fillP(ovOut, n, 0)
  sep_step from (oldOE, 0) -- fillP(oeOut, m, 0)
  have hov_free : Assn.list ov (List.replicate n 0) = Assn.free ov n := rfl
  have hoe_free : Assn.list oe (List.replicate m 0) = Assn.free oe m := rfl
  sep_apply hov_free
  sep_apply hoe_free
  sep_step; sep_step; sep_step -- outG, nid, soc
  have hnid_eq : ps + (2 + (m + m)) = ps + 2 + m + m := by wr_omega
  have hsoc_eq : ps + 2 + m + m + n = nid + n := by wr_omega
  rw [hnid_eq, hsoc_eq]
  sep_step from (G, M_V, M_E, XQ, YQ) -- sLen := socP(...)
  -- Split credits for `diskSpec`
  have hSst_enc_le : S_st.encode.length ≤ 3 + (m + m) + XQ.length + YQ.length := by
    simp only [Society.encode, encList, List.length_append, List.length_cons, graph_encode_len_st]
    have hEm : S_st.graph.m ≤ m := by
      change (maskSubGraph G M_V M_E).m ≤ m; rw [maskSubGraph_m]; exact maskOrigE_length_le G M_E
    have hSi : S_st.sites.length = XQ.length + YQ.length := by simp [S_st, stripRenumberedSociety]
    wr_omega
  have hsoc_fit : nid + n + S_st.encode.length < 2 ^ w := by
    simp only [flatDrawStripSocSpace] at hps; wr_omega
  have hdisk_fit : hp_1 + C_disk * (S_st.size + 1) + rem < 2 ^ w := hhp
  sep_step from (S_st, rem) with hsLen hb1 hb2 hb3 hv_le hMB_len hMB_set hBag hRes -- newHp := diskP(...)
  have hSst_enc_ge2 : 2 ≤ S_st.encode.length := by
    simp only [Society.encode, List.length_append, graph_encode_len_st]; wr_omega
  have hSst0 : S_st.encode[0]'(by wr_omega) = origV.length := by
    change S_st.graph.n = origV.length; rfl
  have hSst1 : S_st.encode[1]'(by wr_omega) = origE.length := by
    change S_st.graph.m = origE.length; exact maskSubGraph_m G M_V M_E
  sep_step -- flag := mem[curHp]
  sep_step -- nV := mem[soc]
  sep_step -- nE := mem[soc + 1]
  rw [hSst0] at hnV; rw [hSst1] at hnE; subst hnV hnE
  sep_step -- rPtr := mem[curHp + 2]
  sep_step -- rLen := mem[curHp + 3]
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step -- store hdr[0..5]
  -- Collapse `pSoc` back to `Assn.block ps (flatDrawStripSocSpace n m XQ.length YQ.length)`
  have hsoc_blk : Assn.list (nid + n) S_st.encode *
      Assn.block (nid + n + S_st.encode.length) (3 + (m + m) + XQ.length + YQ.length - S_st.encode.length) ≤
      Assn.block (nid + n) (3 + (m + m) + XQ.length + YQ.length) := by
    have hle : S_st.encode.length ≤ 3 + (m + m) + XQ.length + YQ.length := by
      simp only [Society.encode, encList, List.length_append, List.length_cons, graph_encode_len_st]
      have hEm : S_st.graph.m ≤ m := by
        change (maskSubGraph G M_V M_E).m ≤ m; rw [maskSubGraph_m]; exact maskOrigE_length_le G M_E
      have hSi : S_st.sites.length = XQ.length + YQ.length := by simp [S_st, stripRenumberedSociety]
      wr_omega
    calc _ ≤ Assn.block (nid + n) S_st.encode.length *
          Assn.block (nid + n + S_st.encode.length) (3 + (m + m) + XQ.length + YQ.length - S_st.encode.length) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
      _ = Assn.block (nid + n) (3 + (m + m) + XQ.length + YQ.length) := by
        rw [st_block_merge rfl]; congr 1; wr_omega
  sep_apply hsoc_blk
  sep_apply st_block_merge (a := ps) (n := 2 + (m + m)) (b := ps + 2 + m + m) (m := n) (by wr_omega)
  sep_apply st_block_merge (a := ps) (n := 2 + (m + m) + n) (b := nid + n)
    (m := 3 + (m + m) + XQ.length + YQ.length) (by wr_omega)
  have hps_final : 2 + (m + m) + n + (3 + (m + m) + XQ.length + YQ.length) =
      flatDrawStripSocSpace n m XQ.length YQ.length := by
    simp only [flatDrawStripSocSpace]; wr_omega
  rw [hps_final]
  -- Drop `diskP`'s header & intermediate blocks to `Assn.gc` (keeping `Assn.list outPtr (diskWords res)` and `Assn.free newHp rem`)
  have hflag_iff : diskFlag res = 1 ↔ S_st.HasOrdinaryRendition := by
    cases res with
    | none =>
      simp only [diskFlag, Nat.zero_ne_one, false_iff]
      rw [lemma_8_3_iff hSst_val]
      exact not_not.mpr hRes
    | some R_st =>
      simp only [diskFlag, true_iff]
      exact ⟨R_st, hRes.1, hRes.2.1⟩
  have hmatch : match res with
      | some R_st => R_st.IsRendition S_st ∧ R_st.IsOrdinary ∧
          (liftRendition origV origE R_st).IsRenditionOn G (Wram.markSet M_V)
            {e | e < m ∧ M_E.getD e 0 ≠ 0} (XQ ++ YQ) ∧
          (liftRendition origV origE R_st).IsOrdinary
      | none => S_st.HasProperCross := by
    cases res with
    | none => exact hRes
    | some R_st =>
      obtain ⟨hL1, hL2⟩ := liftRendition_isRenditionOn hG hMV hclosed hXY hRes.1 hRes.2.1
      exact ⟨hRes.1, hRes.2.1, hL1, hL2⟩
  have hC : (C_disk : ℤ) * (S_st.size + 1) ≤ C_disk * (n + m + XQ.length + YQ.length + 1) := by
    have := Nat.mul_le_mul_left C_disk (Nat.add_le_add_right hSst_sz 1); exact Int.ofNat_le.mpr this
  sep_run
  refine le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc ?_) ?_) (le_of_eq Assn.gc_mul_gc)
  · rw [h, h_1]
    dsimp only [flatDrawStripSocCost, n, m]
    push_cast; wr_linarith
  · exact ((Assn.noDebt_pointsTo _ _).mul ((Assn.noDebt_pointsTo _ _).mul
      ((Assn.noDebt_pointsTo _ _).mul ((Assn.noDebt_pointsTo _ _).mul
      ((Assn.noDebt_block _ _).mul ((Assn.noDebt_list _ _).mul
      ((Assn.noDebt_block _ _).mul (Assn.noDebt_block _ _)))))))).le_gc
  cases res <;> exact hmatch

/-! ## 4. `flatTestBlockIsoAndFlat` (composing masks + isolation check + `flatDrawStripSoc`) -/

/-- Persistent fixed-size output buffer size for one candidate block test (independent of `C_disk`):
`[xqLen, yqLen, flag, nV, nE, rendPtr, rendLen, newHp]` (8 words) + `XQ` (`sLen`) + `YQ` (`sLen`)
+ `M_V` (`n`) + `M_E` (`m`) + `origV` (`n`) + `origE` (`m`). -/
def flatBlockOutSpace (n m sLen : ℕ) : ℕ :=
  8 + 2 * sLen + 2 * n + 2 * m

/-- Scratch workspace size for one candidate block test (independent of `C_disk`). -/
def flatBlockScratchSpace (n m sLen : ℕ) : ℕ :=
  flatBlockMasksSpace n m + flatIsoCheckSpace n m + (n + 4 * m + 2 * sLen + 5)

/-- Time budget for one candidate block test (linear in `S.size + P.encode.length`). -/
def flatBlockTestCost (C_disk n m sLen txLen : ℕ) : ℕ :=
  (C_disk + 4500) * (n + m + sLen + txLen + 1)

/-- Output assertion for `flatTestBlockIsoAndFlat` on a hit (`flag = 1`): owns the fixed-size
`outBuf` (holding `XQ, YQ, M_V, M_E, origV, origE` and header `[xqLen, yqLen, 1, nV, nE, rPtr, rLen, newHp]`)
plus `Assn.list rPtr R_st.encode` in the bump-allocated heap. -/
def flatBlockHitOut (outBuf newHp : ℕ) (S : Society) (Z : Finset ℕ) (Q : Transaction)
    (XQ YQ : List ℕ) : Assn :=
  let n := S.graph.n
  let m := S.graph.m
  let sLen := S.sites.length
  let SZ := deleteVertsSociety S Z
  ⨆ (M_V : List ℕ) (M_E : List ℕ) (R_st : Rendition) (rPtr : ℕ),
  let S_st := stripRenumberedSociety S.graph M_V M_E XQ YQ
  let origV := subOrigV n (markPred M_V)
  let origE := maskOrigE S.graph M_E
  ⌜M_V.length = n ∧ M_E.length = m ∧
    (∀ v < n, M_V.getD v 0 ≠ 0 ↔ v ∈ (stripSubgraph SZ Q XQ YQ).verts) ∧
    (∀ e < m, M_E.getD e 0 ≠ 0 ↔
      ∃ (_ : edgeMissesZ S.graph Z e = true), delEdgeNewId S.graph Z e ∈ (stripSubgraph SZ Q XQ YQ).edges) ∧
    R_st.IsRendition S_st ∧ R_st.IsOrdinary ∧
    (liftRendition origV origE R_st).IsRenditionOn S.graph (stripSubgraph SZ Q XQ YQ).verts
      {e | e < m ∧ M_E.getD e 0 ≠ 0} (XQ ++ YQ) ∧
    (liftRendition origV origE R_st).IsOrdinary⌝ *
  (outBuf ↦ XQ.length) * (outBuf + 1 ↦ YQ.length) *
  (outBuf + 2 ↦ 1) * (outBuf + 3 ↦ origV.length) * (outBuf + 4 ↦ origE.length) *
  (outBuf + 5 ↦ rPtr) * (outBuf + 6 ↦ R_st.encode.length) * (outBuf + 7 ↦ newHp) *
  Assn.list (outBuf + 8) XQ * Assn.block (outBuf + 8 + XQ.length) (sLen - XQ.length) *
  Assn.list (outBuf + 8 + sLen) YQ * Assn.block (outBuf + 8 + sLen + YQ.length) (sLen - YQ.length) *
  Assn.list (outBuf + 8 + 2 * sLen) M_V *
  Assn.list (outBuf + 8 + 2 * sLen + n) M_E *
  Assn.list (outBuf + 8 + 2 * sLen + n + m) origV * Assn.block (outBuf + 8 + 2 * sLen + n + m + origV.length) (n - origV.length) *
  Assn.list (outBuf + 8 + 2 * sLen + 2 * n + m) origE * Assn.block (outBuf + 8 + 2 * sLen + 2 * n + m + origE.length) (m - origE.length) *
  Assn.list rPtr R_st.encode

/-- Test whether slice `lo .. hi - 1` of oriented `tx` is both isolated and flat in
`deleteVertsSociety S Z`. Writes `flag ∈ {0, 1}` at `mem[outBuf + 2]` and (on `flag = 1`) leaves
`flatBlockHitOut` in `outBuf` + `Assn.list rPtr R_st.encode`. Returns `newHp`. -/
wram_def flatTestBlockIsoAndFlat (fillP masksP isoP drawP : ℕ)
    (g, o, nb, sitesPtr, sitesLen, xPtr, xLen, yPtr, yLen, tx, lo, hi, mZ, outBuf, scratch, curHp) {
  n := mem[g]
  m := mem[g + 1]
  unused := fillP(scratch, 13 * n + 7 * m + 2 * sitesLen + 17, 0)
  pMasks := scratch
  pIso := pMasks + 7 * n + m + 8
  pSoc := pIso + 5 * n + 2 * m + 4
  xqBuf := outBuf + 8
  yqBuf := xqBuf + sitesLen
  mvOut := yqBuf + sitesLen
  meOut := mvOut + n
  ovOut := meOut + m
  oeOut := ovOut + n
  unused := masksP(n, m, sitesPtr, sitesLen, xPtr, xLen, yPtr, yLen, tx, lo, hi, mZ, xqBuf, yqBuf, outBuf, pMasks)
  isoOk := isoP(g, o, nb, mZ, pMasks + n, pMasks + 2 * n, pMasks + 3 * n, pMasks + 5 * n, pMasks + 6 * n, pMasks + 7 * n, mvOut, meOut, pIso)
  if isoOk == 0 {
    mem[outBuf + 2] := 0
    return curHp
  }
  xqLen := mem[outBuf]
  yqLen := mem[outBuf + 1]
  newHp := drawP(g, mvOut, meOut, xqBuf, xqLen, yqBuf, yqLen, ovOut, oeOut, outBuf + 2, pSoc, curHp)
  return newHp
}

structure BlockTestInput where
  S : Society
  Z : Finset ℕ
  X : List ℕ
  Y : List ℕ
  P : Transaction
  lo : ℕ
  hi : ℕ
  M_Z : List ℕ
  rem : ℕ

def flatTestBlockIsoAndFlatSpec (w C_disk : ℕ) : Spec BlockTestInput where
  pre := fun x args =>
    let SZ := deleteVertsSociety x.S x.Z
    let Q_orig : Transaction := ⟨(x.P.paths.drop x.lo).take (x.hi - x.lo)⟩
    let Q := canonicalLiftTx x.S.graph x.Z Q_orig
    let Plo := x.P.paths.getD x.lo ⟨[], []⟩
    let Phi := x.P.paths.getD (x.hi - 1) ⟨[], []⟩
    let XQ := subSlice x.X (x.X.idxOf Plo.first) (x.X.idxOf Phi.first)
    let YQ := subSlice x.Y (x.Y.idxOf Phi.last) (x.Y.idxOf Plo.last)
    ⨆ (g : ℕ) (o : ℕ) (nb : ℕ) (sp : ℕ) (xp : ℕ) (yp : ℕ)
      (tx : ℕ) (zp : ℕ) (outBuf : ℕ) (scr : ℕ) (hp : ℕ),
    ⌜args = [g, o, nb, sp, x.S.sites.length, xp, x.X.length, yp, x.Y.length,
        tx, x.lo, x.hi, zp, outBuf, scr, hp] ∧
      x.S.IsValid ∧ (∀ z ∈ x.Z, z ∉ x.S.sites) ∧
      x.lo + 1 < x.hi ∧ x.hi ≤ x.P.paths.length ∧
      x.M_Z.length = x.S.graph.n ∧ Wram.markSet x.M_Z = (x.Z : Set ℕ) ∧
      (∀ v ∈ x.X, v ∈ x.S.sites) ∧ (∀ v ∈ x.Y, v ∈ x.S.sites) ∧
      x.X.Nodup ∧ x.Y.Nodup ∧ (XQ ++ YQ).Nodup ∧
      x.X.length ≤ x.S.sites.length ∧ x.Y.length ≤ x.S.sites.length ∧
      Plo.first ∈ x.X ∧ Phi.first ∈ x.X ∧ x.X.idxOf Plo.first ≤ x.X.idxOf Phi.first ∧
      Phi.last ∈ x.Y ∧ Plo.last ∈ x.Y ∧ x.Y.idxOf Phi.last ≤ x.Y.idxOf Plo.last ∧
      (∀ q ∈ x.P.paths, q.verts ≠ [] ∧ (∀ v ∈ q.verts, v < x.S.graph.n) ∧ (∀ e ∈ q.edges, e < x.S.graph.m)) ∧
      (∀ q ∈ Q_orig.paths, ∀ v ∈ q.verts, v ∉ x.Z) ∧
      (∀ q ∈ Q_orig.paths, q.IsPathIn x.S.graph {v | v < x.S.graph.n} {e | e < x.S.graph.m}) ∧
      IsPlanarWithSegments SZ Q XQ YQ ∧
      g + x.S.graph.encode.length < 2 ^ w ∧
      o + x.S.graph.n + 1 < 2 ^ w ∧ nb + (x.S.graph.m + x.S.graph.m) < 2 ^ w ∧
      sp + x.S.sites.length < 2 ^ w ∧ xp + x.X.length < 2 ^ w ∧ yp + x.Y.length < 2 ^ w ∧
      tx + x.P.encode.length < 2 ^ w ∧ zp + x.S.graph.n < 2 ^ w ∧
      outBuf + flatBlockOutSpace x.S.graph.n x.S.graph.m x.S.sites.length < 2 ^ w ∧
      scr + flatBlockScratchSpace x.S.graph.n x.S.graph.m x.S.sites.length < 2 ^ w ∧
      hp + C_disk * (x.S.graph.n + x.S.graph.m + x.S.sites.length + 1) + x.rem < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list g x.S.graph.encode * Assn.adj o nb x.S.graph.n (incNbrList x.S.graph) *
      Assn.list sp x.S.sites * Assn.list xp x.X * Assn.list yp x.Y *
      Assn.list tx x.P.encode * Assn.list zp x.M_Z *
      Assn.block outBuf (flatBlockOutSpace x.S.graph.n x.S.graph.m x.S.sites.length) *
      Assn.block scr (flatBlockScratchSpace x.S.graph.n x.S.graph.m x.S.sites.length) *
      Assn.free hp (C_disk * (x.S.graph.n + x.S.graph.m + x.S.sites.length + 1) + x.rem)
  post := fun x args ret =>
    let SZ := deleteVertsSociety x.S x.Z
    let Q_orig : Transaction := ⟨(x.P.paths.drop x.lo).take (x.hi - x.lo)⟩
    let Q := canonicalLiftTx x.S.graph x.Z Q_orig
    let Plo := x.P.paths.getD x.lo ⟨[], []⟩
    let Phi := x.P.paths.getD (x.hi - 1) ⟨[], []⟩
    let XQ := subSlice x.X (x.X.idxOf Plo.first) (x.X.idxOf Phi.first)
    let YQ := subSlice x.Y (x.Y.idxOf Phi.last) (x.Y.idxOf Plo.last)
    ⨆ (g : ℕ) (o : ℕ) (nb : ℕ) (sp : ℕ) (xp : ℕ) (yp : ℕ)
      (tx : ℕ) (zp : ℕ) (outBuf : ℕ) (scr : ℕ) (hp : ℕ) (flag : ℕ),
    ⌜args = [g, o, nb, sp, x.S.sites.length, xp, x.X.length, yp, x.Y.length,
        tx, x.lo, x.hi, zp, outBuf, scr, hp] ∧
      (flag = 0 ∨ flag = 1) ∧
      (flag = 1 ↔ IsIsolatedTransaction SZ Q XQ YQ ∧ IsFlatTransaction SZ Q XQ YQ) ∧
      ret ≤ hp + C_disk * (x.S.graph.n + x.S.graph.m + x.S.sites.length + 1)⌝ *
      Assn.list g x.S.graph.encode * Assn.adj o nb x.S.graph.n (incNbrList x.S.graph) *
      Assn.list sp x.S.sites * Assn.list xp x.X * Assn.list yp x.Y *
      Assn.list tx x.P.encode * Assn.list zp x.M_Z *
      (if flag = 1 then flatBlockHitOut outBuf ret x.S x.Z Q XQ YQ
       else Assn.block outBuf 2 * (outBuf + 2 ↦ 0) *
         Assn.block (outBuf + 3) (5 + 2 * x.S.sites.length + 2 * x.S.graph.n + 2 * x.S.graph.m)) *
      Assn.block scr (flatBlockScratchSpace x.S.graph.n x.S.graph.m x.S.sites.length) *
      Assn.free ret x.rem

private lemma st_drop_cred_right {c : ℤ} {A B F : Assn} (hF : Assn.NoDebt F)
    (hperm : A = B * F) (hc : 0 ≤ c) : $ c * A ≤ B * Assn.gc := by
  rw [hperm]
  calc $ c * (B * F) = B * ($ c * F) := by ac_rfl
    _ ≤ B * (Assn.gc * Assn.gc) :=
      Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le (Assn.credits_le_gc hc) hF.le_gc)
    _ = B * Assn.gc := by rw [Assn.gc_mul_gc]

private lemma st_drop_cred_right_le {c : ℤ} {A B B' F : Assn} (hF : Assn.NoDebt F)
    (hB : B ≤ B') (hperm : A = B * F) (hc : 0 ≤ c) : $ c * A ≤ B' * Assn.gc := by
  rw [hperm]
  calc $ c * (B * F) = B * ($ c * F) := by ac_rfl
    _ ≤ B' * (Assn.gc * Assn.gc) :=
      Assn.mul_le_mul_of_le hB (Assn.mul_le_mul_of_le (Assn.credits_le_gc hc) hF.le_gc)
    _ = B' * Assn.gc := by rw [Assn.gc_mul_gc]

private lemma st_outBuf_split (outBuf n m sLen : ℕ) :
    Assn.block outBuf (flatBlockOutSpace n m sLen) =
      Assn.block outBuf 2 *
      Assn.block (outBuf + 2) 6 *
      Assn.block (outBuf + 8) sLen *
      Assn.block (outBuf + 8 + sLen) sLen *
      Assn.block (outBuf + 8 + sLen + sLen) n *
      Assn.block (outBuf + 8 + sLen + sLen + n) m *
      Assn.block (outBuf + 8 + sLen + sLen + n + m) n *
      Assn.block (outBuf + 8 + sLen + sLen + n + m + n) m := by
  have hout_eq : flatBlockOutSpace n m sLen = 2 + (6 + (sLen + (sLen + (n + (m + (n + m)))))) := by
    simp only [flatBlockOutSpace]; wr_omega
  rw [hout_eq, Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add,
      Assn.block_add, Assn.block_add, Assn.block_add]
  simp only [← Nat.add_assoc, mul_assoc]

private lemma st_masks_to_block {scr n m : ℕ} {M_Bd M_H' M_Core M_HOut M_Xoff M_TxE : List ℕ}
    (hBd : M_Bd.length = n) (hH' : M_H'.length = n) (hCore : M_Core.length = n)
    (hHOut : M_HOut.length = n) (hXoff : M_Xoff.length = n) (hTxE : M_TxE.length = m) :
    Assn.block scr n *
      Assn.list (scr + n) M_Bd * Assn.list (scr + 2 * n) M_H' * Assn.list (scr + 3 * n) M_Core *
      Assn.block (scr + 4 * n) n * Assn.list (scr + 5 * n) M_HOut * Assn.list (scr + 6 * n) M_Xoff *
      Assn.list (scr + 7 * n) M_TxE * Assn.block (scr + 7 * n + m) 8 ≤
      Assn.block scr (flatBlockMasksSpace n m) := by
  calc _ ≤ Assn.block scr n * Assn.block (scr + n) n * Assn.block (scr + 2 * n) n *
        Assn.block (scr + 3 * n) n * Assn.block (scr + 4 * n) n * Assn.block (scr + 5 * n) n *
        Assn.block (scr + 6 * n) n * Assn.block (scr + 7 * n) m * Assn.block (scr + 7 * n + m) 8 :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          le_rfl (Assn.list_le_block hBd)) (Assn.list_le_block hH')) (Assn.list_le_block hCore))
          le_rfl) (Assn.list_le_block hHOut)) (Assn.list_le_block hXoff))
          (Assn.list_le_block hTxE)) le_rfl
    _ = Assn.block scr (flatBlockMasksSpace n m) := by
      rw [st_block_merge rfl, st_block_merge (by wr_omega), st_block_merge (by wr_omega),
        st_block_merge (by wr_omega), st_block_merge (by wr_omega), st_block_merge (by wr_omega),
        st_block_merge (by wr_omega), st_block_merge (by wr_omega)]
      congr 1; simp only [flatBlockMasksSpace]; wr_omega

private lemma st_outBuf_miss_iso {outBuf n m sLen : ℕ}
    {XQ YQ oldXQ oldYQ M_V M_E : List ℕ}
    (hxle : XQ.length ≤ sLen) (hyle : YQ.length ≤ sLen)
    (holdXQ : oldXQ.length = sLen) (holdYQ : oldYQ.length = sLen)
    (hMV : M_V.length = n) (hME : M_E.length = m) :
    (outBuf ↦ XQ.length) * (outBuf + 1 ↦ YQ.length) *
      Assn.block (outBuf + 3) 5 *
      Assn.list (outBuf + 8) XQ * Assn.list (outBuf + 8 + XQ.length) (oldXQ.drop XQ.length) *
      Assn.list (outBuf + 8 + sLen) YQ * Assn.list (outBuf + 8 + sLen + YQ.length) (oldYQ.drop YQ.length) *
      Assn.list (outBuf + 8 + sLen + sLen) M_V * Assn.list (outBuf + 8 + sLen + sLen + n) M_E *
      Assn.block (outBuf + 8 + sLen + sLen + n + m) n * Assn.block (outBuf + 8 + sLen + sLen + n + m + n) m ≤
      Assn.block outBuf 2 * Assn.block (outBuf + 3) (5 + 2 * sLen + 2 * n + 2 * m) := by
  have hl : (outBuf ↦ XQ.length) * (outBuf + 1 ↦ YQ.length) ≤ Assn.block outBuf 2 :=
    (Assn.mul_le_mul_of_le (st_pt_le_block _ _) (st_pt_le_block _ _)).trans (le_of_eq (st_block_merge rfl))
  have hx : Assn.list (outBuf + 8) XQ * Assn.list (outBuf + 8 + XQ.length) (oldXQ.drop XQ.length) ≤
      Assn.block (outBuf + 8) sLen := by
    calc _ ≤ Assn.block (outBuf + 8) XQ.length * Assn.block (outBuf + 8 + XQ.length) (sLen - XQ.length) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.list_le_block (by simp; wr_omega))
      _ = Assn.block (outBuf + 8) sLen := by rw [st_block_merge rfl]; congr 1; wr_omega
  have hy : Assn.list (outBuf + 8 + sLen) YQ * Assn.list (outBuf + 8 + sLen + YQ.length) (oldYQ.drop YQ.length) ≤
      Assn.block (outBuf + 8 + sLen) sLen := by
    calc _ ≤ Assn.block (outBuf + 8 + sLen) YQ.length * Assn.block (outBuf + 8 + sLen + YQ.length) (sLen - YQ.length) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.list_le_block (by simp; wr_omega))
      _ = Assn.block (outBuf + 8 + sLen) sLen := by rw [st_block_merge rfl]; congr 1; wr_omega
  have hre : ∀ a b c d e f g h i j k : Assn,
      a * b * c * d * e * f * g * h * i * j * k = (a * b) * (c * (d * e) * (f * g) * h * i * j * k) := by
    intro a b c d e f g h i j k; simp only [mul_assoc]
  rw [hre]
  refine Assn.mul_le_mul_of_le hl ?_
  calc _ ≤ Assn.block (outBuf + 3) 5 * Assn.block (outBuf + 8) sLen * Assn.block (outBuf + 8 + sLen) sLen *
        Assn.block (outBuf + 8 + sLen + sLen) n * Assn.block (outBuf + 8 + sLen + sLen + n) m *
        Assn.block (outBuf + 8 + sLen + sLen + n + m) n * Assn.block (outBuf + 8 + sLen + sLen + n + m + n) m :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hx) hy)
        (Assn.list_le_block hMV)) (Assn.list_le_block hME)) le_rfl) le_rfl
    _ = Assn.block (outBuf + 3) (5 + 2 * sLen + 2 * n + 2 * m) := by
      rw [st_block_merge (by wr_omega), st_block_merge (by wr_omega), st_block_merge (by wr_omega),
        st_block_merge (by wr_omega), st_block_merge (by wr_omega), st_block_merge (by wr_omega)]
      congr 1; wr_omega

private lemma st_outBuf_miss_draw {outBuf n m sLen a3 a4 a5 a6 a7 : ℕ}
    {XQ YQ oldXQ oldYQ M_V M_E ov oe : List ℕ}
    (hxle : XQ.length ≤ sLen) (hyle : YQ.length ≤ sLen)
    (holdXQ : oldXQ.length = sLen) (holdYQ : oldYQ.length = sLen)
    (hMV : M_V.length = n) (hME : M_E.length = m) (hov : ov.length ≤ n) (hoe : oe.length ≤ m) :
    (outBuf ↦ XQ.length) * (outBuf + 1 ↦ YQ.length) *
      (outBuf + 2 + 1 ↦ a3) * (outBuf + 2 + 2 ↦ a4) * (outBuf + 2 + 3 ↦ a5) * (outBuf + 2 + 4 ↦ a6) * (outBuf + 2 + 5 ↦ a7) *
      Assn.list (outBuf + 8) XQ * Assn.list (outBuf + 8 + XQ.length) (oldXQ.drop XQ.length) *
      Assn.list (outBuf + 8 + sLen) YQ * Assn.list (outBuf + 8 + sLen + YQ.length) (oldYQ.drop YQ.length) *
      Assn.list (outBuf + 8 + sLen + sLen) M_V * Assn.list (outBuf + 8 + sLen + sLen + n) M_E *
      Assn.list (outBuf + 8 + sLen + sLen + n + m) ov *
      Assn.block (outBuf + 8 + sLen + sLen + n + m + ov.length) (n - ov.length) *
      Assn.list (outBuf + 8 + sLen + sLen + n + m + n) oe *
      Assn.block (outBuf + 8 + sLen + sLen + n + m + n + oe.length) (m - oe.length) ≤
      Assn.block outBuf 2 * Assn.block (outBuf + 3) (5 + 2 * sLen + 2 * n + 2 * m) := by
  have h5 : (outBuf + 2 + 1 ↦ a3) * (outBuf + 2 + 2 ↦ a4) * (outBuf + 2 + 3 ↦ a5) *
      (outBuf + 2 + 4 ↦ a6) * (outBuf + 2 + 5 ↦ a7) ≤ Assn.block (outBuf + 3) 5 := by
    calc _ ≤ Assn.block (outBuf + 3) 1 * Assn.block (outBuf + 4) 1 * Assn.block (outBuf + 5) 1 *
          Assn.block (outBuf + 6) 1 * Assn.block (outBuf + 7) 1 :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (st_pt_le_block _ _) (st_pt_le_block _ _)) (st_pt_le_block _ _))
          (st_pt_le_block _ _)) (st_pt_le_block _ _)
      _ = Assn.block (outBuf + 3) 5 := by
        rw [st_block_merge (by wr_omega), st_block_merge (by wr_omega), st_block_merge (by wr_omega), st_block_merge (by wr_omega)]
  have hov_b : Assn.list (outBuf + 8 + sLen + sLen + n + m) ov *
      Assn.block (outBuf + 8 + sLen + sLen + n + m + ov.length) (n - ov.length) ≤
      Assn.block (outBuf + 8 + sLen + sLen + n + m) n := by
    calc _ ≤ Assn.block (outBuf + 8 + sLen + sLen + n + m) ov.length *
          Assn.block (outBuf + 8 + sLen + sLen + n + m + ov.length) (n - ov.length) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
      _ = Assn.block (outBuf + 8 + sLen + sLen + n + m) n := by rw [st_block_merge rfl]; congr 1; wr_omega
  have hoe_b : Assn.list (outBuf + 8 + sLen + sLen + n + m + n) oe *
      Assn.block (outBuf + 8 + sLen + sLen + n + m + n + oe.length) (m - oe.length) ≤
      Assn.block (outBuf + 8 + sLen + sLen + n + m + n) m := by
    calc _ ≤ Assn.block (outBuf + 8 + sLen + sLen + n + m + n) oe.length *
          Assn.block (outBuf + 8 + sLen + sLen + n + m + n + oe.length) (m - oe.length) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
      _ = Assn.block (outBuf + 8 + sLen + sLen + n + m + n) m := by rw [st_block_merge rfl]; congr 1; wr_omega
  have hre : ∀ l1 l2 p3 p4 p5 p6 p7 x1 x2 y1 y2 mv me o1 o2 e1 e2 : Assn,
      l1 * l2 * p3 * p4 * p5 * p6 * p7 * x1 * x2 * y1 * y2 * mv * me * o1 * o2 * e1 * e2 =
      l1 * l2 * (p3 * p4 * p5 * p6 * p7) * x1 * x2 * y1 * y2 * mv * me * (o1 * o2) * (e1 * e2) := by
    intro l1 l2 p3 p4 p5 p6 p7 x1 x2 y1 y2 mv me o1 o2 e1 e2; simp only [mul_assoc]
  rw [hre]
  refine le_trans ?_ (st_outBuf_miss_iso hxle hyle holdXQ holdYQ hMV hME)
  refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl h5) le_rfl) le_rfl)
      le_rfl) le_rfl) le_rfl) le_rfl) hov_b) hoe_b

private lemma st_outBuf_hit {outBuf newHp rPtr : ℕ} {S : Society} {Z : Finset ℕ}
    {Q : Transaction} {XQ YQ oldXQ oldYQ M_V M_E : List ℕ} {R_st : Rendition}
    (holdXQ : oldXQ.length = S.sites.length) (holdYQ : oldYQ.length = S.sites.length)
    (hMV_len : M_V.length = S.graph.n) (hME_len : M_E.length = S.graph.m)
    (hMV_char : ∀ v < S.graph.n, M_V.getD v 0 ≠ 0 ↔ v ∈ (stripSubgraph (deleteVertsSociety S Z) Q XQ YQ).verts)
    (hME_char : ∀ e < S.graph.m, M_E.getD e 0 ≠ 0 ↔
      ∃ (_ : edgeMissesZ S.graph Z e = true),
        delEdgeNewId S.graph Z e ∈ (stripSubgraph (deleteVertsSociety S Z) Q XQ YQ).edges)
    (hRst : R_st.IsRendition (stripRenumberedSociety S.graph M_V M_E XQ YQ) ∧ R_st.IsOrdinary)
    (hLiftR : (liftRendition (subOrigV S.graph.n (markPred M_V)) (maskOrigE S.graph M_E) R_st).IsRenditionOn
      S.graph (stripSubgraph (deleteVertsSociety S Z) Q XQ YQ).verts
      {e | e < S.graph.m ∧ M_E.getD e 0 ≠ 0} (XQ ++ YQ) ∧
      (liftRendition (subOrigV S.graph.n (markPred M_V)) (maskOrigE S.graph M_E) R_st).IsOrdinary) :
    let n := S.graph.n
    let m := S.graph.m
    let sLen := S.sites.length
    (outBuf ↦ XQ.length) * (outBuf + 1 ↦ YQ.length) *
      (outBuf + 2 ↦ 1) * (outBuf + 2 + 1 ↦ (subOrigV n (markPred M_V)).length) *
      (outBuf + 2 + 2 ↦ (maskOrigE S.graph M_E).length) *
      (outBuf + 2 + 3 ↦ rPtr) * (outBuf + 2 + 4 ↦ R_st.encode.length) * (outBuf + 2 + 5 ↦ newHp) *
      Assn.list (outBuf + 8) XQ * Assn.list (outBuf + 8 + XQ.length) (oldXQ.drop XQ.length) *
      Assn.list (outBuf + 8 + sLen) YQ * Assn.list (outBuf + 8 + sLen + YQ.length) (oldYQ.drop YQ.length) *
      Assn.list (outBuf + 8 + sLen + sLen) M_V * Assn.list (outBuf + 8 + sLen + sLen + n) M_E *
      Assn.list (outBuf + 8 + sLen + sLen + n + m) (subOrigV n (markPred M_V)) *
      Assn.block (outBuf + 8 + sLen + sLen + n + m + (subOrigV n (markPred M_V)).length)
        (n - (subOrigV n (markPred M_V)).length) *
      Assn.list (outBuf + 8 + sLen + sLen + n + m + n) (maskOrigE S.graph M_E) *
      Assn.block (outBuf + 8 + sLen + sLen + n + m + n + (maskOrigE S.graph M_E).length)
        (m - (maskOrigE S.graph M_E).length) *
      Assn.list rPtr R_st.encode ≤
      flatBlockHitOut outBuf newHp S Z Q XQ YQ := by
  dsimp only
  unfold flatBlockHitOut
  refine le_trans ?_ (Assn.le_iSup_of M_V (Assn.le_iSup_of M_E (Assn.le_iSup_of R_st (Assn.le_iSup_of rPtr le_rfl))))
  dsimp only
  rw [Assn.pure_of_holds ⟨hMV_len, hME_len, hMV_char, hME_char, hRst.1, hRst.2, hLiftR.1, hLiftR.2⟩, one_mul]
  have hx_blk : Assn.list (outBuf + 8 + XQ.length) (oldXQ.drop XQ.length) ≤
      Assn.block (outBuf + 8 + XQ.length) (S.sites.length - XQ.length) :=
    Assn.list_le_block (by simp; wr_omega)
  have hy_blk : Assn.list (outBuf + 8 + S.sites.length + YQ.length) (oldYQ.drop YQ.length) ≤
      Assn.block (outBuf + 8 + S.sites.length + YQ.length) (S.sites.length - YQ.length) :=
    Assn.list_le_block (by simp; wr_omega)
  rw [show outBuf + 2 + 1 = outBuf + 3 by wr_omega, show outBuf + 2 + 2 = outBuf + 4 by wr_omega,
      show outBuf + 2 + 3 = outBuf + 5 by wr_omega, show outBuf + 2 + 4 = outBuf + 6 by wr_omega,
      show outBuf + 2 + 5 = outBuf + 7 by wr_omega,
      show outBuf + 8 + S.sites.length + S.sites.length = outBuf + 8 + 2 * S.sites.length by wr_omega,
      show outBuf + 8 + 2 * S.sites.length + S.graph.n + S.graph.m + S.graph.n =
        outBuf + 8 + 2 * S.sites.length + 2 * S.graph.n + S.graph.m by wr_omega]
  refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le le_rfl hx_blk) le_rfl) hy_blk) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl

private lemma st_test_masks_pure {S : Society} {Z : Finset ℕ} {P : Transaction}
    {lo hi : ℕ} {M_Z XQ YQ : List ℕ}
    (hS : S.IsValid) (hlohi : lo + 1 < hi) (hhi : hi ≤ P.paths.length)
    (hMZlen : M_Z.length = S.graph.n) (hMZset : Wram.markSet M_Z = (Z : Set ℕ))
    (hPpaths : ∀ q ∈ P.paths, q.verts ≠ [] ∧ (∀ v ∈ q.verts, v < S.graph.n) ∧ (∀ e ∈ q.edges, e < S.graph.m)) :
    let n := S.graph.n
    let SZ := deleteVertsSociety S Z
    let Q_orig : Transaction := ⟨(P.paths.drop lo).take (hi - lo)⟩
    let Q := canonicalLiftTx S.graph Z Q_orig
    (∀ v < n, (blockMaskBd n P lo hi).getD v 0 ≠ 0 ↔ v ∈ boundaryPathsVerts Q) ∧
    (∀ v < n, (blockMaskH' n P lo hi XQ YQ).getD v 0 ≠ 0 ↔ v ∈ (stripBaseH' Q XQ YQ).verts) ∧
    (∀ v < n, (blockMaskCore n P lo hi XQ YQ).getD v 0 ≠ 0 ↔ v ∈ stripInnerCore Q XQ YQ) ∧
    (∀ v < n, (blockMaskHOut n P lo hi S.sites XQ YQ).getD v 0 ≠ 0 ↔
      v ∈ (stripBaseH SZ Q).verts ∧ v ∉ (stripBaseH' Q XQ YQ).verts) ∧
    Wram.markSet (blockMaskXoff n P lo hi S.sites M_Z) = (stripBaseH SZ Q).verts ∪ (Z : Set ℕ) := by
  intro n SZ Q_orig Q
  have hBd_iff : ∀ v < n, (blockMaskBd n P lo hi).getD v 0 ≠ 0 ↔ v ∈ boundaryPathsVerts Q := by
    intro v hv
    rw [blockMaskBd_iff n P hlohi hhi hv]
    simp only [Q, Q_orig, canonicalLiftTx, boundaryPathsVerts]
    cases h1 : ((P.paths.drop lo).take (hi - lo)) with
    | nil => simp
    | cons a l =>
      simp only [List.head?_cons, List.getLast?_map, Option.mem_def, Option.some.injEq,
        exists_eq_left', Set.mem_ofPred_eq]
      rw [List.map_cons, List.head?_cons]
      simp only [Option.some.injEq, exists_eq_left', canonicalLiftPath]
      cases hgl : (a :: l).getLast? with
      | none => exact absurd hgl (by simp [List.getLast?_eq_some_getLast (List.cons_ne_nil a l)])
      | some q => simp [canonicalLiftPath]
  have hH'_iff : ∀ v < n, (blockMaskH' n P lo hi XQ YQ).getD v 0 ≠ 0 ↔ v ∈ (stripBaseH' Q XQ YQ).verts := by
    intro v hv
    simp only [blockMaskH', stripBaseH', Set.mem_union, Set.mem_ofPred_eq]
    rw [markSlicePrefix_mem_iff YQ _ (by simp [length_markSlicePrefix, blockMaskTxV_length, hv]),
      markSlicePrefix_mem_iff XQ _ (by simp [blockMaskTxV_length, hv]), blockMaskTxV_iff n P lo hi hv]
    constructor
    · rintro ((⟨q, hq, hvq⟩ | hx) | hy)
      · exact Or.inl ⟨canonicalLiftPath S.graph Z q, List.mem_map.mpr ⟨q, hq, rfl⟩, hvq⟩
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr hy)
    · rintro (⟨q, hq, hvq⟩ | (hx | hy))
      · rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
        exact Or.inl (Or.inl ⟨q0, hq0, hvq⟩)
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hy
  have hCore_iff : ∀ v < n, (blockMaskCore n P lo hi XQ YQ).getD v 0 ≠ 0 ↔ v ∈ stripInnerCore Q XQ YQ := by
    intro v hv
    simp only [blockMaskCore, stripInnerCore, Set.mem_sdiff]
    rw [flatDiffMask_getD_ne_zero_iff n _ _ hv, hH'_iff v hv, ← hBd_iff v hv]; simp
  have hH_iff : ∀ v < n, (blockMaskH n P lo hi S.sites).getD v 0 ≠ 0 ↔ v ∈ (stripBaseH SZ Q).verts := by
    intro v hv
    simp only [blockMaskH, stripBaseH, Set.mem_union, Set.mem_ofPred_eq]
    rw [markSlicePrefix_mem_iff S.sites _ (by simp [blockMaskTxV_length, hv]), blockMaskTxV_iff n P lo hi hv]
    constructor
    · rintro (⟨q, hq, hvq⟩ | hs)
      · exact Or.inl ⟨canonicalLiftPath S.graph Z q, List.mem_map.mpr ⟨q, hq, rfl⟩, hvq⟩
      · exact Or.inr hs
    · rintro (⟨q, hq, hvq⟩ | hs)
      · rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩; exact Or.inl ⟨q0, hq0, hvq⟩
      · exact Or.inr hs
  have hHOut_iff : ∀ v < n, (blockMaskHOut n P lo hi S.sites XQ YQ).getD v 0 ≠ 0 ↔
      v ∈ (stripBaseH SZ Q).verts ∧ v ∉ (stripBaseH' Q XQ YQ).verts := by
    intro v hv
    simp only [blockMaskHOut]
    rw [flatDiffMask_getD_ne_zero_iff n _ _ hv, hH_iff v hv, ← hH'_iff v hv]; simp
  have hXoff_set : Wram.markSet (blockMaskXoff n P lo hi S.sites M_Z) = (stripBaseH SZ Q).verts ∪ (Z : Set ℕ) := by
    ext v; simp only [Wram.markSet, Set.mem_ofPred_eq, Set.mem_union, blockMaskXoff_length]
    constructor
    · rintro ⟨hv, hnz⟩
      rw [blockMaskXoff, flatUnionMask_getD_ne_zero_iff n _ _ hv] at hnz
      rcases hnz with h1 | h2
      · exact Or.inl ((hH_iff v hv).mp h1)
      · exact Or.inr (hMZset ▸ ⟨hMZlen.symm ▸ hv, h2⟩)
    · rintro (hH | hZ)
      · have hv : v < n := by
          rcases hH with ⟨q, hq, hvq⟩ | hs
          · rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
            exact (hPpaths q0 (List.mem_of_mem_drop (List.mem_of_mem_take hq0))).2.1 v hvq
          · exact hS.2.2 v hs
        refine ⟨hv, ?_⟩
        rw [blockMaskXoff, flatUnionMask_getD_ne_zero_iff n _ _ hv]
        exact Or.inl ((hH_iff v hv).mpr hH)
      · have hmem : v ∈ Wram.markSet M_Z := hMZset.symm ▸ hZ
        have hv : v < n := by change v < S.graph.n; rw [← hMZlen]; exact hmem.1
        refine ⟨hv, ?_⟩
        rw [blockMaskXoff, flatUnionMask_getD_ne_zero_iff n _ _ hv]
        exact Or.inr hmem.2
  exact ⟨hBd_iff, hH'_iff, hCore_iff, hHOut_iff, hXoff_set⟩

private lemma st_test_post_entail_miss {w C_disk : ℕ} {S : Society} {Z : Finset ℕ}
    {X Y : List ℕ} {P : Transaction} {lo hi : ℕ} {M_Z : List ℕ} {rem : ℕ}
    {g o nb sp xp yp tx zp outBuf scr hp ret : ℕ} {c : ℤ} {A F : Assn}
    (hF : Assn.NoDebt F) (hc : 0 ≤ c)
    (hnot : ¬ (IsIsolatedTransaction (deleteVertsSociety S Z)
      (canonicalLiftTx S.graph Z ⟨(P.paths.drop lo).take (hi - lo)⟩)
      (subSlice X (X.idxOf (P.paths.getD lo ⟨[], []⟩).first) (X.idxOf (P.paths.getD (hi - 1) ⟨[], []⟩).first))
      (subSlice Y (Y.idxOf (P.paths.getD (hi - 1) ⟨[], []⟩).last) (Y.idxOf (P.paths.getD lo ⟨[], []⟩).last)) ∧
      IsFlatTransaction (deleteVertsSociety S Z)
      (canonicalLiftTx S.graph Z ⟨(P.paths.drop lo).take (hi - lo)⟩)
      (subSlice X (X.idxOf (P.paths.getD lo ⟨[], []⟩).first) (X.idxOf (P.paths.getD (hi - 1) ⟨[], []⟩).first))
      (subSlice Y (Y.idxOf (P.paths.getD (hi - 1) ⟨[], []⟩).last) (Y.idxOf (P.paths.getD lo ⟨[], []⟩).last))))
    (hret : ret ≤ hp + C_disk * (S.graph.n + S.graph.m + S.sites.length + 1))
    (hperm : A = (stPack (Assn.list g S.graph.encode * Assn.adj o nb S.graph.n (incNbrList S.graph) *
        Assn.list sp S.sites * Assn.list xp X * Assn.list yp Y *
        Assn.list tx P.encode * Assn.list zp M_Z) *
        (Assn.block outBuf 2 * (outBuf + 2 ↦ 0) *
         Assn.block (outBuf + 3) (5 + 2 * S.sites.length + 2 * S.graph.n + 2 * S.graph.m)) *
        Assn.block scr (flatBlockScratchSpace S.graph.n S.graph.m S.sites.length) *
        Assn.free ret rem) * F) :
    $ c * A ≤
      (flatTestBlockIsoAndFlatSpec w C_disk).post ⟨S, Z, X, Y, P, lo, hi, M_Z, rem⟩
        [g, o, nb, sp, S.sites.length, xp, X.length, yp, Y.length,
          tx, lo, hi, zp, outBuf, scr, hp] ret * Assn.gc := by
  dsimp only [flatTestBlockIsoAndFlatSpec]
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of g (Assn.le_iSup_of o (Assn.le_iSup_of nb (Assn.le_iSup_of sp
      (Assn.le_iSup_of xp (Assn.le_iSup_of yp (Assn.le_iSup_of tx (Assn.le_iSup_of zp
        (Assn.le_iSup_of outBuf (Assn.le_iSup_of scr (Assn.le_iSup_of hp (Assn.le_iSup_of 0 le_rfl)))))))))))) le_rfl)
  rw [Assn.pure_of_holds ⟨rfl, Or.inl rfl, ⟨fun h => by wr_omega, fun h => (hnot h).elim⟩, hret⟩, one_mul]
  simp only [Nat.zero_ne_one, ↓reduceIte]
  refine st_drop_cred_right hF (hperm.trans ?_) hc
  rw [stPack_out]

private lemma st_test_post_entail_hit {w C_disk : ℕ} {S : Society} {Z : Finset ℕ}
    {X Y : List ℕ} {P : Transaction} {lo hi : ℕ} {M_Z : List ℕ} {rem : ℕ}
    {g o nb sp xp yp tx zp outBuf scr hp ret : ℕ} {c : ℤ} {A F : Assn}
    (hF : Assn.NoDebt F) (hc : 0 ≤ c)
    (hok : IsIsolatedTransaction (deleteVertsSociety S Z)
      (canonicalLiftTx S.graph Z ⟨(P.paths.drop lo).take (hi - lo)⟩)
      (subSlice X (X.idxOf (P.paths.getD lo ⟨[], []⟩).first) (X.idxOf (P.paths.getD (hi - 1) ⟨[], []⟩).first))
      (subSlice Y (Y.idxOf (P.paths.getD (hi - 1) ⟨[], []⟩).last) (Y.idxOf (P.paths.getD lo ⟨[], []⟩).last)) ∧
      IsFlatTransaction (deleteVertsSociety S Z)
      (canonicalLiftTx S.graph Z ⟨(P.paths.drop lo).take (hi - lo)⟩)
      (subSlice X (X.idxOf (P.paths.getD lo ⟨[], []⟩).first) (X.idxOf (P.paths.getD (hi - 1) ⟨[], []⟩).first))
      (subSlice Y (Y.idxOf (P.paths.getD (hi - 1) ⟨[], []⟩).last) (Y.idxOf (P.paths.getD lo ⟨[], []⟩).last)))
    (hret : ret ≤ hp + C_disk * (S.graph.n + S.graph.m + S.sites.length + 1))
    (hperm : A = (stPack (Assn.list g S.graph.encode * Assn.adj o nb S.graph.n (incNbrList S.graph) *
        Assn.list sp S.sites * Assn.list xp X * Assn.list yp Y *
        Assn.list tx P.encode * Assn.list zp M_Z) *
        flatBlockHitOut outBuf ret S Z
          (canonicalLiftTx S.graph Z ⟨(P.paths.drop lo).take (hi - lo)⟩)
          (subSlice X (X.idxOf (P.paths.getD lo ⟨[], []⟩).first) (X.idxOf (P.paths.getD (hi - 1) ⟨[], []⟩).first))
          (subSlice Y (Y.idxOf (P.paths.getD (hi - 1) ⟨[], []⟩).last) (Y.idxOf (P.paths.getD lo ⟨[], []⟩).last)) *
        Assn.block scr (flatBlockScratchSpace S.graph.n S.graph.m S.sites.length) *
        Assn.free ret rem) * F) :
    $ c * A ≤
      (flatTestBlockIsoAndFlatSpec w C_disk).post ⟨S, Z, X, Y, P, lo, hi, M_Z, rem⟩
        [g, o, nb, sp, S.sites.length, xp, X.length, yp, Y.length,
          tx, lo, hi, zp, outBuf, scr, hp] ret * Assn.gc := by
  dsimp only [flatTestBlockIsoAndFlatSpec]
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of g (Assn.le_iSup_of o (Assn.le_iSup_of nb (Assn.le_iSup_of sp
      (Assn.le_iSup_of xp (Assn.le_iSup_of yp (Assn.le_iSup_of tx (Assn.le_iSup_of zp
        (Assn.le_iSup_of outBuf (Assn.le_iSup_of scr (Assn.le_iSup_of hp (Assn.le_iSup_of 1 le_rfl)))))))))))) le_rfl)
  rw [Assn.pure_of_holds ⟨rfl, Or.inr rfl, ⟨fun _ => hok, fun _ => rfl⟩, hret⟩, one_mul]
  simp only [↓reduceIte]
  refine st_drop_cred_right hF (hperm.trans ?_) hc
  rw [stPack_out]

private lemma se_generalize_post {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Q' : Outcome → Regs → Assn, Q = Q' → SE w p names l c Hs s Q') :
    SE w p names l c Hs s Q := h Q rfl

set_option maxHeartbeats 1600000 in
theorem flatTestBlockIsoAndFlat_meets {w C_disk : ℕ} {p : Program}
    {f fillP masksP isoP drawP : ℕ}
    (hp : p.procs[f]? = some (flatTestBlockIsoAndFlat fillP masksP isoP drawP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hmasks : Meets w p masksP ((flatBuildBlockMasksSpec w).withCost fun x _ =>
      flatBlockMasksCost x.n x.m x.sites.length x.X.length x.Y.length x.P.encode.length))
    (hiso : Meets w p isoP ((flatRunIsoCheckSpec w).withCost fun x _ =>
      flatIsoCheckCost x.S.graph.n x.S.graph.m))
    (hdraw : Meets w p drawP ((flatDrawStripSocSpec w C_disk).withCost fun x _ =>
      flatDrawStripSocCost C_disk x.G.n x.G.m x.XQ.length x.YQ.length)) :
    Meets w p f ((flatTestBlockIsoAndFlatSpec w C_disk).withCost fun x _ =>
      flatBlockTestCost C_disk x.S.graph.n x.S.graph.m x.S.sites.length x.P.encode.length) := by
  sep_enter ⟨S, Z, X, Y, P, lo, hi, M_Z, rem⟩ with
    hS hZsites hlohi hhi hMZlen hMZset hXsub hYsub hXnd hYnd hXYnd hXle hYle
    hPloX hPhiX hXord hPhiY hPloY hYord hPpaths hQnoZ hQpaths hPl
    hgfit hofit hnbfit hspfit hxpfit hypfit htxfit hzpfit houtfit hscrfit hhpfit hw
  refine se_generalize_post fun postFn hPost => ?_
  wr_set n := S.graph.n
  wr_set m := S.graph.m
  wr_set sLen := S.sites.length
  wr_set SZ := deleteVertsSociety S Z
  wr_set Q_orig : Transaction := ⟨(P.paths.drop lo).take (hi - lo)⟩
  wr_set Q := canonicalLiftTx S.graph Z Q_orig
  wr_set Plo := P.paths.getD lo ⟨[], []⟩
  wr_set Phi := P.paths.getD (hi - 1) ⟨[], []⟩
  wr_set XQ := subSlice X (X.idxOf Plo.first) (X.idxOf Phi.first)
  wr_set YQ := subSlice Y (Y.idxOf Phi.last) (Y.idxOf Plo.last)
  have hXQ_le_X : XQ.length ≤ X.length := by simp [XQ, subSlice]
  have hYQ_le_Y : YQ.length ≤ Y.length := by simp [YQ, subSlice]
  have hXQ_le : XQ.length ≤ sLen := le_trans hXQ_le_X hXle
  have hYQ_le : YQ.length ≤ sLen := le_trans hYQ_le_Y hYle
  have hXY_le : XQ.length + YQ.length ≤ sLen := by
    have hsub : ∀ v ∈ XQ ++ YQ, v ∈ S.sites := by
      intro v hv
      rcases List.mem_append.mp hv with hx | hy
      · exact hXsub v (List.mem_of_mem_drop (List.mem_of_mem_take hx))
      · exact hYsub v (List.mem_of_mem_drop (List.mem_of_mem_take hy))
    have h1 : (XQ ++ YQ).toFinset ⊆ S.sites.toFinset := fun v hv =>
      List.mem_toFinset.mpr (hsub v (List.mem_toFinset.mp hv))
    have h2 := Finset.card_le_card h1
    rw [List.toFinset_card_of_nodup hXYnd, List.length_append] at h2
    exact le_trans h2 (List.toFinset_card_le S.sites)
  have hGenc_len : S.graph.encode.length = 2 + (m + m) := graph_encode_len_st S.graph
  have hG0 : S.graph.encode[0]'(by wr_omega) = n := rfl
  have hG1 : S.graph.encode[1]'(by wr_omega) = m := rfl
  have hscr_len : flatBlockScratchSpace n m sLen = 13 * n + 7 * m + 2 * sLen + 17 := by
    simp only [flatBlockScratchSpace, flatBlockMasksSpace, flatIsoCheckSpace]; wr_omega
  have houtfit' : outBuf + (8 + 2 * sLen + 2 * n + 2 * m) < 2 ^ w := by
    simp only [flatBlockOutSpace] at houtfit; wr_omega
  -- Pack idle atoms during header loads + fillP + pointer arithmetic
  sep_apply (stPack_in (Assn.adj o nb n (incNbrList S.graph)))
  sep_apply (stPack_in (Assn.list sp S.sites * Assn.list xp X * Assn.list yp Y * Assn.list tx P.encode * Assn.list zp M_Z))
  sep_apply (stPack_in (Assn.block outBuf (flatBlockOutSpace n m sLen) * Assn.free hp_1 (C_disk * (n + m + sLen + 1) + rem)))
  sep_apply (show Assn.block scr (flatBlockScratchSpace n m sLen) =
      ⨆ oldScr : List ℕ, ⌜oldScr.length = flatBlockScratchSpace n m sLen⌝ * Assn.list scr oldScr from rfl)
  sep_step; rw [hG0] at hn_1; subst hn_1
  sep_step; rw [hG1] at hm_1; subst hm_1
  have holdScr_len : oldScr.length = 13 * n + 7 * m + 2 * sLen + 17 := by wr_omega
  sep_step from (oldScr, 0) -- fillP(scratch, ..., 0)
  have hscr_free : Assn.list scr (List.replicate (13 * n + 7 * m + 2 * sLen + 17) 0) =
      Assn.free scr (flatBlockMasksSpace n m) *
      Assn.free (scr + flatBlockMasksSpace n m) (flatIsoCheckSpace n m) *
      Assn.free (scr + flatBlockMasksSpace n m + flatIsoCheckSpace n m) (n + 4 * m + 2 * sLen + 5) := by
    rw [show 13 * n + 7 * m + 2 * sLen + 17 = flatBlockMasksSpace n m + (flatIsoCheckSpace n m + (n + 4 * m + 2 * sLen + 5)) by
      simp only [flatBlockMasksSpace, flatIsoCheckSpace]; wr_omega]
    change Assn.free scr _ = _
    rw [st_free_split, st_free_split, Nat.add_assoc]; ac_rfl
  sep_apply hscr_free
  sep_apply (stPack_in (Assn.list g S.graph.encode *
    Assn.free (scr + flatBlockMasksSpace n m) (flatIsoCheckSpace n m) *
    Assn.free (scr + flatBlockMasksSpace n m + flatIsoCheckSpace n m) (n + 4 * m + 2 * sLen + 5)))
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step -- pointers
  subst hyqBuf hmeOut hoeOut
  wr_set mvOut := outBuf + 8 + sLen + sLen
  wr_set meOut := mvOut + n
  wr_set ovOut := meOut + m
  wr_set oeOut := ovOut + n
  -- Unpack `outBuf` and `sp..zp` for `masksP`, packing `outBuf` parts not needed by `masksP`
  sep_apply (stPack_out (Assn.block outBuf (flatBlockOutSpace n m sLen) * Assn.free hp_1 (C_disk * (n + m + sLen + 1) + rem)))
  sep_apply (st_outBuf_split outBuf n m sLen)
  sep_apply (stPack_in (Assn.block (outBuf + 2) 6 * Assn.block mvOut n * Assn.block meOut m *
    Assn.block ovOut n * Assn.block oeOut m * Assn.free hp_1 (C_disk * (n + m + sLen + 1) + rem)))
  sep_apply (stPack_out (Assn.list sp S.sites * Assn.list xp X * Assn.list yp Y * Assn.list tx P.encode * Assn.list zp M_Z))
  sep_apply (show Assn.block (outBuf + 8) sLen =
      ⨆ oldXQ : List ℕ, ⌜oldXQ.length = sLen⌝ * Assn.list (outBuf + 8) oldXQ from rfl)
  sep_apply (show Assn.block (outBuf + 8 + sLen) sLen =
      ⨆ oldYQ : List ℕ, ⌜oldYQ.length = sLen⌝ * Assn.list (outBuf + 8 + sLen) oldYQ from rfl)
  have holdXQ : oldXQ.length = sLen := by assumption
  have holdYQ : oldYQ.length = sLen := by assumption
  have hsites_lt : ∀ v ∈ S.sites, v < n := fun v hv => hS.2.2 v hv
  have hX_lt : ∀ v ∈ X, v < n := fun v hv => hS.2.2 v (hXsub v hv)
  have hY_lt : ∀ v ∈ Y, v < n := fun v hv => hS.2.2 v (hYsub v hv)
  have hscr_m : scr + flatBlockMasksSpace n m < 2 ^ w := by
    simp only [flatBlockScratchSpace] at hscrfit; wr_omega
  sep_step from (⟨n, m, S.sites, X, Y, P, lo, hi, M_Z, oldXQ, oldYQ⟩ : BlockMasksInput) -- masksP
  -- Pack finished `sp, xp, yp, tx` and idle `XQ/YQ` lists/tails/lens during `isoP`
  sep_apply (stPack_in (Assn.list sp S.sites * Assn.list xp X * Assn.list yp Y * Assn.list tx P.encode))
  sep_apply (stPack_in ((outBuf ↦ XQ.length) * (outBuf + 1 ↦ YQ.length) *
    Assn.list (outBuf + 8) XQ * Assn.list (outBuf + 8 + XQ.length) (oldXQ.drop XQ.length) *
    Assn.list (outBuf + 8 + sLen) YQ * Assn.list (outBuf + 8 + sLen + YQ.length) (oldYQ.drop YQ.length)))
  sep_apply (stPack_out (Assn.adj o nb n (incNbrList S.graph)))
  sep_apply (stPack_out (Assn.list g S.graph.encode *
    Assn.free (scr + flatBlockMasksSpace n m) (flatIsoCheckSpace n m) *
    Assn.free (scr + flatBlockMasksSpace n m + flatIsoCheckSpace n m) (n + 4 * m + 2 * sLen + 5)))
  sep_apply (stPack_out (Assn.block (outBuf + 2) 6 * Assn.block mvOut n * Assn.block meOut m *
    Assn.block ovOut n * Assn.block oeOut m * Assn.free hp_1 (C_disk * (n + m + sLen + 1) + rem)))
  sep_apply (stPack_in (Assn.block (outBuf + 2) 6 * Assn.block ovOut n * Assn.block oeOut m *
    Assn.free (scr + flatBlockMasksSpace n m + flatIsoCheckSpace n m) (n + 4 * m + 2 * sLen + 5) *
    Assn.free hp_1 (C_disk * (n + m + sLen + 1) + rem)))
  -- Unpack `mvOut`, `meOut` blocks into lists for `isoP`
  sep_apply (show Assn.block mvOut n = ⨆ oldMV : List ℕ, ⌜oldMV.length = n⌝ * Assn.list mvOut oldMV from rfl)
  sep_apply (show Assn.block meOut m = ⨆ oldME : List ℕ, ⌜oldME.length = m⌝ * Assn.list meOut oldME from rfl)
  obtain ⟨hBd_iff, hH'_iff, hCore_iff, hHOut_iff, hXoff_set⟩ :=
    st_test_masks_pure hS hlohi hhi hMZlen hMZset hPpaths
  have hTxE_iff : ∀ e < m, (blockMaskTxE m P lo hi).getD e 0 ≠ 0 ↔ ∃ q ∈ Q_orig.paths, e ∈ q.edges :=
    fun e he => blockMaskTxE_iff m P lo hi he
  have hBd_len := blockMaskBd_length n P lo hi
  have hH'_len := blockMaskH'_length n P lo hi XQ YQ
  have hCore_len := blockMaskCore_length n P lo hi XQ YQ
  have hHOut_len := blockMaskHOut_length n P lo hi S.sites XQ YQ
  have hXoff_len := blockMaskXoff_length n P lo hi S.sites M_Z
  have hTxE_len := blockMaskTxE_length m P lo hi
  have hpIso_eq : scr + flatBlockMasksSpace n m = pIso := by simp only [flatBlockMasksSpace]; wr_omega
  have hpIso_fit : pIso + flatIsoCheckSpace n m < 2 ^ w := by
    simp only [flatBlockScratchSpace, flatBlockMasksSpace] at hscrfit; wr_omega
  rw [hpIso_eq]
  sep_step from (⟨S, Z, Q_orig, XQ, YQ, M_Z, blockMaskBd n P lo hi, blockMaskH' n P lo hi XQ YQ,
    blockMaskCore n P lo hi XQ YQ, blockMaskHOut n P lo hi S.sites XQ YQ,
    blockMaskXoff n P lo hi S.sites M_Z, blockMaskTxE m P lo hi, oldMV, oldME⟩ : IsoCheckInput)
    with hiso_01 hiso_iff hMV_len hME_len hIso_char -- isoOk := isoP(...)
  -- Collapse `pMasks` back to `Assn.block scr (flatBlockMasksSpace n m)` immediately
  sep_apply (st_masks_to_block hBd_len hH'_len hCore_len hHOut_len hXoff_len hTxE_len)
  -- Unpack `outBuf+2`, `ovOut`, `oeOut`, `pSoc`, `hp_1` and `XQ/YQ`
  sep_apply (stPack_out (Assn.block (outBuf + 2) 6 * Assn.block ovOut n * Assn.block oeOut m *
    Assn.free (scr + flatBlockMasksSpace n m + flatIsoCheckSpace n m) (n + 4 * m + 2 * sLen + 5) *
    Assn.free hp_1 (C_disk * (n + m + sLen + 1) + rem)))
  sep_apply (stPack_out ((outBuf ↦ XQ.length) * (outBuf + 1 ↦ YQ.length) *
    Assn.list (outBuf + 8) XQ * Assn.list (outBuf + 8 + XQ.length) (oldXQ.drop XQ.length) *
    Assn.list (outBuf + 8 + sLen) YQ * Assn.list (outBuf + 8 + sLen + YQ.length) (oldYQ.drop YQ.length)))
  -- Branch on `isoOk == 0`
  sep_step
  · -- Not isolated (`isoOk = 0`): write `mem[outBuf + 2] := 0`, collapse `outBuf`, return `curHp`
    have hnotIso : ¬ IsIsolatedTransaction SZ Q XQ YQ := fun h => by
      have := hiso_iff.mpr h; wr_omega
    sep_apply (show Assn.block (outBuf + 2) 6 = (⨆ v, outBuf + 2 ↦ v) * Assn.block (outBuf + 3) 5 by
      rw [show (6 : ℕ) = 1 + 5 by rfl, Assn.block_add, Assn.block_succ, Assn.block_zero]; simp)
    sep_step -- mem[outBuf + 2] := 0
    have hscr_all : Assn.block scr (flatBlockMasksSpace n m) *
        Assn.block pIso (flatIsoCheckSpace n m) *
        Assn.free (scr + flatBlockMasksSpace n m + flatIsoCheckSpace n m) (n + 4 * m + 2 * sLen + 5) ≤
        Assn.block scr (flatBlockScratchSpace n m sLen) := by
      calc _ ≤ Assn.block scr (flatBlockMasksSpace n m) *
            Assn.block (scr + flatBlockMasksSpace n m) (flatIsoCheckSpace n m) *
            Assn.block (scr + flatBlockMasksSpace n m + flatIsoCheckSpace n m) (n + 4 * m + 2 * sLen + 5) := by
            rw [← hpIso_eq]; exact Assn.mul_le_mul_of_le le_rfl (st_free_le_block _ _)
        _ = Assn.block scr (flatBlockScratchSpace n m sLen) := by
          rw [st_block_merge rfl, st_block_merge (by wr_omega)]; rfl
    sep_apply hscr_all
    sep_apply (st_outBuf_miss_iso hXQ_le hYQ_le holdXQ holdYQ hMV_len hME_len)
    have hfree_drop : Assn.free hp_1 (C_disk * (n + m + sLen + 1) + rem) =
        Assn.free hp_1 rem * Assn.free (hp_1 + rem) (C_disk * (n + m + sLen + 1)) := by
      rw [Nat.add_comm, st_free_split]
    sep_apply hfree_drop
    -- Pack all 7 read-only inputs into 1 box so `ac_rfl` only sees 6 atoms!
    sep_apply (stPack_out (Assn.list sp S.sites * Assn.list xp X * Assn.list yp Y * Assn.list tx P.encode))
    sep_apply (stPack_in (Assn.list g S.graph.encode * Assn.adj o nb n (incNbrList S.graph) *
      Assn.list sp S.sites * Assn.list xp X * Assn.list yp Y * Assn.list tx P.encode * Assn.list zp M_Z))
    sep_run
    rw [← hPost]; dsimp only
    refine st_test_post_entail_miss (w := w) (Assn.noDebt_free (hp_1 + rem) (C_disk * (n + m + sLen + 1))) ?_
      (fun h => hnotIso h.1) (Nat.le_add_right _ _) ?_
    · have hT : flatBlockTestCost C_disk S.graph.n S.graph.m S.sites.length P.encode.length =
          C_disk * (S.graph.n + S.graph.m + S.sites.length + P.encode.length + 1) +
          4500 * (S.graph.n + S.graph.m + S.sites.length + P.encode.length + 1) := by
        simp only [flatBlockTestCost]; ring
      simp only [hT, flatBlockMasksCost, flatIsoCheckCost, holdScr_len, n, m, sLen]; wr_omega
    · dsimp only [n, m, sLen]; ac_rfl
  · -- Isolated (`isoOk = 1`): call `flatDrawStripSoc`
    have hIso : IsIsolatedTransaction SZ Q XQ YQ := hiso_iff.mp (by wr_omega)
    obtain ⟨hMV_char, hME_char⟩ := hIso_char (by wr_omega)
    have hclosed : ∀ e < m, M_E.getD e 0 ≠ 0 →
        M_V.getD (S.graph.edges.getD e (0, 0)).1 0 ≠ 0 ∧ M_V.getD (S.graph.edges.getD e (0, 0)).2 0 ≠ 0 := by
      intro e he hne
      obtain ⟨hmiss, hmemE⟩ := (hME_char e he).mp hne
      have hlt := hS.1 (S.graph.edge ⟨e, he⟩) (List.getElem_mem he)
      rw [Graph.edge, ← List.getD_eq_getElem _ (0, 0) he] at hlt
      obtain ⟨hlt_new, hv1, hv2⟩ := (stripSubgraph_isSubgraphOf (deleteVertsSociety_isValid hS Z) hPl).2
        (delEdgeNewId S.graph Z e) hmemE
      have he_eq : SZ.graph.edge ⟨delEdgeNewId S.graph Z e, hlt_new⟩ = S.graph.edges.getD e (0, 0) :=
        (deleteVertsGraph_edge_delEdgeNewId he hmiss).trans (List.getD_eq_getElem _ _ he).symm
      rw [he_eq] at hv1 hv2
      exact ⟨(hMV_char _ hlt.1).mpr hv1, (hMV_char _ hlt.2).mpr hv2⟩
    have hXY_mem : ∀ v ∈ XQ ++ YQ, v < n ∧ M_V.getD v 0 ≠ 0 := by
      intro v hv
      have hv_site : v ∈ S.sites := by
        rcases List.mem_append.mp hv with hx | hy
        · exact hXsub v (List.mem_of_mem_drop (List.mem_of_mem_take hx))
        · exact hYsub v (List.mem_of_mem_drop (List.mem_of_mem_take hy))
      refine ⟨hS.2.2 v hv_site, (hMV_char v (hS.2.2 v hv_site)).mpr ?_⟩
      exact Or.inl (Or.inr (List.mem_append.mp hv))
    wr_set S_st := stripRenumberedSociety S.graph M_V M_E XQ YQ
    have hSst_sz : S_st.size ≤ n + m + sLen := by
      have h1 : S_st.graph.n ≤ n := subOrigV_length_le n (markPred M_V)
      have h2 : S_st.graph.m ≤ m := by
        change (maskSubGraph S.graph M_V M_E).m ≤ m; rw [maskSubGraph_m]; exact maskOrigE_length_le S.graph M_E
      have h3 : S_st.sites.length = XQ.length + YQ.length := by simp [S_st, stripRenumberedSociety]
      simp only [Society.size, Graph.size]; wr_omega
    have hflat_iff : S_st.HasOrdinaryRendition ↔ IsFlatTransaction SZ Q XQ YQ :=
      (stripRenumberedSociety_iff_flat hS hPl hMV_char hME_char).2.2
    have hpSoc_eq : scr + flatBlockMasksSpace n m + flatIsoCheckSpace n m = pSoc := by
      simp only [flatBlockMasksSpace, flatIsoCheckSpace]; wr_omega
    have hsoc_sp_le : flatDrawStripSocSpace n m XQ.length YQ.length ≤ n + 4 * m + 2 * sLen + 5 := by
      simp only [flatDrawStripSocSpace]; wr_omega
    have hpsoc_split : Assn.free (scr + flatBlockMasksSpace n m + flatIsoCheckSpace n m) (n + 4 * m + 2 * sLen + 5) =
        Assn.free pSoc (flatDrawStripSocSpace n m XQ.length YQ.length) *
        Assn.free (pSoc + flatDrawStripSocSpace n m XQ.length YQ.length)
          (n + 4 * m + 2 * sLen + 5 - flatDrawStripSocSpace n m XQ.length YQ.length) := by
      rw [hpSoc_eq, ← st_free_split, Nat.add_sub_cancel' hsoc_sp_le]
    sep_apply hpsoc_split
    wr_set extraHp := C_disk * (n + m + sLen + 1) - C_disk * (S_st.size + 1)
    have hC_le : C_disk * (S_st.size + 1) ≤ C_disk * (n + m + sLen + 1) :=
      Nat.mul_le_mul_left C_disk (Nat.add_le_add_right hSst_sz 1)
    have hhp_rew : C_disk * (n + m + sLen + 1) + rem = C_disk * (S_st.size + 1) + (rem + extraHp) := by wr_omega
    have hGval : S.graph.IsValid := hS.1
    have hpSoc_fit : pSoc + flatDrawStripSocSpace n m XQ.length YQ.length < 2 ^ w := by
      simp only [flatBlockScratchSpace, flatBlockMasksSpace, flatIsoCheckSpace, flatDrawStripSocSpace] at hscrfit ⊢; wr_omega
    have hhp_draw : hp_1 + C_disk * (S_st.size + 1) + (rem + extraHp) < 2 ^ w := by wr_omega
    sep_apply (congrArg (Assn.free hp_1) hhp_rew)
    -- Pack idle atoms during `drawP`
    sep_apply (stPack_in (Assn.adj o nb n (incNbrList S.graph) * Assn.list zp M_Z *
      Assn.list (outBuf + 8 + XQ.length) (oldXQ.drop XQ.length) *
      Assn.list (outBuf + 8 + sLen + YQ.length) (oldYQ.drop YQ.length) *
      Assn.block scr (flatBlockMasksSpace n m) * Assn.block pIso (flatIsoCheckSpace n m) *
      Assn.free (pSoc + flatDrawStripSocSpace n m XQ.length YQ.length)
        (n + 4 * m + 2 * sLen + 5 - flatDrawStripSocSpace n m XQ.length YQ.length)))
    sep_step -- clear Stmt.nop from else branch
    sep_step -- xqLen := mem[outBuf]
    sep_step -- yqLen := mem[outBuf + 1]
    sep_step from (⟨S.graph, M_V, M_E, XQ, YQ, rem + extraHp⟩ : DrawStripInput)
      with hnewHp_le hflag_ord hmatch -- newHp := drawP(...)
    sep_apply (stPack_out (Assn.adj o nb n (incNbrList S.graph) * Assn.list zp M_Z *
      Assn.list (outBuf + 8 + XQ.length) (oldXQ.drop XQ.length) *
      Assn.list (outBuf + 8 + sLen + YQ.length) (oldYQ.drop YQ.length) *
      Assn.block scr (flatBlockMasksSpace n m) * Assn.block pIso (flatIsoCheckSpace n m) *
      Assn.free (pSoc + flatDrawStripSocSpace n m XQ.length YQ.length)
        (n + 4 * m + 2 * sLen + 5 - flatDrawStripSocSpace n m XQ.length YQ.length)))
    -- Collapse `scr` back to `Assn.block scr (flatBlockScratchSpace n m sLen)`
    have hscr_all : Assn.block scr (flatBlockMasksSpace n m) *
        Assn.block pIso (flatIsoCheckSpace n m) *
        (Assn.block pSoc (flatDrawStripSocSpace n m XQ.length YQ.length) *
         Assn.free (pSoc + flatDrawStripSocSpace n m XQ.length YQ.length)
           (n + 4 * m + 2 * sLen + 5 - flatDrawStripSocSpace n m XQ.length YQ.length)) ≤
        Assn.block scr (flatBlockScratchSpace n m sLen) := by
      have hpS_blk : Assn.block pSoc (flatDrawStripSocSpace n m XQ.length YQ.length) *
          Assn.free (pSoc + flatDrawStripSocSpace n m XQ.length YQ.length)
            (n + 4 * m + 2 * sLen + 5 - flatDrawStripSocSpace n m XQ.length YQ.length) ≤
          Assn.block pSoc (n + 4 * m + 2 * sLen + 5) := by
        calc _ ≤ Assn.block pSoc (flatDrawStripSocSpace n m XQ.length YQ.length) *
              Assn.block (pSoc + flatDrawStripSocSpace n m XQ.length YQ.length)
                (n + 4 * m + 2 * sLen + 5 - flatDrawStripSocSpace n m XQ.length YQ.length) :=
            Assn.mul_le_mul_of_le le_rfl (st_free_le_block _ _)
          _ = Assn.block pSoc (n + 4 * m + 2 * sLen + 5) := by rw [st_block_merge rfl]; congr 1; wr_omega
      calc _ ≤ Assn.block scr (flatBlockMasksSpace n m) *
            Assn.block pIso (flatIsoCheckSpace n m) *
            Assn.block pSoc (n + 4 * m + 2 * sLen + 5) :=
            Assn.mul_le_mul_of_le le_rfl hpS_blk
        _ = Assn.block scr (flatBlockScratchSpace n m sLen) := by
          rw [← hpIso_eq, ← hpSoc_eq, st_block_merge rfl, st_block_merge (by wr_omega)]; rfl
    sep_apply hscr_all
    sep_apply st_free_split newHp rem extraHp
    -- Pack all 7 read-only inputs into 1 box
    sep_apply (stPack_out (Assn.list sp S.sites * Assn.list xp X * Assn.list yp Y * Assn.list tx P.encode))
    sep_apply (stPack_in (Assn.list g S.graph.encode * Assn.adj o nb n (incNbrList S.graph) *
      Assn.list sp S.sites * Assn.list xp X * Assn.list yp Y * Assn.list tx P.encode * Assn.list zp M_Z))
    -- Case split on `res : Option Rendition` BEFORE `sep_run` so `outBuf` collapses inside `SE`!
    cases res with
    | some R_st =>
      obtain ⟨hRst, hOrd, hLiftR, hLiftOrd⟩ := hmatch
      have hflag1 : diskFlag (some R_st) = 1 := rfl
      have hFlat : IsFlatTransaction SZ Q XQ YQ := hflat_iff.mp (hflag_ord.mp hflag1)
      have hMV_V : (stripSubgraph SZ Q XQ YQ).verts = Wram.markSet M_V := by
        ext v; simp only [Wram.markSet, Set.mem_ofPred_eq, hMV_len]
        have hVlt := (stripSubgraph_isSubgraphOf (deleteVertsSociety_isValid hS Z) hPl).1
        exact ⟨fun hv => ⟨hVlt v hv, (hMV_char v (hVlt v hv)).mpr hv⟩,
          fun ⟨hv, hnz⟩ => (hMV_char v hv).mp hnz⟩
      rw [← hMV_V] at hLiftR
      dsimp only [diskFlag, diskWords]
      sep_apply (st_outBuf_hit holdXQ holdYQ hMV_len hME_len hMV_char hME_char ⟨hRst, hOrd⟩ ⟨hLiftR, hLiftOrd⟩)
      sep_run
      rw [← hPost]; dsimp only
      refine st_test_post_entail_hit (w := w) (Assn.noDebt_free (newHp + rem) extraHp) ?_
        ⟨hIso, hFlat⟩
        (le_trans hnewHp_le (Nat.add_le_add_left hC_le hp_1)) ?_
      · have hT : flatBlockTestCost C_disk S.graph.n S.graph.m S.sites.length P.encode.length =
            C_disk * (S.graph.n + S.graph.m + S.sites.length + P.encode.length + 1) +
            4500 * (S.graph.n + S.graph.m + S.sites.length + P.encode.length + 1) := by
          simp only [flatBlockTestCost]; ring
        have hC : C_disk * (S.graph.n + S.graph.m + XQ.length + YQ.length + 1) ≤
            C_disk * (S.graph.n + S.graph.m + S.sites.length + P.encode.length + 1) :=
          Nat.mul_le_mul_left C_disk (by wr_omega)
        simp only [hT, flatBlockMasksCost, flatIsoCheckCost, flatDrawStripSocCost, holdScr_len, n, m, sLen]; wr_omega
      · dsimp only [n, m, sLen, XQ, YQ]; ac_rfl
    | none =>
      have hnotFlat : ¬ IsFlatTransaction SZ Q XQ YQ := fun h => by
        have := hflag_ord.mpr (hflat_iff.mpr h); simp [diskFlag] at this
      dsimp only [diskFlag, diskWords]
      sep_apply (show Assn.list rPtr [] = 1 from Assn.list_nil _)
      sep_apply (st_outBuf_miss_draw hXQ_le hYQ_le holdXQ holdYQ hMV_len hME_len
        (subOrigV_length_le n (markPred M_V)) (maskOrigE_length_le S.graph M_E))
      sep_run
      rw [← hPost]; dsimp only
      refine st_test_post_entail_miss (w := w) (Assn.noDebt_free (newHp + rem) extraHp) ?_
        (fun h => hnotFlat h.2)
        (le_trans hnewHp_le (Nat.add_le_add_left hC_le hp_1)) ?_
      · have hT : flatBlockTestCost C_disk S.graph.n S.graph.m S.sites.length P.encode.length =
            C_disk * (S.graph.n + S.graph.m + S.sites.length + P.encode.length + 1) +
            4500 * (S.graph.n + S.graph.m + S.sites.length + P.encode.length + 1) := by
          simp only [flatBlockTestCost]; ring
        have hC : C_disk * (S.graph.n + S.graph.m + XQ.length + YQ.length + 1) ≤
            C_disk * (S.graph.n + S.graph.m + S.sites.length + P.encode.length + 1) :=
          Nat.mul_le_mul_left C_disk (by wr_omega)
        simp only [hT, flatBlockMasksCost, flatIsoCheckCost, flatDrawStripSocCost, holdScr_len, n, m, sLen]; wr_omega
      · dsimp only [n, m, sLen, XQ, YQ]; ac_rfl

/-! ## 5. Bundled deterministic module `flatStripTestCoreMod` -/

def stSHMod : Module String := renameModule (fun s => "st_sh_" ++ s) flatStripHelpersMod
def stTXMod : Module String := renameModule (fun s => "st_tx_" ++ s) flatTxSliceMod
def stHPMod : Module String := renameModule (fun s => "st_hp_" ++ s) flatJumpElimHelpersMod

/-- Core strip-testing module parameterized by the disk entry name `diskEntry` (placed alongside
`wramGraphMod`, `arrayMod`, and the `Disk` module). Exports `"flat_draw_strip_soc"` (reused by
Lemma 10.6) and `"flat_test_block_iso_flat"`. -/
def flatStripTestTopMod (diskEntry : String) : Module String :=
  ⟨[("flat_st_build_masks", fun idx => flatBuildBlockMasks
      (idx "fill") (idx "copy") (idx "st_tx_flat_ts_mark_slice")
      (idx "st_tx_flat_ts_mark_slice_tx") (idx "st_sh_flat_sh_extract_bank")
      (idx "st_hp_flat_je_diff_mask") (idx "st_hp_flat_je_union_mask")),
    ("flat_st_iso_check", fun idx => flatRunIsoCheck
      (idx "st_sh_flat_sh_check_chords") (idx "compOff")
      (idx "st_sh_flat_sh_check_comps") (idx "st_sh_flat_sh_build_vert_mask")
      (idx "st_sh_flat_sh_build_edge_mask")),
    ("flat_draw_strip_soc", fun idx => flatDrawStripSoc
      (idx "fill") (idx "st_sh_flat_sh_build_soc") (idx diskEntry)),
    ("flat_test_block_iso_flat", fun idx => flatTestBlockIsoAndFlat
      (idx "fill") (idx "flat_st_build_masks")
      (idx "flat_st_iso_check") (idx "flat_draw_strip_soc"))]⟩

def flatStripTestCoreMod (diskEntry : String) : Module String :=
  ⟨(flatStripTestTopMod diskEntry).procs ++ stSHMod.procs ++ stTXMod.procs ++ stHPMod.procs⟩

private lemma st_prefix_inj (p : String) : Function.Injective (fun s => p ++ s) := by
  intro a b h
  have := congrArg String.toList h
  simp only [String.toList_append, List.append_cancel_left_eq] at this
  exact String.ext_iff.mpr this

private lemma st_prefix_disj {p₁ p₂ : String} (h : p₁.length = p₂.length ∧ p₁ ≠ p₂) (a b : String) :
    p₁ ++ a ≠ p₂ ++ b := by
  intro heq
  have h1 := congrArg (fun s => s.toList.take p₁.toList.length) heq
  simp only [String.toList_append, List.take_left] at h1
  have hlen : p₁.toList.length = p₂.toList.length := by simpa [String.length_toList] using h.1
  rw [hlen, List.take_left] at h1
  exact h.2 (String.ext_iff.mpr h1)

private lemma st_rename_names (p : String) (m : Module String) :
    (renameModule (fun s => p ++ s) m).names = m.names.map (fun s => p ++ s) := by
  simp [renameModule, Module.names, List.map_map]

private lemma st_rename_nodup (p : String) {m : Module String} (h : m.names.Nodup) :
    (renameModule (fun s => p ++ s) m).names.Nodup := by
  rw [st_rename_names]; exact h.map (st_prefix_inj p)

theorem flatStripTestCoreMod_deterministic (diskEntry : String) :
    (flatStripTestCoreMod diskEntry).NoRand ∧ (flatStripTestCoreMod diskEntry).names.Nodup := by
  constructor
  · intro pair hmem idx
    simp only [flatStripTestCoreMod, List.mem_append] at hmem
    rcases hmem with ((h | h) | h) | h
    · simp only [flatStripTestTopMod, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;>
        simp [flatBuildBlockMasks, flatRunIsoCheck, flatDrawStripSoc, flatTestBlockIsoAndFlat, Stmt.NoRand]
    · exact renameModule_noRand _ flatStripHelpersMod_deterministic.1 pair h idx
    · exact renameModule_noRand _ flatTxSliceMod_deterministic.1 pair h idx
    · exact renameModule_noRand _ flatJumpElimHelpersMod_deterministic.1 pair h idx
  · have hnames : (flatStripTestCoreMod diskEntry).names =
        (flatStripTestTopMod diskEntry).names ++ stSHMod.names ++ stTXMod.names ++ stHPMod.names := by
      simp [flatStripTestCoreMod, Module.names, List.map_append]
    rw [hnames]
    have hTop : (flatStripTestTopMod diskEntry).names =
        ["flat_st_build_masks", "flat_st_iso_check", "flat_draw_strip_soc", "flat_test_block_iso_flat"] := rfl
    have hTop_nd : (flatStripTestTopMod diskEntry).names.Nodup := by rw [hTop]; decide
    have hTop_nost : ∀ x ∈ (flatStripTestTopMod diskEntry).names,
        ∀ p : String, p.toList.take 3 = "st_".toList → ∀ t, x ≠ p ++ t := by
      intro x hx p hp t heq
      have h3 := congrArg (fun s => s.toList.take 3) heq
      have hp3 : (p ++ t).toList.take 3 = "st_".toList := by
        rw [String.toList_append, List.take_append_of_le_length (by
          have := congrArg List.length hp; simp at this; wr_omega)]
        exact hp
      rw [hp3] at h3; rw [hTop] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact absurd h3 (by decide)
    have hSH := st_rename_nodup "st_sh_" flatStripHelpersMod_deterministic.2
    have hTX := st_rename_nodup "st_tx_" flatTxSliceMod_deterministic.2
    have hHP := st_rename_nodup "st_hp_" flatJumpElimHelpersMod_deterministic.2
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hTop_nd, hSH, ?_⟩, hTX, ?_⟩, hHP, ?_⟩
    · intro x hx y hy; rw [stSHMod, st_rename_names, List.mem_map] at hy
      rcases hy with ⟨t, _, rfl⟩; exact hTop_nost x hx "st_sh_" (by decide) t
    · intro x hx y hy; rw [stTXMod, st_rename_names, List.mem_map] at hy
      rcases hy with ⟨t, _, rfl⟩
      simp only [List.mem_append] at hx
      rcases hx with hx | hx
      · exact hTop_nost x hx "st_tx_" (by decide) t
      · rw [stSHMod, st_rename_names, List.mem_map] at hx
        rcases hx with ⟨t', _, rfl⟩; exact st_prefix_disj (p₁ := "st_sh_") (p₂ := "st_tx_") ⟨by decide, by decide⟩ t' t
    · intro x hx y hy; rw [stHPMod, st_rename_names, List.mem_map] at hy
      rcases hy with ⟨t, _, rfl⟩
      simp only [List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · exact hTop_nost x hx "st_hp_" (by decide) t
      · rw [stSHMod, st_rename_names, List.mem_map] at hx
        rcases hx with ⟨t', _, rfl⟩; exact st_prefix_disj (p₁ := "st_sh_") (p₂ := "st_hp_") ⟨by decide, by decide⟩ t' t
      · rw [stTXMod, st_rename_names, List.mem_map] at hx
        rcases hx with ⟨t', _, rfl⟩; exact st_prefix_disj (p₁ := "st_tx_") (p₂ := "st_hp_") ⟨by decide, by decide⟩ t' t

theorem flatStripTestCoreMod_meets {w C_disk : ℕ} {prog : Program} {idx : String → ℕ}
    {diskEntry : String}
    (hpCore : (flatStripTestCoreMod diskEntry).Placed prog idx)
    (hpWram : wramGraphMod.Placed prog idx)
    (hpArr : arrayMod.Placed prog idx)
    (hdisk : Meets w prog (idx diskEntry) (diskSpec w C_disk)) :
    Meets w prog (idx "flat_draw_strip_soc") ((flatDrawStripSocSpec w C_disk).withCost fun x _ =>
      flatDrawStripSocCost C_disk x.G.n x.G.m x.XQ.length x.YQ.length) ∧
    Meets w prog (idx "flat_test_block_iso_flat") ((flatTestBlockIsoAndFlatSpec w C_disk).withCost fun x _ =>
      flatBlockTestCost C_disk x.S.graph.n x.S.graph.m x.S.sites.length x.P.encode.length) := by
  have hpTop : (flatStripTestTopMod diskEntry).Placed prog idx := fun n b hb =>
    hpCore n b (by first | mem_step | simp [flatStripTestCoreMod, hb])
  have hpSH : flatStripHelpersMod.Placed prog (idx ∘ fun s => "st_sh_" ++ s) :=
    placed_of_renameModule (fun n b hb => hpCore n b (by first | mem_step | simp [flatStripTestCoreMod, stSHMod, hb]))
  have hpTX : flatTxSliceMod.Placed prog (idx ∘ fun s => "st_tx_" ++ s) :=
    placed_of_renameModule (fun n b hb => hpCore n b (by first | mem_step | simp [flatStripTestCoreMod, stTXMod, hb]))
  have hpHP : flatJumpElimHelpersMod.Placed prog (idx ∘ fun s => "st_hp_" ++ s) :=
    placed_of_renameModule (fun n b hb => hpCore n b (by first | mem_step | simp [flatStripTestCoreMod, stHPMod, hb]))
  have hfill := fill_meets (w := w) (arrayMod_get hpArr (n := "fill") (s := fill) (by first | mem_step | simp [arrayMod]))
  have hcopy := copy_meets (w := w) (arrayMod_get hpArr (n := "copy") (s := copy) (by first | mem_step | simp [arrayMod]))
  have hsh_vm := flatBuildVertMap_meets (w := w)
    (hpSH.get (n := "flat_sh_vert_map") (b := fun _ => flatBuildVertMap) (by first | mem_step | simp [flatStripHelpersMod]))
  have hsh_es := flatBuildEdgeSub_meets (w := w)
    (hpSH.get (n := "flat_sh_edge_sub") (b := fun _ => flatBuildEdgeSub) (by first | mem_step | simp [flatStripHelpersMod]))
  have hsh_cp := copy_meets (w := w)
    (hpSH.get (n := "flat_sh_copy") (b := fun _ => copy) (by first | mem_step | simp [flatStripHelpersMod]))
  have hsh_em := flatEmitMappedList_meets (w := w)
    (hpSH.get (n := "flat_sh_emit_mapped") (b := fun _ => flatEmitMappedList) (by first | mem_step | simp [flatStripHelpersMod]))
  have hsoc := flatBuildStripSoc_meets (w := w)
    (hpSH.get (n := "flat_sh_build_soc")
      (b := fun idx => flatBuildStripSoc (idx "flat_sh_vert_map") (idx "flat_sh_edge_sub")
        (idx "flat_sh_copy") (idx "flat_sh_emit_mapped"))
      (by first | mem_step | simp [flatStripHelpersMod])) hsh_vm hsh_es hsh_cp hsh_em
  have hdraw := flatDrawStripSoc_meets
    (hpTop.get (n := "flat_draw_strip_soc")
      (b := fun idx => flatDrawStripSoc (idx "fill") (idx "st_sh_flat_sh_build_soc") (idx diskEntry))
      (by first | mem_step | simp [flatStripTestTopMod])) hfill hsoc hdisk
  refine ⟨hdraw, ?_⟩
  by_cases hw1 : 1 < 2 ^ w
  · have htx_mark := markSlice_meets (w := w)
      (hpTX.get (n := "flat_ts_mark_slice") (b := fun _ => markSlice) (by first | mem_step | simp [flatTxSliceMod]))
    have htx_hdr := flatPathHeader_meets (w := w)
      (hpTX.get (n := "flat_ts_path_header") (b := fun _ => flatPathHeader) (by first | mem_step | simp [flatTxSliceMod]))
    have htx_skip := flatSkipPaths_meets (w := w)
      (hpTX.get (n := "flat_ts_skip_paths") (b := fun idx => flatSkipPaths (idx "flat_ts_path_header"))
        (by first | mem_step | simp [flatTxSliceMod])) htx_hdr
    have htx_step := flatMarkPathStep_meets (w := w)
      (hpTX.get (n := "flat_ts_mark_path_step")
        (b := fun idx => flatMarkPathStep (idx "flat_ts_path_header") (idx "flat_ts_mark_slice"))
        (by first | mem_step | simp [flatTxSliceMod])) htx_hdr htx_mark
    have htx_bd := flatMarkBoundaryPath_meets (w := w)
      (hpTX.get (n := "flat_ts_mark_bd_path")
        (b := fun idx => flatMarkBoundaryPath (idx "flat_ts_path_header") (idx "flat_ts_mark_slice"))
        (by first | mem_step | simp [flatTxSliceMod])) htx_hdr htx_mark
    have htx_slice := flatMarkTxSlice_meets (w := w)
      (hpTX.get (n := "flat_ts_mark_slice_tx")
        (b := fun idx => flatMarkTxSlice (idx "flat_ts_skip_paths") (idx "flat_ts_mark_bd_path") (idx "flat_ts_mark_path_step"))
        (by first | mem_step | simp [flatTxSliceMod])) htx_skip htx_bd htx_step
    have hsh_find := flatFindPos_meets (w := w)
      (hpSH.get (n := "flat_sh_find_pos") (b := fun _ => flatFindPos) (by first | mem_step | simp [flatStripHelpersMod]))
    have hsh_cs := copySlice_meets (w := w)
      (hpSH.get (n := "flat_sh_copy_slice") (b := fun _ => copySlice) (by first | mem_step | simp [flatStripHelpersMod]))
    have hsh_bank := flatExtractBankSlice_meets (w := w)
      (hpSH.get (n := "flat_sh_extract_bank")
        (b := fun idx => flatExtractBankSlice (idx "flat_sh_find_pos") (idx "flat_sh_copy_slice"))
        (by first | mem_step | simp [flatStripHelpersMod])) hsh_find hsh_cs
    have hdiff := flatDiffMaskProc_meets (w := w)
      (hpHP.get (n := "flat_je_diff_mask") (b := fun _ => flatDiffMaskProc) (by first | mem_step | simp [flatJumpElimHelpersMod]))
    have hunion := flatUnionMaskProc_meets (w := w)
      (hpHP.get (n := "flat_je_union_mask") (b := fun _ => flatUnionMaskProc) (by first | mem_step | simp [flatJumpElimHelpersMod]))
    have hmasks := flatBuildBlockMasks_meets
      (hpTop.get (n := "flat_st_build_masks")
        (b := fun idx => flatBuildBlockMasks (idx "fill") (idx "copy") (idx "st_tx_flat_ts_mark_slice")
          (idx "st_tx_flat_ts_mark_slice_tx") (idx "st_sh_flat_sh_extract_bank")
          (idx "st_hp_flat_je_diff_mask") (idx "st_hp_flat_je_union_mask"))
        (by first | mem_step | simp [flatStripTestTopMod]))
      hfill hcopy htx_mark htx_slice hsh_bank hdiff hunion
    have hpCO := wramGraphMod_placed_compOff hpWram
    have hco := compOff_meets hw1
      (hpCO.get (n := "compOff") (b := fun idx => compOff (idx "compOffLoop")) (by first | mem_step | simp [compOffMod]))
      (compOffLoop_meets hw1
        (hpCO.get (n := "compOffLoop") (b := fun idx => compOffLoop (idx "compOffBfs")) (by first | mem_step | simp [compOffMod]))
        (compOffBfs_meets hw1
          (hpCO.get (n := "compOffBfs") (b := fun idx => compOffBfs (idx "compOffScan")) (by first | mem_step | simp [compOffMod]))
          (compOffScan_meets hw1
            (hpCO.get (n := "compOffScan") (b := fun _ => compOffScan) (by first | mem_step | simp [compOffMod])))))
    have hchords := flatCheckChords_meets (w := w)
      (hpSH.get (n := "flat_sh_check_chords") (b := fun _ => flatCheckChords) (by first | mem_step | simp [flatStripHelpersMod]))
    have hrange := flatScanCompRange_meets (w := w)
      (hpSH.get (n := "flat_sh_scan_comp_range") (b := fun _ => flatScanCompRange) (by first | mem_step | simp [flatStripHelpersMod]))
    have hcomps := flatCheckComps_meets (w := w)
      (hpSH.get (n := "flat_sh_check_comps") (b := fun idx => flatCheckComps (idx "flat_sh_scan_comp_range"))
        (by first | mem_step | simp [flatStripHelpersMod])) hrange
    have hvm := flatBuildStripVertMaskProc_meets (w := w)
      (hpSH.get (n := "flat_sh_build_vert_mask") (b := fun _ => flatBuildStripVertMaskProc) (by first | mem_step | simp [flatStripHelpersMod]))
    have hem := flatBuildStripEdgeMaskProc_meets (w := w)
      (hpSH.get (n := "flat_sh_build_edge_mask") (b := fun _ => flatBuildStripEdgeMaskProc) (by first | mem_step | simp [flatStripHelpersMod]))
    have hiso := flatRunIsoCheck_meets
      (hpTop.get (n := "flat_st_iso_check")
        (b := fun idx => flatRunIsoCheck (idx "st_sh_flat_sh_check_chords") (idx "compOff")
          (idx "st_sh_flat_sh_check_comps") (idx "st_sh_flat_sh_build_vert_mask")
          (idx "st_sh_flat_sh_build_edge_mask"))
        (by first | mem_step | simp [flatStripTestTopMod])) hchords hco hcomps hvm hem
    exact flatTestBlockIsoAndFlat_meets
      (hpTop.get (n := "flat_test_block_iso_flat")
        (b := fun idx => flatTestBlockIsoAndFlat (idx "fill") (idx "flat_st_build_masks")
          (idx "flat_st_iso_check") (idx "flat_draw_strip_soc"))
        (by first | mem_step | simp [flatStripTestTopMod])) hfill hmasks hiso hdraw
  · have hproc := hpTop.get (n := "flat_test_block_iso_flat")
      (b := fun idx => flatTestBlockIsoAndFlat (idx "fill") (idx "flat_st_build_masks")
        (idx "flat_st_iso_check") (idx "flat_draw_strip_soc"))
      (by first | mem_step | simp [flatStripTestTopMod])
    sep_enter _ with _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw1'
    wr_omega

end

end MinorDecomp.Wall
