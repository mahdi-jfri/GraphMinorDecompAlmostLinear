module

public import MinorDecomp.Wall.FlatTransAlgoStripMath
public import MinorDecomp.Wall.FlatTransAlgoStripHelpers
public import MinorDecomp.Wall.FlatTransAlgoTxSlice
public import MinorDecomp.Wall.FlatTransAlgoJumpElimHelpers
public import MinorDecomp.Wall.FlatTransAlgoStripTestProg
public import MinorDecomp.Wram.Module
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-time substrip extraction and mask-overlap test for Lemma 10.6 (`lem:strip-cuts`)

This file implements and verifies the three linear-time Word-RAM procedures used in the
Lemma 10.6 algorithm (Section 10):

1. `stripMarkHitBankComps`: given a list of boundary society vertices `arr` (`XQ` or `YQ`), an
   excluded mask `mXoff` (`Bd ∪ Z`), and the `compOff` component-label array `L_comp`, marks
   `hitBank[L_comp[s]] := 1` for every internal boundary society vertex `s ∈ arr` with
   `mXoff[s] = 0`.
2. `stripCheckMasksOverlap`: scans `v = 0 .. n - 1` and returns `1` iff
   `∃ v < n, m1[v] ≠ 0 ∧ m2[v] ≠ 0` (used to test whether a candidate substrip `M_V` meets the
   guard vertex mask `M_G`).
3. `stripExtractSubstrip`: extracts `(XQ, YQ, M_V, M_E)` for an isolated
   planar slice `Q_orig[lo .. hi)` in `(G - Z) - Bd` by calling `fill`, `flatMarkTxSlice`,
   `flatExtractBankSlice` (twice), `flatUnionMaskProc`, `compOff`, `stripMarkHitBankComps` (twice),
   `flatBuildStripVertMaskProc`, and `flatBuildStripEdgeMaskProc`. Soundness uses
   `substrip_compOff_verts_edges` (`MinorDecomp.Wall.FlatTransAlgoStripMath`).

All procedures are bundled into a single deterministic prefix-disjoint module
`stripSubstripCoreMod` (prefix `"sc_ss_"`).
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

/-! ## 0. Small separation-logic helpers -/

private lemma ss_free_split (a n m : ℕ) :
    Assn.free a (n + m) = Assn.free a n * Assn.free (a + n) m := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private lemma ss_block_merge {a n b m : ℕ} (h : b = a + n) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  subst h; exact (Assn.block_add a n m).symm

private lemma ss_free_le_block (a n : ℕ) : Assn.free a n ≤ Assn.block a n :=
  Assn.list_le_block List.length_replicate

private lemma ss_pt_le_block (a v : ℕ) : (a ↦ v) ≤ Assn.block a 1 := by
  have : Assn.list a [v] ≤ Assn.block a 1 := Assn.list_le_block rfl
  simpa [Assn.list_cons, Assn.list_nil] using this

private lemma ss_block_two_eq (a : ℕ) :
    Assn.block a 2 = (⨆ x, a ↦ x) * (⨆ y, a + 1 ↦ y) := by
  have h1 : ∀ p : ℕ, Assn.block p 1 = ⨆ v, p ↦ v := fun p => by
    rw [Assn.block_succ, Assn.block_zero]; simp
  rw [show (2 : ℕ) = 1 + 1 by rfl, Assn.block_add, h1, h1]

private lemma ss_graph_encode_len (G : Graph) : G.encode.length = 2 + (G.m + G.m) := by
  have hflat : ∀ ps : List (ℕ × ℕ), (ps.flatMap fun p => [p.1, p.2]).length = ps.length + ps.length := by
    intro ps; induction ps with
    | nil => simp
    | cons a t ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; wr_omega
  unfold Graph.encode Graph.m encPairs
  simp only [List.length_cons, hflat]; wr_omega

/-! ## 1. `stripMarkHitBankComps` -/

/-- Pure specification of marking `hitBank[L_comp[arr[i]]] := 1` for every `i < k` with
`mXoff[arr[i]] = 0`. -/
def stripMarkBankPrefix (arr mXoff L_comp init : List ℕ) : ℕ → List ℕ
  | 0 => init
  | k + 1 =>
    let prev := stripMarkBankPrefix arr mXoff L_comp init k
    let s := arr.getD k 0
    if mXoff.getD s 0 = 0 then prev.set (L_comp.getD s 0) 1 else prev

lemma stripMarkBankPrefix_length (arr mXoff L_comp init : List ℕ) (k : ℕ) :
    (stripMarkBankPrefix arr mXoff L_comp init k).length = init.length := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [stripMarkBankPrefix]; split_ifs <;> simp [ih]

lemma stripMarkBankPrefix_getD_ne_zero_iff (arr mXoff L_comp init : List ℕ)
    {k c : ℕ} (hk : k ≤ arr.length) (hc : c < init.length)
    (hbound : ∀ i < k, mXoff.getD (arr.getD i 0) 0 = 0 → L_comp.getD (arr.getD i 0) 0 < init.length) :
    (stripMarkBankPrefix arr mXoff L_comp init k).getD c 0 ≠ 0 ↔
      init.getD c 0 ≠ 0 ∨
      ∃ i < k, mXoff.getD (arr.getD i 0) 0 = 0 ∧ L_comp.getD (arr.getD i 0) 0 = c := by
  induction k with
  | zero => simp [stripMarkBankPrefix]
  | succ k ih =>
    simp only [stripMarkBankPrefix]
    have hplen := stripMarkBankPrefix_length arr mXoff L_comp init k
    have ih' := ih (by wr_omega) (fun i hi => hbound i (by wr_omega))
    split_ifs with h0
    · have hlt : L_comp.getD (arr.getD k 0) 0 < init.length := hbound k (Nat.lt_succ_self k) h0
      by_cases hceq : L_comp.getD (arr.getD k 0) 0 = c
      · rw [hceq, List.getD_eq_getElem _ _ (by simp [hplen, hc]), List.getElem_set_self]
        exact ⟨fun _ => Or.inr ⟨k, Nat.lt_succ_self k, h0, hceq⟩, fun _ => Nat.one_ne_zero⟩
      · rw [List.getD_eq_getElem _ _ (by simp [hplen, hc]), List.getElem_set_ne hceq,
            ← List.getD_eq_getElem _ 0 (by wr_omega), ih']
        constructor
        · rintro (h | ⟨i, hi, hm, hl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨i, by wr_omega, hm, hl⟩
        · rintro (h | ⟨i, hi, hm, hl⟩)
          · exact Or.inl h
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt' | rfl
            · exact Or.inr ⟨i, hlt', hm, hl⟩
            · exact (hceq hl).elim
    · rw [ih']
      constructor
      · rintro (h | ⟨i, hi, hm, hl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i, by wr_omega, hm, hl⟩
      · rintro (h | ⟨i, hi, hm, hl⟩)
        · exact Or.inl h
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt' | rfl
          · exact Or.inr ⟨i, hlt', hm, hl⟩
          · exact (h0 hm).elim

/-- Mark `hitBank[L_comp[s]] := 1` for every society vertex `s ∈ arr[0 .. len - 1]` with
`mXoff[s] = 0`. -/
wram_def stripMarkHitBankComps (arr, len, mXoff, L_comp, hitBank) {
  s := 0
  c := 0
  for i in 0 .. len {
    s := mem[arr + i]
    if mem[mXoff + s] == 0 {
      c := mem[L_comp + s]
      mem[hitBank + c] := 1
    }
  }
  return 0
}

def stripMarkHitBankCompsSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (arr, mXoff, L_comp, init) args =>
    ⨆ (ap : ℕ) (xp : ℕ) (lp : ℕ) (hp : ℕ),
    ⌜args = [ap, arr.length, xp, lp, hp] ∧
      L_comp.length = mXoff.length ∧
      (∀ s ∈ arr, s < mXoff.length) ∧
      (∀ s ∈ arr, mXoff.getD s 0 = 0 → L_comp.getD s 0 < init.length) ∧
      ap + arr.length < 2 ^ w ∧ xp + mXoff.length < 2 ^ w ∧
      lp + L_comp.length < 2 ^ w ∧ hp + init.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list ap arr * Assn.list xp mXoff * Assn.list lp L_comp * Assn.list hp init
  post := fun (arr, mXoff, L_comp, init) args ret =>
    ⨆ (ap : ℕ) (xp : ℕ) (lp : ℕ) (hp : ℕ),
    ⌜args = [ap, arr.length, xp, lp, hp] ∧ ret = 0⌝ *
      Assn.list ap arr * Assn.list xp mXoff * Assn.list lp L_comp *
      Assn.list hp (stripMarkBankPrefix arr mXoff L_comp init arr.length)

theorem stripMarkHitBankComps_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some stripMarkHitBankComps) :
    Meets w p f ((stripMarkHitBankCompsSpec w).withCost fun x _ => 70 * x.1.length + 40) := by
  sep_enter ⟨arr, mXoff, L_comp, init⟩ with hLlen hbound hcomp hap hxp hlp hhp hw
  sep_step; sep_step
  sep_for (fun i (st : ℕ × ℕ) =>
    ⟨[ap, arr.length, xp, lp, hp_1, st.1, st.2, i], i ≤ arr.length, 60 * (arr.length - i) + 10,
      [Assn.list ap arr, Assn.list xp mXoff, Assn.list lp L_comp,
       Assn.list hp_1 (stripMarkBankPrefix arr mXoff L_comp init i)]⟩) with ⟨s_t, c_t⟩
  · have hplen := stripMarkBankPrefix_length arr mXoff L_comp init i
    have hs_mem : arr[i]'hhi ∈ arr := List.getElem_mem hhi
    have hs_lt : arr[i]'hhi < mXoff.length := hbound _ hs_mem
    have hs_get : arr[i]'hhi = arr.getD i 0 := (List.getD_eq_getElem _ _ hhi).symm
    have hx_get : mXoff[arr[i]'hhi]'hs_lt = mXoff.getD (arr.getD i 0) 0 := by
      rw [← hs_get, List.getD_eq_getElem _ _ hs_lt]
    sep_step -- s := mem[arr + i]
    sep_step -- if mem[mXoff + s] == 0
    · have h0 : mXoff.getD (arr.getD i 0) 0 = 0 := hx_get ▸ hcond
      have hc_lt : L_comp.getD (arr.getD i 0) 0 < init.length := by
        rw [← hs_get]; exact hcomp _ hs_mem (hs_get.symm ▸ h0)
      have hL_get : L_comp[arr[i]'hhi]'(by wr_omega) = L_comp.getD (arr.getD i 0) 0 := by
        rw [← hs_get, List.getD_eq_getElem _ _ (by wr_omega)]
      sep_step -- c := mem[L_comp + s]
      rw [hL_get] at hc; subst hc
      have hstep : (stripMarkBankPrefix arr mXoff L_comp init i).set (L_comp.getD (arr.getD i 0) 0) 1 =
          stripMarkBankPrefix arr mXoff L_comp init (i + 1) := by
        simp only [stripMarkBankPrefix, h0, ↓reduceIte]
      sep_step -- mem[hitBank + c] := 1
    · have hne : mXoff.getD (arr.getD i 0) 0 ≠ 0 := hx_get ▸ hcond
      have hstep : stripMarkBankPrefix arr mXoff L_comp init i =
          stripMarkBankPrefix arr mXoff L_comp init (i + 1) := by
        simp only [stripMarkBankPrefix, hne, ↓reduceIte]
      rw [hstep]
      sep_step -- Stmt.nop
  · sep_run

/-! ## 2. `stripCheckMasksOverlap` -/

/-- Pure prefix result of checking whether `m1` and `m2` share a marked index `< k`. -/
def stripOverlapPrefix (m1 m2 : List ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if m1.getD k 0 ≠ 0 ∧ m2.getD k 0 ≠ 0 then 1 else stripOverlapPrefix m1 m2 k

lemma stripOverlapPrefix_le_one (m1 m2 : List ℕ) (k : ℕ) :
    stripOverlapPrefix m1 m2 k ≤ 1 := by
  induction k with
  | zero => simp [stripOverlapPrefix]
  | succ k ih => simp only [stripOverlapPrefix]; split_ifs <;> wr_omega

lemma stripOverlapPrefix_eq_one_iff (m1 m2 : List ℕ) (k : ℕ) :
    stripOverlapPrefix m1 m2 k = 1 ↔ ∃ v < k, m1.getD v 0 ≠ 0 ∧ m2.getD v 0 ≠ 0 := by
  induction k with
  | zero => simp [stripOverlapPrefix]
  | succ k ih =>
    simp only [stripOverlapPrefix]
    split_ifs with h
    · exact ⟨fun _ => ⟨k, Nat.lt_succ_self k, h⟩, fun _ => rfl⟩
    · rw [ih]
      constructor
      · rintro ⟨v, hv, hm⟩; exact ⟨v, by wr_omega, hm⟩
      · rintro ⟨v, hv, hm⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
        · exact ⟨v, hlt, hm⟩
        · exact (h hm).elim

/-- Return `1` iff `∃ v < n, mem[m1 + v] ≠ 0 ∧ mem[m2 + v] ≠ 0`, else `0`. -/
wram_def stripCheckMasksOverlap (m1, m2, n) {
  hit := 0
  for v in 0 .. n {
    if mem[m1 + v] {
      if mem[m2 + v] {
        hit := 1
      }
    }
  }
  return hit
}

def stripCheckMasksOverlapSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (m1, m2) args => ⨆ (p1 : ℕ) (p2 : ℕ),
    ⌜args = [p1, p2, m1.length] ∧ m2.length = m1.length ∧
      p1 + m1.length < 2 ^ w ∧ p2 + m2.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list p1 m1 * Assn.list p2 m2
  post := fun (m1, m2) args ret => ⨆ (p1 : ℕ) (p2 : ℕ),
    ⌜args = [p1, p2, m1.length] ∧ ret = stripOverlapPrefix m1 m2 m1.length ∧
      (ret = 0 ∨ ret = 1) ∧
      (ret = 1 ↔ ∃ v < m1.length, m1.getD v 0 ≠ 0 ∧ m2.getD v 0 ≠ 0)⌝ *
      Assn.list p1 m1 * Assn.list p2 m2

theorem stripCheckMasksOverlap_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some stripCheckMasksOverlap) :
    Meets w p f ((stripCheckMasksOverlapSpec w).withCost fun x _ => 60 * x.1.length + 30) := by
  sep_enter ⟨m1, m2⟩ with hlen hp1 hp2 hw
  sep_step
  sep_for (fun v =>
    ⟨[p1, p2, m1.length, stripOverlapPrefix m1 m2 v, v], v ≤ m1.length, 50 * (m1.length - v) + 10,
      [Assn.list p1 m1, Assn.list p2 m2]⟩)
  · have h1 : m1[v]'hhi = m1.getD v 0 := (List.getD_eq_getElem _ _ hhi).symm
    have h2 : m2[v]'(by wr_omega) = m2.getD v 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    sep_step -- if mem[m1 + v]
    · sep_step -- if mem[m2 + v]
      · have hstep : stripOverlapPrefix m1 m2 (v + 1) = 1 := by
          simp only [stripOverlapPrefix]; rw [ite_eq_left ⟨h1 ▸ hcond, h2 ▸ hcond_1⟩]
        sep_step -- hit := 1
      · have hstep : stripOverlapPrefix m1 m2 (v + 1) = stripOverlapPrefix m1 m2 v := by
          simp only [stripOverlapPrefix]; split_ifs with h
          · exact absurd (h2.symm ▸ h.2) (by wr_omega)
          · rfl
        sep_step -- Stmt.nop
    · have hstep : stripOverlapPrefix m1 m2 (v + 1) = stripOverlapPrefix m1 m2 v := by
        simp only [stripOverlapPrefix]; split_ifs with h
        · exact absurd (h1.symm ▸ h.1) (by wr_omega)
        · rfl
      sep_step -- Stmt.nop
  · have hle := stripOverlapPrefix_le_one m1 m2 m1.length
    have hiff := stripOverlapPrefix_eq_one_iff m1 m2 m1.length
    sep_run

/-! ## 3. `stripExtractSubstrip` -/

/-- Scratch workspace size for `stripExtractSubstrip`. -/
def stripExtractSpace (n m : ℕ) : ℕ :=
  8 * n + 3 * m + 10

/-- Linear time budget for `stripExtractSubstrip`. -/
def stripExtractCost (n m sLen txLen : ℕ) : ℕ :=
  1100 * n + 600 * m + 400 * sLen + 500 * txLen + 2500

/-- Extract `(XQ, YQ, M_V, M_E)` for slice `Q_orig[lo .. hi)` of oriented transaction `tx` in
`deleteVertsSociety S Z`.
- `ws` has `stripExtractSpace n m = 8*n + 3*m + 10` words (passed as `Assn.block`, returned as `Assn.block`).
- Writes `XQ` (`xqLen` words) to `xqOut` (`sLen` words), `YQ` (`yqLen` words) to `yqOut` (`sLen` words),
  `[xqLen, yqLen]` to `lensOut` (`2` words), `M_V` (`n` words) to `mvOut`, and `M_E` (`m` words) to `meOut`. -/
wram_def stripExtractSubstrip (fillP markSliceP extBankP unionP compOffP markBankP vertMaskP edgeMaskP : ℕ)
    (g, o, nb, xp, xLen, yp, yLen, tx, lo, hi, zp, xqOut, yqOut, lensOut, mvOut, meOut, ws) {
  n := mem[g]
  m := mem[g + 1]
  sp := 8 * n + 3 * m + 10
  unused := fillP(ws, sp, 0)
  mTxV := ws
  mTxE := mTxV + n
  mBd := mTxE + m
  mXoff := mBd + n
  e4 := mXoff + n
  hdr := e4 + 4
  pCO := hdr + 4
  hitBank := pCO + 4 * n + m + m + 2
  unused := markSliceP(tx, lo, hi, mTxV, mTxE, mBd, e4, hdr)
  x0 := mem[e4]
  y0 := mem[e4 + 1]
  x1 := mem[e4 + 2]
  y1 := mem[e4 + 3]
  xqLen := extBankP(xp, xLen, x0, x1, xqOut)
  yqLen := extBankP(yp, yLen, y1, y0, yqOut)
  mem[lensOut] := xqLen
  mem[lensOut + 1] := yqLen
  unused := unionP(mBd, zp, mXoff, n)
  numComp := compOffP(o, nb, n, mXoff, pCO)
  unused := markBankP(xqOut, xqLen, mXoff, pCO, hitBank)
  unused := markBankP(yqOut, yqLen, mXoff, pCO, hitBank)
  unused := vertMaskP(mBd, mXoff, pCO, hitBank, mvOut, n)
  unused := edgeMaskP(g, mTxE, mvOut, mBd, meOut)
  return 0
}

structure SubstripExtractInput where
  S : Society
  Z : Finset ℕ
  X : List ℕ
  Y : List ℕ
  P : Transaction
  lo : ℕ
  hi : ℕ
  M_Z : List ℕ
  sLen : ℕ

/-- Opaque precondition bundle for `stripExtractSubstrip`. -/
structure SubstripExtractPre (x : SubstripExtractInput) : Prop where
  holds :
    let SZ := deleteVertsSociety x.S x.Z
    let Q_orig : Transaction := ⟨(x.P.paths.drop x.lo).take (x.hi - x.lo)⟩
    let Q := canonicalLiftTx x.S.graph x.Z Q_orig
    let Plo := x.P.paths.getD x.lo ⟨[], []⟩
    let Phi := x.P.paths.getD (x.hi - 1) ⟨[], []⟩
    let XQ := subSlice x.X (x.X.idxOf Plo.first) (x.X.idxOf Phi.first)
    let YQ := subSlice x.Y (x.Y.idxOf Phi.last) (x.Y.idxOf Plo.last)
    x.S.IsValid ∧
    (∀ z ∈ x.Z, z ∉ x.S.sites) ∧
    x.M_Z.length = x.S.graph.n ∧
    Wram.markSet x.M_Z = (x.Z : Set ℕ) ∧
    x.X.Nodup ∧ x.Y.Nodup ∧ x.X.length ≤ x.sLen ∧ x.Y.length ≤ x.sLen ∧
    (∀ v ∈ x.X, v < x.S.graph.n) ∧ (∀ v ∈ x.Y, v < x.S.graph.n) ∧
    x.lo + 1 < x.hi ∧ x.hi ≤ x.P.paths.length ∧
    (∀ q ∈ x.P.paths, q.verts ≠ [] ∧ (∀ v ∈ q.verts, v < x.S.graph.n) ∧ (∀ e ∈ q.edges, e < x.S.graph.m)) ∧
    Plo.first ∈ x.X ∧ Phi.first ∈ x.X ∧ x.X.idxOf Plo.first ≤ x.X.idxOf Phi.first ∧
    Phi.last ∈ x.Y ∧ Plo.last ∈ x.Y ∧ x.Y.idxOf Phi.last ≤ x.Y.idxOf Plo.last ∧
    (∀ q ∈ Q_orig.paths, ∀ v ∈ q.verts, v ∉ x.Z) ∧
    (∀ q ∈ Q_orig.paths, q.IsPathIn x.S.graph {v | v < x.S.graph.n} {e | e < x.S.graph.m}) ∧
    IsPlanarWithSegments SZ Q XQ YQ ∧
    IsIsolatedTransaction SZ Q XQ YQ

/-- Opaque word-size fit bundle for `stripExtractSubstrip`. -/
structure SubstripExtractFit (w : ℕ) (x : SubstripExtractInput)
    (g o nb xp yp tx zp xqOut yqOut lensOut mvOut meOut ws : ℕ) : Prop where
  holds :
    g + x.S.graph.encode.length < 2 ^ w ∧
    o + x.S.graph.n + 1 < 2 ^ w ∧
    nb + (x.S.graph.m + x.S.graph.m) < 2 ^ w ∧
    xp + x.X.length < 2 ^ w ∧ yp + x.Y.length < 2 ^ w ∧
    tx + x.P.encode.length < 2 ^ w ∧ zp + x.S.graph.n < 2 ^ w ∧
    xqOut + x.sLen < 2 ^ w ∧ yqOut + x.sLen < 2 ^ w ∧
    lensOut + 2 < 2 ^ w ∧ mvOut + x.S.graph.n < 2 ^ w ∧ meOut + x.S.graph.m < 2 ^ w ∧
    ws + stripExtractSpace x.S.graph.n x.S.graph.m < 2 ^ w ∧ 1 < 2 ^ w

/-- Opaque postcondition bundle for `stripExtractSubstrip`. -/
structure SubstripExtractPost (x : SubstripExtractInput) (M_V M_E : List ℕ) : Prop where
  holds :
    let SZ := deleteVertsSociety x.S x.Z
    let Q_orig : Transaction := ⟨(x.P.paths.drop x.lo).take (x.hi - x.lo)⟩
    let Q := canonicalLiftTx x.S.graph x.Z Q_orig
    let Plo := x.P.paths.getD x.lo ⟨[], []⟩
    let Phi := x.P.paths.getD (x.hi - 1) ⟨[], []⟩
    let XQ := subSlice x.X (x.X.idxOf Plo.first) (x.X.idxOf Phi.first)
    let YQ := subSlice x.Y (x.Y.idxOf Phi.last) (x.Y.idxOf Plo.last)
    M_V.length = x.S.graph.n ∧ M_E.length = x.S.graph.m ∧
    (∀ v < x.S.graph.n, M_V.getD v 0 ≠ 0 ↔ v ∈ (stripSubgraph SZ Q XQ YQ).verts) ∧
    (∀ e < x.S.graph.m, M_E.getD e 0 ≠ 0 ↔
      ∃ (_ : edgeMissesZ x.S.graph x.Z e = true),
        delEdgeNewId x.S.graph x.Z e ∈ (stripSubgraph SZ Q XQ YQ).edges) ∧
    (∀ e < x.S.graph.m, M_E.getD e 0 ≠ 0 →
      M_V.getD (x.S.graph.edges.getD e (0, 0)).1 0 ≠ 0 ∧
      M_V.getD (x.S.graph.edges.getD e (0, 0)).2 0 ≠ 0) ∧
    (∀ v ∈ XQ ++ YQ, v < x.S.graph.n ∧ M_V.getD v 0 ≠ 0)

def stripExtractSubstripSpec (w : ℕ) : Spec SubstripExtractInput where
  pre := fun x args =>
    let n := x.S.graph.n
    let m := x.S.graph.m
    ⨆ (g : ℕ) (o : ℕ) (nb : ℕ) (xp : ℕ) (yp : ℕ) (tx : ℕ) (zp : ℕ)
      (xqOut : ℕ) (yqOut : ℕ) (lensOut : ℕ) (mvOut : ℕ) (meOut : ℕ) (ws : ℕ),
    ⌜args = [g, o, nb, xp, x.X.length, yp, x.Y.length, tx, x.lo, x.hi, zp,
        xqOut, yqOut, lensOut, mvOut, meOut, ws] ∧
      SubstripExtractPre x ∧
      SubstripExtractFit w x g o nb xp yp tx zp xqOut yqOut lensOut mvOut meOut ws⌝ *
      Assn.list g x.S.graph.encode * Assn.adj o nb n (incNbrList x.S.graph) *
      Assn.list xp x.X * Assn.list yp x.Y * Assn.list tx x.P.encode * Assn.list zp x.M_Z *
      Assn.block xqOut x.sLen * Assn.block yqOut x.sLen * Assn.block lensOut 2 *
      Assn.block mvOut n * Assn.block meOut m *
      Assn.block ws (stripExtractSpace n m)
  post := fun x args ret =>
    let n := x.S.graph.n
    let m := x.S.graph.m
    let Plo := x.P.paths.getD x.lo ⟨[], []⟩
    let Phi := x.P.paths.getD (x.hi - 1) ⟨[], []⟩
    let XQ := subSlice x.X (x.X.idxOf Plo.first) (x.X.idxOf Phi.first)
    let YQ := subSlice x.Y (x.Y.idxOf Phi.last) (x.Y.idxOf Plo.last)
    ⨆ (g : ℕ) (o : ℕ) (nb : ℕ) (xp : ℕ) (yp : ℕ) (tx : ℕ) (zp : ℕ)
      (xqOut : ℕ) (yqOut : ℕ) (lensOut : ℕ) (mvOut : ℕ) (meOut : ℕ) (ws : ℕ)
      (M_V : List ℕ) (M_E : List ℕ),
    ⌜args = [g, o, nb, xp, x.X.length, yp, x.Y.length, tx, x.lo, x.hi, zp,
        xqOut, yqOut, lensOut, mvOut, meOut, ws] ∧ ret = 0 ∧
      SubstripExtractPost x M_V M_E⌝ *
      Assn.list g x.S.graph.encode * Assn.adj o nb n (incNbrList x.S.graph) *
      Assn.list xp x.X * Assn.list yp x.Y * Assn.list tx x.P.encode * Assn.list zp x.M_Z *
      Assn.list xqOut XQ * Assn.block (xqOut + XQ.length) (x.sLen - XQ.length) *
      Assn.list yqOut YQ * Assn.block (yqOut + YQ.length) (x.sLen - YQ.length) *
      (lensOut ↦ XQ.length) * (lensOut + 1 ↦ YQ.length) *
      Assn.list mvOut M_V * Assn.list meOut M_E *
      Assn.block ws (stripExtractSpace n m)

private structure BoxSsProcs (w : ℕ) (prog : Program)
    (fillP markSliceP extBankP unionP compOffP markBankP vertMaskP edgeMaskP : ℕ) : Prop where
  hfill : Meets w prog fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)
  hmark : Meets w prog markSliceP ((flatMarkTxSliceSpec w).withCost fun x _ => 460 * x.1.encode.length + 1000)
  hext : Meets w prog extBankP ((flatExtractBankSliceSpec w).withCost fun x _ => 110 * x.1.length + 120)
  hunion : Meets w prog unionP ((flatUnionMaskSpec w).withCost fun x _ => 60 * x.1.length + 40)
  hco : Meets w prog compOffP ((compOffSpec w).withCost fun x _ => 260 * x.1.n + 150 * x.1.m + 130)
  hmb : Meets w prog markBankP ((stripMarkHitBankCompsSpec w).withCost fun x _ => 70 * x.1.length + 40)
  hvm : Meets w prog vertMaskP ((flatBuildStripVertMaskSpec w).withCost fun x _ => 80 * x.1.length + 50)
  hem : Meets w prog edgeMaskP ((flatBuildStripEdgeMaskSpec w).withCost fun x _ => 100 * x.1.m + 60)

private lemma ss_ws_split (ws n m : ℕ) :
    Assn.free ws (stripExtractSpace n m) =
      Assn.free ws n *
      Assn.free (ws + n) m *
      Assn.free (ws + n + m) n *
      Assn.free (ws + n + m + n) n *
      Assn.free (ws + n + m + n + n) 4 *
      Assn.free (ws + n + m + n + n + 4) 4 *
      Assn.free (ws + n + m + n + n + 4 + 4) (4 * n + m + m + 2) *
      Assn.free (ws + n + m + n + n + 4 + 4 + (4 * n + m + m + 2)) n := by
  have hsp : stripExtractSpace n m =
      n + m + n + n + 4 + 4 + (4 * n + m + m + 2) + n := by
    simp only [stripExtractSpace]; wr_omega
  rw [hsp, ss_free_split, ss_free_split, ss_free_split, ss_free_split,
      ss_free_split, ss_free_split, ss_free_split]
  simp only [← Nat.add_assoc]

private lemma ss_ws_collapse (ws n m numComp : ℕ) (hnum : numComp ≤ n)
    {mTxV mTxE mBd mXoff L_comp hitBank : List ℕ} {N_comp : ℕ → List ℕ}
    (h1 : mTxV.length = n) (h2 : mTxE.length = m) (h3 : mBd.length = n) (h4 : mXoff.length = n)
    (hL : L_comp.length = n) (hN : start N_comp numComp ≤ m + m) (hHB : hitBank.length = n)
    (v0 v1 v2 v3 : ℕ) :
    let pE := ws + n
    let pBd := pE + m
    let pXoff := pBd + n
    let pE4 := pXoff + n
    let pHdr := pE4 + 4
    let pCO := pHdr + 4
    let pHB := pCO + 4 * n + m + m + 2
    Assn.list ws mTxV * Assn.list pE mTxE * Assn.list pBd mBd * Assn.list pXoff mXoff *
      (pE4 ↦ v0) * (pE4 + 1 ↦ v1) * (pE4 + 2 ↦ v2) * (pE4 + 3 ↦ v3) *
      Assn.block pHdr 4 *
      Assn.list pCO L_comp * Assn.adj (pCO + n) (pCO + n + n + 1) numComp N_comp *
      Assn.block (pCO + n + (numComp + 1)) (n - numComp) *
      Assn.block (pCO + n + n + 1 + start N_comp numComp) (m + m - start N_comp numComp) *
      Assn.block (pCO + n + n + 1 + (m + m)) (n + n + 1) *
      Assn.list pHB hitBank ≤
      Assn.block ws (stripExtractSpace n m) := by
  dsimp only
  wr_set pE := ws + n
  wr_set pBd := pE + m
  wr_set pXoff := pBd + n
  wr_set pE4 := pXoff + n
  wr_set pHdr := pE4 + 4
  wr_set pCO := pHdr + 4
  wr_set pHB := pCO + 4 * n + m + m + 2
  have he4 : (pE4 ↦ v0) * (pE4 + 1 ↦ v1) * (pE4 + 2 ↦ v2) * (pE4 + 3 ↦ v3) ≤ Assn.block pE4 4 := by
    calc _ ≤ Assn.block pE4 1 * Assn.block (pE4 + 1) 1 * Assn.block (pE4 + 2) 1 * Assn.block (pE4 + 3) 1 :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
            (ss_pt_le_block _ _) (ss_pt_le_block _ _)) (ss_pt_le_block _ _)) (ss_pt_le_block _ _)
      _ = Assn.block pE4 4 := by
          rw [ss_block_merge rfl, ss_block_merge (by wr_omega), ss_block_merge (by wr_omega)]
  have hco : Assn.list pCO L_comp * Assn.adj (pCO + n) (pCO + n + n + 1) numComp N_comp *
      Assn.block (pCO + n + (numComp + 1)) (n - numComp) *
      Assn.block (pCO + n + n + 1 + start N_comp numComp) (m + m - start N_comp numComp) *
      Assn.block (pCO + n + n + 1 + (m + m)) (n + n + 1) ≤
      Assn.block pCO (4 * n + m + m + 2) := by
    rw [Assn.adj]
    have hbO : Assn.list (pCO + n) (offsets numComp N_comp) ≤ Assn.block (pCO + n) (numComp + 1) :=
      Assn.list_le_block (length_offsets numComp N_comp)
    have hbT : Assn.list (pCO + n + n + 1) (targets numComp N_comp) ≤
        Assn.block (pCO + n + n + 1) (start N_comp numComp) :=
      Assn.list_le_block (length_targets numComp N_comp)
    have hre : Assn.list pCO L_comp *
        (Assn.list (pCO + n) (offsets numComp N_comp) * Assn.list (pCO + n + n + 1) (targets numComp N_comp)) *
        Assn.block (pCO + n + (numComp + 1)) (n - numComp) *
        Assn.block (pCO + n + n + 1 + start N_comp numComp) (m + m - start N_comp numComp) *
        Assn.block (pCO + n + n + 1 + (m + m)) (n + n + 1) =
        Assn.list pCO L_comp *
        (Assn.list (pCO + n) (offsets numComp N_comp) * Assn.block (pCO + n + (numComp + 1)) (n - numComp)) *
        (Assn.list (pCO + n + n + 1) (targets numComp N_comp) *
          Assn.block (pCO + n + n + 1 + start N_comp numComp) (m + m - start N_comp numComp)) *
        Assn.block (pCO + n + n + 1 + (m + m)) (n + n + 1) := by ac_rfl
    rw [hre]
    calc _ ≤ Assn.block pCO n *
          (Assn.block (pCO + n) (numComp + 1) * Assn.block (pCO + n + (numComp + 1)) (n - numComp)) *
          (Assn.block (pCO + n + n + 1) (start N_comp numComp) *
            Assn.block (pCO + n + n + 1 + start N_comp numComp) (m + m - start N_comp numComp)) *
          Assn.block (pCO + n + n + 1 + (m + m)) (n + n + 1) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.list_le_block hL) (Assn.mul_le_mul_of_le hbO le_rfl))
          (Assn.mul_le_mul_of_le hbT le_rfl)) le_rfl
      _ = Assn.block pCO (4 * n + m + m + 2) := by
        rw [ss_block_merge rfl, ss_block_merge rfl,
            ss_block_merge (by wr_omega), ss_block_merge (by wr_omega), ss_block_merge (by wr_omega)]
        congr 1; wr_omega
  have hre : Assn.list ws mTxV * Assn.list pE mTxE * Assn.list pBd mBd * Assn.list pXoff mXoff *
      (pE4 ↦ v0) * (pE4 + 1 ↦ v1) * (pE4 + 2 ↦ v2) * (pE4 + 3 ↦ v3) *
      Assn.block pHdr 4 *
      Assn.list pCO L_comp * Assn.adj (pCO + n) (pCO + n + n + 1) numComp N_comp *
      Assn.block (pCO + n + (numComp + 1)) (n - numComp) *
      Assn.block (pCO + n + n + 1 + start N_comp numComp) (m + m - start N_comp numComp) *
      Assn.block (pCO + n + n + 1 + (m + m)) (n + n + 1) *
      Assn.list pHB hitBank =
      Assn.list ws mTxV * Assn.list pE mTxE * Assn.list pBd mBd * Assn.list pXoff mXoff *
      ((pE4 ↦ v0) * (pE4 + 1 ↦ v1) * (pE4 + 2 ↦ v2) * (pE4 + 3 ↦ v3)) *
      Assn.block pHdr 4 *
      (Assn.list pCO L_comp * Assn.adj (pCO + n) (pCO + n + n + 1) numComp N_comp *
        Assn.block (pCO + n + (numComp + 1)) (n - numComp) *
        Assn.block (pCO + n + n + 1 + start N_comp numComp) (m + m - start N_comp numComp) *
        Assn.block (pCO + n + n + 1 + (m + m)) (n + n + 1)) *
      Assn.list pHB hitBank := by ac_rfl
  rw [hre]
  calc _ ≤ Assn.block ws n * Assn.block pE m * Assn.block pBd n * Assn.block pXoff n *
        Assn.block pE4 4 * Assn.block pHdr 4 * Assn.block pCO (4 * n + m + m + 2) * Assn.block pHB n :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.list_le_block h1) (Assn.list_le_block h2)) (Assn.list_le_block h3))
        (Assn.list_le_block h4)) he4) le_rfl) hco) (Assn.list_le_block hHB)
    _ = Assn.block ws (stripExtractSpace n m) := by
      rw [ss_block_merge rfl,
          ss_block_merge (by dsimp only [pBd, pE]; wr_omega),
          ss_block_merge (by dsimp only [pXoff, pBd, pE]; wr_omega),
          ss_block_merge (by dsimp only [pE4, pXoff, pBd, pE]; wr_omega),
          ss_block_merge (by dsimp only [pHdr, pE4, pXoff, pBd, pE]; wr_omega),
          ss_block_merge (by dsimp only [pCO, pHdr, pE4, pXoff, pBd, pE]; wr_omega),
          ss_block_merge (by dsimp only [pHB, pCO, pHdr, pE4, pXoff, pBd, pE]; wr_omega)]
      exact congrArg (Assn.block ws) (by simp only [stripExtractSpace]; wr_omega)

/-- Pure soundness bridge: from `substrip_compOff_verts_edges`, the masks computed by
`stripExtractSubstrip` satisfy `SubstripExtractPost`. -/
private lemma ss_build_post {x : SubstripExtractInput} (hPre : SubstripExtractPre x)
    {numComp : ℕ} {L_comp : List ℕ} {N_comp : ℕ → List ℕ}
    (hCO : IsCompOff x.S.graph
      (Wram.markSet (flatUnionMask x.S.graph.n
        (flatMarkPathsVerts [x.P.paths.getD x.lo ⟨[], []⟩, x.P.paths.getD (x.hi - 1) ⟨[], []⟩]
          (List.replicate x.S.graph.n 0)) x.M_Z)) numComp L_comp N_comp) :
    let n := x.S.graph.n
    let m := x.S.graph.m
    let Plo := x.P.paths.getD x.lo ⟨[], []⟩
    let Phi := x.P.paths.getD (x.hi - 1) ⟨[], []⟩
    let XQ := subSlice x.X (x.X.idxOf Plo.first) (x.X.idxOf Phi.first)
    let YQ := subSlice x.Y (x.Y.idxOf Phi.last) (x.Y.idxOf Plo.last)
    let mBd := flatMarkPathsVerts [Plo, Phi] (List.replicate n 0)
    let mTxE := flatMarkPathsEdges ((x.P.paths.drop x.lo).take (x.hi - x.lo)) (List.replicate m 0)
    let mXoff := flatUnionMask n mBd x.M_Z
    let hb1 := stripMarkBankPrefix XQ mXoff L_comp (List.replicate n 0) XQ.length
    let hb2 := stripMarkBankPrefix YQ mXoff L_comp hb1 YQ.length
    let M_V := flatStripVertMask n mBd mXoff L_comp hb2
    let M_E := flatStripEdgeMask x.S.graph mTxE M_V mBd
    SubstripExtractPost x M_V M_E := by
  intro n m Plo Phi XQ YQ mBd mTxE mXoff hb1 hb2 M_V M_E
  obtain ⟨hS, hZsites, hMZlen, hMZset, hXnd, hYnd, _, _, hXlt, hYlt,
    hlohi, hhi_le, hPpaths, hPloX, hPhiX, hXord, hPhiY, hPloY, hYord,
    hQnoZ, hQpaths, hPl, hIso⟩ := hPre.holds
  let SZ := deleteVertsSociety x.S x.Z
  let Q_orig : Transaction := ⟨(x.P.paths.drop x.lo).take (x.hi - x.lo)⟩
  let Q := canonicalLiftTx x.S.graph x.Z Q_orig
  have hQlen : Q_orig.paths.length = x.hi - x.lo := by simp [Q_orig]; wr_omega
  have hQ2 : 2 ≤ Q_orig.paths.length := by wr_omega
  have hP0_eq : Q_orig.paths[0]'(by wr_omega) = Plo := by
    simp only [Q_orig, Plo, List.getElem_take, List.getElem_drop, Nat.add_zero]
    exact (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hPn_eq : Q_orig.paths[Q_orig.paths.length - 1]'(by wr_omega) = Phi := by
    simp only [Q_orig, Phi, List.getElem_take, List.getElem_drop]
    have hidx : x.lo + (Q_orig.paths.length - 1) = x.hi - 1 := by wr_omega
    rw [List.getD_eq_getElem _ _ (by wr_omega)]; congr 1
  have hmBd_len : mBd.length = n := by
    rw [flatMarkPathsVerts_length, List.length_replicate]
  have hmBd_iff : ∀ v < n, mBd.getD v 0 ≠ 0 ↔ v ∈ boundaryPathsVerts Q := by
    intro v hv
    dsimp only [mBd]
    rw [flatMarkPathsVerts_getD_ne_zero_iff [Plo, Phi] (List.replicate n 0) (by rw [List.length_replicate]; exact hv)]
    have hrep0 : (List.replicate n 0).getD v 0 = 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]
    simp only [hrep0, ne_eq, not_true_eq_false, false_or, List.mem_cons, List.not_mem_nil, or_false]
    have hhd : Q.paths.head? = some (canonicalLiftPath x.S.graph x.Z Plo) := by
      have hne : Q.paths ≠ [] := List.ne_nil_of_length_pos (by simp [Q, canonicalLiftTx]; wr_omega)
      rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero]
      simp [Q, canonicalLiftTx, hP0_eq]
    have hgl : Q.paths.getLast? = some (canonicalLiftPath x.S.graph x.Z Phi) := by
      have hne : Q.paths ≠ [] := List.ne_nil_of_length_pos (by simp [Q, canonicalLiftTx]; wr_omega)
      rw [List.getLast?_eq_getLast_of_ne_nil hne, List.getLast_eq_getElem]
      simp [Q, canonicalLiftTx, hPn_eq]
    unfold boundaryPathsVerts
    rw [hhd, hgl]
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left', canonicalLiftPath]
    constructor
    · rintro ⟨q, rfl | rfl, hvq⟩
      · exact Or.inl hvq
      · exact Or.inr hvq
    · rintro (h | h)
      · exact ⟨Plo, Or.inl rfl, h⟩
      · exact ⟨Phi, Or.inr rfl, h⟩
  have hmXoff_len : mXoff.length = n := flatUnionMask_length n mBd x.M_Z
  have hmXoff_set : Wram.markSet mXoff = boundaryPathsVerts Q ∪ (x.Z : Set ℕ) := by
    ext v
    simp only [Wram.markSet, Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, hmXoff_len]
    constructor
    · rintro ⟨hv, hnz⟩
      rw [flatUnionMask_getD_ne_zero_iff n mBd x.M_Z hv] at hnz
      rcases hnz with h | h
      · exact Or.inl ((hmBd_iff v hv).mp h)
      · exact Or.inr (Finset.mem_coe.mp (hMZset ▸ ⟨by wr_omega, h⟩))
    · rintro (hvBd | hvZ)
      · have hv_lt : v < n := by
          rcases hvBd with ⟨q, hq, hvq⟩ | ⟨q, hq, hvq⟩
          · rcases List.mem_map.mp (List.mem_of_head? hq) with ⟨q0, hq0, rfl⟩
            exact (hQpaths q0 hq0).2.2.2.1 v hvq
          · rcases List.mem_map.mp (List.mem_of_getLast? hq) with ⟨q0, hq0, rfl⟩
            exact (hQpaths q0 hq0).2.2.2.1 v hvq
        exact ⟨hv_lt, (flatUnionMask_getD_ne_zero_iff n mBd x.M_Z hv_lt).mpr
          (Or.inl ((hmBd_iff v hv_lt).mpr hvBd))⟩
      · have hvM : v ∈ Wram.markSet x.M_Z := hMZset.symm ▸ hvZ
        have hv_lt : v < n := by change v < x.S.graph.n; rw [← hMZlen]; exact hvM.1
        exact ⟨hv_lt, (flatUnionMask_getD_ne_zero_iff n mBd x.M_Z hv_lt).mpr (Or.inr hvM.2)⟩
  have hCO' : IsCompOff x.S.graph (boundaryPathsVerts Q ∪ (x.Z : Set ℕ)) numComp L_comp N_comp := by
    rwa [← hmXoff_set]
  obtain ⟨hV_iff, hE_iff⟩ := substrip_compOff_verts_edges hS hZsites hQ2 hQnoZ hQpaths hPl hIso hCO'
  have hLlen : L_comp.length = n := hCO'.1
  have hnum_le : numComp ≤ n := hCO'.2.1
  have hXQ_lt : ∀ s ∈ XQ, s < n := fun s hs => hXlt s ((subSlice_sublist x.X _ _).subset hs)
  have hYQ_lt : ∀ s ∈ YQ, s < n := fun s hs => hYlt s ((subSlice_sublist x.Y _ _).subset hs)
  have hL_lt_n : ∀ s < n, mXoff.getD s 0 = 0 → L_comp.getD s 0 < n := fun s hs h0 => by
    have hnot : s ∉ Wram.markSet mXoff := fun hm => hm.2 h0
    have h1 := hCO.2.2.2.1 s hs hnot
    wr_omega
  have hhb1_len : hb1.length = n := by rw [stripMarkBankPrefix_length, List.length_replicate]
  have hhb2_len : hb2.length = n := by rw [stripMarkBankPrefix_length, hhb1_len]
  have hhb1_iff : ∀ c < n, hb1.getD c 0 ≠ 0 ↔
      ∃ s ∈ XQ, mXoff.getD s 0 = 0 ∧ L_comp.getD s 0 = c := by
    intro c hc
    rw [stripMarkBankPrefix_getD_ne_zero_iff XQ mXoff L_comp (List.replicate n 0) le_rfl
      (by simp [hc]) (fun i hi h0 => by
        rw [List.length_replicate]
        exact hL_lt_n _ (hXQ_lt _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)) h0)]
    have hrep0 : (List.replicate n 0).getD c 0 = 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [hc]), List.getElem_replicate]
    simp only [hrep0, ne_eq, not_true_eq_false, false_or]
    constructor
    · rintro ⟨i, hi, hm, hl⟩
      rw [List.getD_eq_getElem _ _ hi] at hm hl
      exact ⟨XQ[i]'hi, List.getElem_mem hi, hm, hl⟩
    · rintro ⟨s, hs, hm, hl⟩
      rcases List.mem_iff_getElem.mp hs with ⟨i, hi, rfl⟩
      exact ⟨i, hi, by rwa [List.getD_eq_getElem _ _ hi], by rwa [List.getD_eq_getElem _ _ hi]⟩
  have hhb2_iff : ∀ c < n, hb2.getD c 0 ≠ 0 ↔
      ∃ s, (s ∈ XQ ∨ s ∈ YQ) ∧ s ∉ boundaryPathsVerts Q ∧ L_comp.getD s 0 = c := by
    intro c hc
    rw [stripMarkBankPrefix_getD_ne_zero_iff YQ mXoff L_comp hb1 le_rfl
      (by wr_omega) (fun i hi h0 => by
        rw [hhb1_len]
        exact hL_lt_n _ (hYQ_lt _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)) h0),
      hhb1_iff c hc]
    have hs_noZ : ∀ s, (s ∈ XQ ∨ s ∈ YQ) → s ∉ x.Z := fun s hs hz => by
      rcases hs with h | h
      · exact hZsites s hz (isSegmentList_subset hPl.2.2.1 s h)
      · exact hZsites s hz (isSegmentList_subset hPl.2.2.2.1 s h)
    have hmx_iff : ∀ s, (s ∈ XQ ∨ s ∈ YQ) → (mXoff.getD s 0 = 0 ↔ s ∉ boundaryPathsVerts Q) := fun s hs => by
      have hslt : s < n := hs.elim (hXQ_lt s) (hYQ_lt s)
      constructor
      · intro h0 hBd
        have hm : s ∈ Wram.markSet mXoff := hmXoff_set.symm ▸ Or.inl hBd
        exact hm.2 h0
      · intro hnotBd
        by_contra hnz
        have hm : s ∈ boundaryPathsVerts Q ∪ (x.Z : Set ℕ) := hmXoff_set ▸ ⟨hmXoff_len.symm ▸ hslt, hnz⟩
        rcases hm with h | h
        · exact hnotBd h
        · exact hs_noZ s hs h
    constructor
    · rintro (⟨s, hs, hm, hl⟩ | ⟨i, hi, hm, hl⟩)
      · exact ⟨s, Or.inl hs, (hmx_iff s (Or.inl hs)).mp hm, hl⟩
      · rw [List.getD_eq_getElem _ _ hi] at hm hl
        exact ⟨YQ[i]'hi, Or.inr (List.getElem_mem hi),
          (hmx_iff _ (Or.inr (List.getElem_mem hi))).mp hm, hl⟩
    · rintro ⟨s, hs | hs, hnotBd, hl⟩
      · exact Or.inl ⟨s, hs, (hmx_iff s (Or.inl hs)).mpr hnotBd, hl⟩
      · rcases List.mem_iff_getElem.mp hs with ⟨i, hi, rfl⟩
        exact Or.inr ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi]; exact (hmx_iff _ (Or.inr (List.getElem_mem hi))).mpr hnotBd,
          by rwa [List.getD_eq_getElem _ _ hi]⟩
  have hMV_len : M_V.length = n := flatStripVertMask_length n mBd mXoff L_comp hb2
  have hME_len : M_E.length = m := flatStripEdgeMask_length x.S.graph mTxE M_V mBd
  have hMV_iff : ∀ v < n, M_V.getD v 0 ≠ 0 ↔ v ∈ (stripSubgraph SZ Q XQ YQ).verts := by
    intro v hv
    dsimp only [M_V]
    rw [flatStripVertMask_getD_ne_zero_iff n mBd mXoff L_comp hb2 hv, hV_iff v]
    have hv' : v < x.S.graph.n := hv
    simp only [hv', true_and, hmBd_iff v hv]
    constructor
    · rintro (h | ⟨hx0, hhb⟩)
      · exact Or.inl h
      · have hnot : v ∉ boundaryPathsVerts Q ∪ (x.Z : Set ℕ) := fun hm =>
          (hmXoff_set.symm ▸ hm).2 hx0
        have hLlt : L_comp.getD v 0 < n := hL_lt_n v hv hx0
        exact Or.inr ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h), (hhb2_iff _ hLlt).mp hhb⟩
    · rintro (h | ⟨hnotBd, hnotZ, hs⟩)
      · exact Or.inl h
      · have hx0 : mXoff.getD v 0 = 0 := by
          by_contra hnz
          have hm : v ∈ boundaryPathsVerts Q ∪ (x.Z : Set ℕ) := hmXoff_set ▸ ⟨hmXoff_len.symm ▸ hv, hnz⟩
          rcases hm with h | h <;> [exact hnotBd h; exact hnotZ h]
        have hLlt : L_comp.getD v 0 < n := hL_lt_n v hv hx0
        exact Or.inr ⟨hx0, (hhb2_iff _ hLlt).mpr hs⟩
  have hmTxE_iff : ∀ e < m, mTxE.getD e 0 ≠ 0 ↔ ∃ q ∈ Q_orig.paths, e ∈ q.edges := by
    intro e he
    dsimp only [mTxE]
    rw [flatMarkPathsEdges_getD_ne_zero_iff Q_orig.paths (List.replicate m 0) (by rw [List.length_replicate]; exact he)]
    have hrep0 : (List.replicate m 0).getD e 0 = 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [he]), List.getElem_replicate]
    simp only [hrep0, ne_eq, not_true_eq_false, false_or]
  have hME_iff : ∀ e < m, M_E.getD e 0 ≠ 0 ↔
      ∃ (_ : edgeMissesZ x.S.graph x.Z e = true),
        delEdgeNewId x.S.graph x.Z e ∈ (stripSubgraph SZ Q XQ YQ).edges := by
    intro e he
    have he' : e < x.S.graph.m := he
    dsimp only [M_E]
    rw [flatStripEdgeMask_getD_ne_zero_iff x.S.graph mTxE M_V mBd he']
    have hE_e : (e ∈ (Q_orig.paths[0]'(by wr_omega)).edges ∨
          e ∈ (Q_orig.paths[Q_orig.paths.length - 1]'(by wr_omega)).edges ∨
          ((x.S.graph.edges.getD e (0, 0)).1 ∈ (stripSubgraph SZ Q XQ YQ).verts ∧
           (x.S.graph.edges.getD e (0, 0)).2 ∈ (stripSubgraph SZ Q XQ YQ).verts ∧
           ((x.S.graph.edges.getD e (0, 0)).1 ∉ boundaryPathsVerts Q ∨
            (x.S.graph.edges.getD e (0, 0)).2 ∉ boundaryPathsVerts Q))) ↔
        ∃ (_ : edgeMissesZ x.S.graph x.Z e = true),
          delEdgeNewId x.S.graph x.Z e ∈ (stripSubgraph SZ Q XQ YQ).edges := by
      have h := hE_iff e
      exact ⟨fun hx => let ⟨_, hm, hd⟩ := h.mp ⟨he', hx⟩; ⟨hm, hd⟩,
             fun ⟨hm, hd⟩ => (h.mpr ⟨he', hm, hd⟩).2⟩
    rw [← hE_e]
    have hlt_e := hS.1 (x.S.graph.edges.getD e (0, 0))
      (by rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he)
    have hMV1 := hMV_iff _ hlt_e.1
    have hMV2 := hMV_iff _ hlt_e.2
    have hBd1 := hmBd_iff _ hlt_e.1
    have hBd2 := hmBd_iff _ hlt_e.2
    rw [hmTxE_iff e he]
    constructor
    · rintro (⟨q, hq, heq⟩ | ⟨h1, h2, h3⟩)
      · rcases List.mem_iff_getElem.mp hq with ⟨idx, hidx, rfl⟩
        by_cases h0 : idx = 0
        · subst h0; exact Or.inl heq
        · by_cases hl : idx = Q_orig.paths.length - 1
          · subst hl; exact Or.inr (Or.inl heq)
          · right; right
            have hqi_path := hQpaths _ (List.getElem_mem hidx)
            rcases List.mem_iff_getElem.mp heq with ⟨k, hk, rfl⟩
            have hjo := (hqi_path.2.2.2.2 ⟨k, hk⟩).2.2
            have hv1 : (Q_orig.paths[idx]'hidx).verts.getD k 0 ∈ (Q_orig.paths[idx]'hidx).verts := by
              have hkl : k < (Q_orig.paths[idx]'hidx).verts.length := by have := hqi_path.2.2.1; wr_omega
              rw [List.getD_eq_getElem _ _ hkl]; exact List.getElem_mem hkl
            have hv2 : (Q_orig.paths[idx]'hidx).verts.getD (k + 1) 0 ∈ (Q_orig.paths[idx]'hidx).verts := by
              have hkl : k + 1 < (Q_orig.paths[idx]'hidx).verts.length := by have := hqi_path.2.2.1; wr_omega
              rw [List.getD_eq_getElem _ _ hkl]; exact List.getElem_mem hkl
            have hpair_eq : x.S.graph.edges.getD ((Q_orig.paths[idx]'hidx).edges[k]'hk) (0, 0) =
                x.S.graph.edge ⟨(Q_orig.paths[idx]'hidx).edges[k]'hk, he⟩ :=
              List.getD_eq_getElem _ _ he
            have hends_in_q : (x.S.graph.edges.getD ((Q_orig.paths[idx]'hidx).edges[k]'hk) (0, 0)).1 ∈
                  (Q_orig.paths[idx]'hidx).verts ∧
                (x.S.graph.edges.getD ((Q_orig.paths[idx]'hidx).edges[k]'hk) (0, 0)).2 ∈
                  (Q_orig.paths[idx]'hidx).verts := by
              rw [hpair_eq]
              rcases hjo with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> [exact ⟨ha.symm ▸ hv1, hb.symm ▸ hv2⟩; exact ⟨ha.symm ▸ hv2, hb.symm ▸ hv1⟩]
            have hq_mem_Q : canonicalLiftPath x.S.graph x.Z (Q_orig.paths[idx]'hidx) ∈ Q.paths :=
              List.mem_map.mpr ⟨_, List.getElem_mem hidx, rfl⟩
            have hq_in_Vst : ∀ v ∈ (Q_orig.paths[idx]'hidx).verts, v ∈ (stripSubgraph SZ Q XQ YQ).verts := fun v hv =>
              Or.inl (Or.inl ⟨_, hq_mem_Q, hv⟩)
            have hq_not_Bd : ∀ v ∈ (Q_orig.paths[idx]'hidx).verts, v ∉ boundaryPathsVerts Q := by
              intro v hv hvBd
              have hQlen' : Q.paths.length = Q_orig.paths.length := by simp [Q, canonicalLiftTx]
              have hidx' : idx < Q.paths.length := hQlen'.symm ▸ hidx
              have h0' : 0 < Q.paths.length := by wr_omega
              have hl' : Q.paths.length - 1 < Q.paths.length := by wr_omega
              have hvQ : v ∈ (Q.paths[idx]'hidx').verts := by
                have heq : (Q.paths[idx]'hidx').verts = (Q_orig.paths[idx]'hidx).verts := by
                  simp only [Q, canonicalLiftTx, canonicalLiftPath, List.getElem_map]
                exact heq ▸ hv
              rcases hvBd with ⟨q0, hq0, hv0⟩ | ⟨qn, hqn, hvn⟩
              · have hneQ : Q.paths ≠ [] := List.ne_nil_of_length_pos h0'
                have hq0_eq : q0 = Q.paths[0]'h0' := Option.some.inj (by rw [← hq0, List.head?_eq_some_head hneQ, List.head_eq_getElem_zero])
                have hdisj := hPl.1.2.1 ⟨idx, hidx'⟩ ⟨0, h0'⟩ (fun h => h0 (congrArg Fin.val h)) v
                exact hdisj hvQ (hq0_eq ▸ hv0)
              · have hneQ : Q.paths ≠ [] := List.ne_nil_of_length_pos h0'
                have hqn_eq : qn = Q.paths[Q.paths.length - 1]'hl' := Option.some.inj (by rw [← hqn, List.getLast?_eq_getLast_of_ne_nil hneQ, List.getLast_eq_getElem])
                have hdisj := hPl.1.2.1 ⟨idx, hidx'⟩ ⟨Q.paths.length - 1, hl'⟩
                  (fun h => hl (by have hval : idx = Q.paths.length - 1 := congrArg Fin.val h; wr_omega)) v
                exact hdisj hvQ (hqn_eq ▸ hvn)
            exact ⟨hq_in_Vst _ hends_in_q.1, hq_in_Vst _ hends_in_q.2, Or.inl (hq_not_Bd _ hends_in_q.1)⟩
      · exact Or.inr (Or.inr ⟨hMV1.mp h1, hMV2.mp h2,
          h3.elim (fun h => Or.inl (fun hb => (hBd1.mpr hb) h))
                  (fun h => Or.inr (fun hb => (hBd2.mpr hb) h))⟩)
    · rintro (he0 | hen | ⟨h1, h2, h3⟩)
      · exact Or.inl ⟨Q_orig.paths[0]'(by wr_omega), List.getElem_mem _, he0⟩
      · exact Or.inl ⟨Q_orig.paths[Q_orig.paths.length - 1]'(by wr_omega), List.getElem_mem _, hen⟩
      · exact Or.inr ⟨hMV1.mpr h1, hMV2.mpr h2,
          h3.elim (fun h => Or.inl (by by_contra hnz; exact h (hBd1.mp hnz)))
                  (fun h => Or.inr (by by_contra hnz; exact h (hBd2.mp hnz)))⟩
  have hclosed : ∀ e < m, M_E.getD e 0 ≠ 0 →
      M_V.getD (x.S.graph.edges.getD e (0, 0)).1 0 ≠ 0 ∧
      M_V.getD (x.S.graph.edges.getD e (0, 0)).2 0 ≠ 0 := by
    intro e he hnz
    obtain ⟨hmiss, hedg⟩ := (hME_iff e he).mp hnz
    have hlt_e := hS.1 (x.S.graph.edges.getD e (0, 0))
      (by rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he)
    have hSZ_sub := stripSubgraph_isSubgraphOf (deleteVertsSociety_isValid hS x.Z) hPl
    have he_lt_sz : delEdgeNewId x.S.graph x.Z e < SZ.graph.m := delEdgeNewId_lt he hmiss
    have hends := (hSZ_sub.2 (delEdgeNewId x.S.graph x.Z e) hedg).2
    have hedge_eq : SZ.graph.edge ⟨delEdgeNewId x.S.graph x.Z e, he_lt_sz⟩ = x.S.graph.edges.getD e (0, 0) := by
      rw [List.getD_eq_getElem _ _ he]
      exact deleteVertsGraph_edge_delEdgeNewId he hmiss
    have hends' : (SZ.graph.edge ⟨delEdgeNewId x.S.graph x.Z e, he_lt_sz⟩).1 ∈ (stripSubgraph SZ Q XQ YQ).verts ∧
        (SZ.graph.edge ⟨delEdgeNewId x.S.graph x.Z e, he_lt_sz⟩).2 ∈ (stripSubgraph SZ Q XQ YQ).verts := hends
    rw [hedge_eq] at hends'
    exact ⟨(hMV_iff _ hlt_e.1).mpr hends'.1, (hMV_iff _ hlt_e.2).mpr hends'.2⟩
  have hXY_in : ∀ v ∈ XQ ++ YQ, v < n ∧ M_V.getD v 0 ≠ 0 := by
    intro v hv
    rcases List.mem_append.mp hv with hvX | hvY
    · have hvlt := hXQ_lt v hvX
      exact ⟨hvlt, (hMV_iff v hvlt).mpr (Or.inl (Or.inr (Or.inl hvX)))⟩
    · have hvlt := hYQ_lt v hvY
      exact ⟨hvlt, (hMV_iff v hvlt).mpr (Or.inl (Or.inr (Or.inr hvY)))⟩
  exact ⟨⟨hMV_len, hME_len, hMV_iff, hME_iff, hclosed, hXY_in⟩⟩

set_option maxHeartbeats 1600000 in
theorem stripExtractSubstrip_meets {w : ℕ} {prog : Program}
    {f fillP markSliceP extBankP unionP compOffP markBankP vertMaskP edgeMaskP : ℕ}
    (hp : prog.procs[f]? = some (stripExtractSubstrip fillP markSliceP extBankP unionP
      compOffP markBankP vertMaskP edgeMaskP))
    (hfill : Meets w prog fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hmark : Meets w prog markSliceP ((flatMarkTxSliceSpec w).withCost fun x _ => 460 * x.1.encode.length + 1000))
    (hext : Meets w prog extBankP ((flatExtractBankSliceSpec w).withCost fun x _ => 110 * x.1.length + 120))
    (hunion : Meets w prog unionP ((flatUnionMaskSpec w).withCost fun x _ => 60 * x.1.length + 40))
    (hco : Meets w prog compOffP ((compOffSpec w).withCost fun x _ => 260 * x.1.n + 150 * x.1.m + 130))
    (hmb : Meets w prog markBankP ((stripMarkHitBankCompsSpec w).withCost fun x _ => 70 * x.1.length + 40))
    (hvm : Meets w prog vertMaskP ((flatBuildStripVertMaskSpec w).withCost fun x _ => 80 * x.1.length + 50))
    (hem : Meets w prog edgeMaskP ((flatBuildStripEdgeMaskSpec w).withCost fun x _ => 100 * x.1.m + 60)) :
    Meets w prog f ((stripExtractSubstripSpec w).withCost fun x _ =>
      stripExtractCost x.S.graph.n x.S.graph.m x.sLen x.P.encode.length) := by
  have hbox : BoxSsProcs w prog fillP markSliceP extBankP unionP compOffP markBankP vertMaskP edgeMaskP :=
    ⟨hfill, hmark, hext, hunion, hco, hmb, hvm, hem⟩
  clear hfill hmark hext hunion hco hmb hvm hem
  sep_enter ⟨S, Z, X, Y, P, lo, hi, M_Z, sLen⟩ with hPre hFit
  obtain ⟨hgfit, hofit, hnbfit, hxpfit, hypfit, htxfit, hzpfit, hxqfit, hyqfit, hlensfit,
    hmvfit, hmefit, hwsfit, hw⟩ := hFit.holds
  let n := S.graph.n
  let m := S.graph.m
  let Plo := P.paths.getD lo ⟨[], []⟩
  let Phi := P.paths.getD (hi - 1) ⟨[], []⟩
  let XQ := subSlice X (X.idxOf Plo.first) (X.idxOf Phi.first)
  let YQ := subSlice Y (Y.idxOf Phi.last) (Y.idxOf Plo.last)
  have hGval : S.graph.IsValid := hPre.holds.1.1
  have hMZlen : M_Z.length = n := hPre.holds.2.2.1
  have hXnd : X.Nodup := hPre.holds.2.2.2.2.1
  have hYnd : Y.Nodup := hPre.holds.2.2.2.2.2.1
  have hXle : X.length ≤ sLen := hPre.holds.2.2.2.2.2.2.1
  have hYle : Y.length ≤ sLen := hPre.holds.2.2.2.2.2.2.2.1
  have hXlt : ∀ v ∈ X, v < n := hPre.holds.2.2.2.2.2.2.2.2.1
  have hYlt : ∀ v ∈ Y, v < n := hPre.holds.2.2.2.2.2.2.2.2.2.1
  have hlohi : lo + 1 < hi := hPre.holds.2.2.2.2.2.2.2.2.2.2.1
  have hhi_le : hi ≤ P.paths.length := hPre.holds.2.2.2.2.2.2.2.2.2.2.2.1
  have hPpaths : ∀ q ∈ P.paths, q.verts ≠ [] ∧ (∀ v ∈ q.verts, v < n) ∧ (∀ e ∈ q.edges, e < m) :=
    hPre.holds.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPloX : Plo.first ∈ X := hPre.holds.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPhiX : Phi.first ∈ X := hPre.holds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hXord : X.idxOf Plo.first ≤ X.idxOf Phi.first := hPre.holds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPhiY : Phi.last ∈ Y := hPre.holds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPloY : Plo.last ∈ Y := hPre.holds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hYord : Y.idxOf Phi.last ≤ Y.idxOf Plo.last := hPre.holds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hGenc_len : S.graph.encode.length = 2 + (m + m) := ss_graph_encode_len S.graph
  have hG0 : S.graph.encode[0]'(by wr_omega) = n := rfl
  have hG1 : S.graph.encode[1]'(by wr_omega) = m := rfl
  have hwsfit' : ws + (8 * n + 3 * m + 10) < 2 ^ w := by simpa [stripExtractSpace, n, m] using hwsfit
  -- Unpack output blocks and workspace
  sep_apply (show Assn.block xqOut sLen = ⨆ oldXQ : List ℕ, ⌜oldXQ.length = sLen⌝ * Assn.list xqOut oldXQ from rfl)
  sep_apply (show Assn.block yqOut sLen = ⨆ oldYQ : List ℕ, ⌜oldYQ.length = sLen⌝ * Assn.list yqOut oldYQ from rfl)
  sep_apply (show Assn.block mvOut n = ⨆ oldMV : List ℕ, ⌜oldMV.length = n⌝ * Assn.list mvOut oldMV from rfl)
  sep_apply (show Assn.block meOut m = ⨆ oldME : List ℕ, ⌜oldME.length = m⌝ * Assn.list meOut oldME from rfl)
  sep_apply (show Assn.block ws (stripExtractSpace n m) =
      ⨆ oldWs : List ℕ, ⌜oldWs.length = stripExtractSpace n m⌝ * Assn.list ws oldWs from rfl)
  sep_apply ss_block_two_eq lensOut
  -- Read `n, m`, compute `sp`, zero `ws`
  sep_step; rw [hG0] at hn_1; subst hn_1
  sep_step; rw [hG1] at hm_1; subst hm_1
  sep_step -- sp := 8 * n + 3 * m + 10
  have hfill := hbox.hfill
  sep_step from (oldWs, 0) -- fillP(ws, sp, 0)
  clear hfill
  have hws_free : Assn.list ws (List.replicate (stripExtractSpace n m) 0) =
      Assn.free ws (stripExtractSpace n m) := rfl
  sep_apply hws_free
  -- Compute pointers and split `ws`
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply ss_ws_split ws n m
  have he4_blk : Assn.free (ws + n + m + n + n) 4 ≤ Assn.block (ws + n + m + n + n) 4 := ss_free_le_block _ _
  have hhdr_blk : Assn.free (ws + n + m + n + n + 4) 4 ≤ Assn.block (ws + n + m + n + n + 4) 4 := ss_free_le_block _ _
  sep_apply he4_blk
  sep_apply hhdr_blk
  -- 1. `markSliceP`
  have hmark := hbox.hmark
  have h_bd_eq : ws + n + m = mBd := by wr_omega
  have h_e4_eq : mBd + n + n = e4 := by wr_omega
  have h_pCO_eq : e4 + 4 + 4 = pCO := by wr_omega
  have h_hb_eq : pCO + (4 * n + m + m + 2) = hitBank := by wr_omega
  rw [h_bd_eq, h_e4_eq, h_pCO_eq, h_hb_eq]
  sep_apply (show Assn.free ws n = Assn.list ws (List.replicate n 0) from rfl)
  sep_apply (show Assn.free (ws + n) m = Assn.list (ws + n) (List.replicate m 0) from rfl)
  sep_apply (show Assn.free mBd n = Assn.list mBd (List.replicate n 0) from rfl)
  sep_apply (show Assn.free (mBd + n) n = Assn.list (mBd + n) (List.replicate n 0) from rfl)
  sep_apply (show Assn.free hitBank n = Assn.list hitBank (List.replicate n 0) from rfl)
  sep_step from (P, lo, hi, List.replicate n 0, List.replicate m 0, List.replicate n 0)
  clear hmark
  wr_set mTxV_L := flatMarkPathsVerts ((P.paths.drop lo).take (hi - lo)) (List.replicate n 0)
  wr_set mTxE_L := flatMarkPathsEdges ((P.paths.drop lo).take (hi - lo)) (List.replicate m 0)
  wr_set mBd_L := flatMarkPathsVerts [Plo, Phi] (List.replicate n 0)
  have hmTxV_len : mTxV_L.length = n := by rw [flatMarkPathsVerts_length, List.length_replicate]
  have hmTxE_len : mTxE_L.length = m := by rw [flatMarkPathsEdges_length, List.length_replicate]
  have hmBd_len : mBd_L.length = n := by rw [flatMarkPathsVerts_length, List.length_replicate]
  -- 2. Read endpoints and extract `XQ`, `YQ`
  sep_step; sep_step; sep_step; sep_step
  have hext := hbox.hext
  sep_step from (X, Plo.first, Phi.first, oldXQ)
  sep_step from (Y, Phi.last, Plo.last, oldYQ)
  clear hext
  have hXQ_le_X : XQ.length ≤ X.length := (subSlice_sublist X _ _).length_le
  have hYQ_le_Y : YQ.length ≤ Y.length := (subSlice_sublist Y _ _).length_le
  sep_step -- mem[lensOut] := xqLen
  sep_step -- mem[lensOut + 1] := yqLen
  -- 3. `unionP(mBd, zp, mXoff, n)`
  have hunion := hbox.hunion
  sep_step from (mBd_L, M_Z, List.replicate n 0)
  clear hunion
  wr_set mXoff_L := flatUnionMask n mBd_L M_Z
  have hmXoff_eq : flatUnionMask mBd_L.length mBd_L M_Z = mXoff_L := by rw [hmBd_len]
  rw [hmXoff_eq]
  have hmXoff_len : mXoff_L.length = n := flatUnionMask_length n mBd_L M_Z
  -- 4. `compOffP(o, nb, n, mXoff, pCO)`
  sep_apply (show Assn.free pCO (4 * n + m + m + 2) = Assn.free pCO (4 * n + 2 * m + 2 + 0) by
    congr 1; dsimp only [n, m]; wr_omega)
  have hco := hbox.hco
  unfold compOffSpec compOffAssn Assn.tank at hco
  sep_step from (S.graph, mXoff_L, 0) with hCO hstCO
  clear hco
  have hLlen : L.length = n := hCO.1
  have hnum_le : numComp ≤ n := hCO.2.1
  have htank0 : Assn.free (pCO + (4 * n + 2 * m + 2)) 0 = 1 := by simp [Assn.free]
  sep_apply htank0
  -- Split `XQ ++ oldXQ.drop XQ.length` and `YQ ++ oldYQ.drop YQ.length`
  have hxq_sp : Assn.list xqOut (XQ ++ oldXQ.drop XQ.length) =
      Assn.list xqOut XQ * Assn.list (xqOut + XQ.length) (oldXQ.drop XQ.length) := Assn.list_append _ _ _
  have hyq_sp : Assn.list yqOut (YQ ++ oldYQ.drop YQ.length) =
      Assn.list yqOut YQ * Assn.list (yqOut + YQ.length) (oldYQ.drop YQ.length) := Assn.list_append _ _ _
  sep_apply hxq_sp
  sep_apply hyq_sp
  -- 5. `markBankP` on `XQ` and `YQ`
  have hL_lt_n : ∀ s < n, mXoff_L.getD s 0 = 0 → L.getD s 0 < n := fun s hs h0 => by
    have hnot : s ∉ Wram.markSet mXoff_L := fun hm => hm.2 h0
    have h1 := hCO.2.2.2.1 s hs hnot
    wr_omega
  have hXQ_lt : ∀ s ∈ XQ, s < n := fun s hs => hXlt s ((subSlice_sublist X _ _).subset hs)
  have hYQ_lt : ∀ s ∈ YQ, s < n := fun s hs => hYlt s ((subSlice_sublist Y _ _).subset hs)
  have hXQ_L : ∀ s ∈ XQ, mXoff_L.getD s 0 = 0 → L.getD s 0 < n := fun s hs => hL_lt_n s (hXQ_lt s hs)
  have hYQ_L : ∀ s ∈ YQ, mXoff_L.getD s 0 = 0 → L.getD s 0 < n := fun s hs => hL_lt_n s (hYQ_lt s hs)
  have hmb := hbox.hmb
  sep_step from (XQ, mXoff_L, L, List.replicate n 0)
  wr_set hb1 := stripMarkBankPrefix XQ mXoff_L L (List.replicate n 0) XQ.length
  have hhb1_len : hb1.length = n := by rw [stripMarkBankPrefix_length, List.length_replicate]
  sep_step from (YQ, mXoff_L, L, hb1)
  clear hmb
  wr_set hb2 := stripMarkBankPrefix YQ mXoff_L L hb1 YQ.length
  have hhb2_len : hb2.length = n := by rw [stripMarkBankPrefix_length, hhb1_len]
  -- 6. `vertMaskP(mBd, mXoff, pCO, hitBank, mvOut, n)`
  have hvm := hbox.hvm
  sep_step from (mBd_L, mXoff_L, L, hb2, oldMV)
  clear hvm
  wr_set M_V := flatStripVertMask n mBd_L mXoff_L L hb2
  have hMV_eq : flatStripVertMask mBd_L.length mBd_L mXoff_L L hb2 = M_V := by rw [hmBd_len]
  rw [hMV_eq]
  have hMV_len : M_V.length = n := flatStripVertMask_length n mBd_L mXoff_L L hb2
  -- 7. `edgeMaskP(g, mTxE, mvOut, mBd, meOut)`
  have hem := hbox.hem
  sep_step from (S.graph, mTxE_L, M_V, mBd_L, oldME)
  clear hem hbox
  wr_set M_E := flatStripEdgeMask S.graph mTxE_L M_V mBd_L
  -- Collapse tail blocks & workspace
  have hxq_tail : Assn.list (xqOut + XQ.length) (oldXQ.drop XQ.length) ≤
      Assn.block (xqOut + XQ.length) (sLen - XQ.length) := Assn.list_le_block (by simp; wr_omega)
  have hyq_tail : Assn.list (yqOut + YQ.length) (oldYQ.drop YQ.length) ≤
      Assn.block (yqOut + YQ.length) (sLen - YQ.length) := Assn.list_le_block (by simp; wr_omega)
  sep_apply hxq_tail
  sep_apply hyq_tail
  have hws_back := ss_ws_collapse ws n m numComp hnum_le hmTxV_len hmTxE_len hmBd_len hmXoff_len
    hLlen hstCO hhb2_len Plo.first Plo.last Phi.first Phi.last
  dsimp only at hws_back
  have h_hb_eq2 : pCO + 4 * n + m + m + 2 = hitBank := by wr_omega
  rw [h_bd_eq, h_e4_eq, h_pCO_eq, h_hb_eq2] at hws_back
  sep_apply hws_back
  have hPost : SubstripExtractPost ⟨S, Z, X, Y, P, lo, hi, M_Z, sLen⟩ M_V M_E :=
    ss_build_post hPre hCO
  sep_run
  all_goals first
    | (rw [hmXoff_len]; exact hXQ_lt)
    | (rw [hmXoff_len]; exact hYQ_lt)
    | (rw [hhb1_len]; exact hYQ_L)
    | (rw [hmBd_len, hhb2_len]; exact hL_lt_n)
    | (dsimp only [stripExtractCost, stripExtractSpace, n, m] at *; wr_omega)

/-! ## 4. Bundled deterministic module `stripSubstripCoreMod` -/

def ssSHMod : Module String := renameModule (fun s => "sc_ss_sh_" ++ s) flatStripHelpersMod
def ssTXMod : Module String := renameModule (fun s => "sc_ss_tx_" ++ s) flatTxSliceMod
def ssHPMod : Module String := renameModule (fun s => "sc_ss_hp_" ++ s) flatJumpElimHelpersMod

def stripSubstripTopMod : Module String :=
  ⟨[("sc_ss_mark_bank", fun _ => stripMarkHitBankComps),
    ("sc_ss_check_overlap", fun _ => stripCheckMasksOverlap),
    ("sc_ss_extract_substrip", fun idx => stripExtractSubstrip
      (idx "fill")
      (idx "sc_ss_tx_flat_ts_mark_slice_tx")
      (idx "sc_ss_sh_flat_sh_extract_bank")
      (idx "sc_ss_hp_flat_je_union_mask")
      (idx "compOff")
      (idx "sc_ss_mark_bank")
      (idx "sc_ss_sh_flat_sh_build_vert_mask")
      (idx "sc_ss_sh_flat_sh_build_edge_mask"))]⟩

/-- Core module for Lemma 10.6 substrip extraction & overlap testing (prefix `"sc_ss_"`).
Links with `wramGraphMod` and `arrayMod` (calls `"fill"` and `"compOff"` directly). -/
def stripSubstripCoreMod : Module String :=
  ⟨stripSubstripTopMod.procs ++ ssSHMod.procs ++ ssTXMod.procs ++ ssHPMod.procs⟩

private lemma ss_mem_renameModule_names {f : String → String} {m : Module String} {x : String} :
    x ∈ (renameModule f m).names ↔ ∃ t ∈ m.names, f t = x := by
  simp [renameModule, Module.names]

theorem stripSubstripCoreMod_deterministic :
    stripSubstripCoreMod.NoRand ∧ stripSubstripCoreMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    simp only [stripSubstripCoreMod, List.mem_append] at hmem
    rcases hmem with ((h | h) | h) | h
    · simp only [stripSubstripTopMod, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · simp [stripMarkHitBankComps, forRange, forUp, Stmt.NoRand]
      · simp [stripCheckMasksOverlap, forRange, forUp, Stmt.NoRand]
      · simp [stripExtractSubstrip, Stmt.NoRand]
    · exact renameModule_noRand _ flatStripHelpersMod_deterministic.1 pair h idx
    · exact renameModule_noRand _ flatTxSliceMod_deterministic.1 pair h idx
    · exact renameModule_noRand _ flatJumpElimHelpersMod_deterministic.1 pair h idx
  · have hnames : stripSubstripCoreMod.names =
        stripSubstripTopMod.names ++ ssSHMod.names ++ ssTXMod.names ++ ssHPMod.names := by
      simp [stripSubstripCoreMod, Module.names, List.map_append]
    rw [hnames]
    have hren_nd : ∀ (pre : String) (m : Module String), m.names.Nodup →
        (renameModule (fun s => pre ++ s) m).names.Nodup := by
      intro pre m hnd
      have : (renameModule (fun s => pre ++ s) m).names = m.names.map (fun s => pre ++ s) := by
        simp [renameModule, Module.names, List.map_map]
      rw [this]
      exact hnd.map fun a b h => by
        have := congrArg String.toList h
        simp only [String.toList_append, List.append_cancel_left_eq] at this
        exact String.ext_iff.mpr this
    have hTop : stripSubstripTopMod.names.Nodup := by decide
    have hSH := hren_nd "sc_ss_sh_" _ flatStripHelpersMod_deterministic.2
    have hTX := hren_nd "sc_ss_tx_" _ flatTxSliceMod_deterministic.2
    have hHP := hren_nd "sc_ss_hp_" _ flatJumpElimHelpersMod_deterministic.2
    have hpre9 : ∀ (pre : String) (m : Module String) (x : String),
        pre.toList.length = 9 →
        x ∈ (renameModule (fun s => pre ++ s) m).names → x.toList.take 9 = pre.toList := by
      intro pre m x hlen hx
      rcases ss_mem_renameModule_names.mp hx with ⟨t, _, rfl⟩
      rw [String.toList_append, List.take_append_of_le_length (by wr_omega), ← hlen, List.take_length]
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hTop, hSH, ?_⟩, hTX, ?_⟩, hHP, ?_⟩
    · intro x hx y hy heq; subst heq
      have h1 := hpre9 "sc_ss_sh_" _ x (by decide) hy
      have hx' : x = "sc_ss_mark_bank" ∨ x = "sc_ss_check_overlap" ∨ x = "sc_ss_extract_substrip" := by
        simpa [stripSubstripTopMod, Module.names] using hx
      rcases hx' with rfl | rfl | rfl <;> exact absurd h1 (by decide)
    · intro x hx y hy heq; subst heq
      have h1 := hpre9 "sc_ss_tx_" _ x (by decide) hy
      rcases List.mem_append.mp hx with hx | hx
      · have hx' : x = "sc_ss_mark_bank" ∨ x = "sc_ss_check_overlap" ∨ x = "sc_ss_extract_substrip" := by
          simpa [stripSubstripTopMod, Module.names] using hx
        rcases hx' with rfl | rfl | rfl <;> exact absurd h1 (by decide)
      · exact absurd ((hpre9 "sc_ss_sh_" _ x (by decide) hx).symm.trans h1) (by decide)
    · intro x hx y hy heq; subst heq
      have h1 := hpre9 "sc_ss_hp_" _ x (by decide) hy
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · have hx' : x = "sc_ss_mark_bank" ∨ x = "sc_ss_check_overlap" ∨ x = "sc_ss_extract_substrip" := by
            simpa [stripSubstripTopMod, Module.names] using hx
          rcases hx' with rfl | rfl | rfl <;> exact absurd h1 (by decide)
        · exact absurd ((hpre9 "sc_ss_sh_" _ x (by decide) hx).symm.trans h1) (by decide)
      · exact absurd ((hpre9 "sc_ss_tx_" _ x (by decide) hx).symm.trans h1) (by decide)

theorem stripSubstripCoreMod_prefix {x : String} (hx : x ∈ stripSubstripCoreMod.names) :
    x.toList.take 6 = "sc_ss_".toList := by
  have hnames : stripSubstripCoreMod.names =
      stripSubstripTopMod.names ++ ssSHMod.names ++ ssTXMod.names ++ ssHPMod.names := by
    simp [stripSubstripCoreMod, Module.names, List.map_append]
  rw [hnames] at hx
  simp only [List.mem_append] at hx
  rcases hx with ((hx | hx) | hx) | hx
  · have hx' : x = "sc_ss_mark_bank" ∨ x = "sc_ss_check_overlap" ∨ x = "sc_ss_extract_substrip" := by
      simpa [stripSubstripTopMod, Module.names] using hx
    rcases hx' with rfl | rfl | rfl <;> decide
  all_goals
    rcases ss_mem_renameModule_names.mp hx with ⟨t, _, rfl⟩
    rw [String.toList_append, List.take_append_of_le_length (by decide)]
    decide

theorem stripSubstripCoreMod_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hpCore : stripSubstripCoreMod.Placed prog idx)
    (hpWram : wramGraphMod.Placed prog idx)
    (hpArr : arrayMod.Placed prog idx) :
    Meets w prog (idx "sc_ss_check_overlap")
      ((stripCheckMasksOverlapSpec w).withCost fun x _ => 60 * x.1.length + 30) ∧
    Meets w prog (idx "sc_ss_extract_substrip")
      ((stripExtractSubstripSpec w).withCost fun x _ =>
        stripExtractCost x.S.graph.n x.S.graph.m x.sLen x.P.encode.length) ∧
    Meets w prog (idx "sc_ss_tx_flat_ts_mark_all_verts")
      ((flatMarkAllPathsVertsSpec w).withCost fun x _ => 360 * x.1.encode.length + 80) ∧
    Meets w prog (idx "sc_ss_tx_flat_ts_extract_slice")
      ((flatExtractTxSliceSpec w).withCost fun x _ => 200 * x.1.encode.length + 200) ∧
    Meets w prog (idx "sc_ss_tx_flat_ts_select_surviving")
      ((flatSelectSurvivingTxSpec w).withCost fun x _ => 360 * x.1.encode.length + 100) ∧
    Meets w prog (idx "sc_ss_hp_flat_je_union_mask")
      ((flatUnionMaskSpec w).withCost fun x _ => 60 * x.1.length + 40) := by
  have hpTop : stripSubstripTopMod.Placed prog idx := fun n b hb =>
    hpCore n b (by first | mem_step | simp [stripSubstripCoreMod, hb])
  have hpSH : flatStripHelpersMod.Placed prog (idx ∘ fun s => "sc_ss_sh_" ++ s) :=
    placed_of_renameModule (fun n b hb => hpCore n b (by first | mem_step | simp [stripSubstripCoreMod, ssSHMod, hb]))
  have hpTX : flatTxSliceMod.Placed prog (idx ∘ fun s => "sc_ss_tx_" ++ s) :=
    placed_of_renameModule (fun n b hb => hpCore n b (by first | mem_step | simp [stripSubstripCoreMod, ssTXMod, hb]))
  have hpHP : flatJumpElimHelpersMod.Placed prog (idx ∘ fun s => "sc_ss_hp_" ++ s) :=
    placed_of_renameModule (fun n b hb => hpCore n b (by first | mem_step | simp [stripSubstripCoreMod, ssHPMod, hb]))
  have hovl := stripCheckMasksOverlap_meets (w := w)
    (hpTop.get (n := "sc_ss_check_overlap") (b := fun _ => stripCheckMasksOverlap) (by first | mem_step | simp [stripSubstripTopMod]))
  have hmb := stripMarkHitBankComps_meets (w := w)
    (hpTop.get (n := "sc_ss_mark_bank") (b := fun _ => stripMarkHitBankComps) (by first | mem_step | simp [stripSubstripTopMod]))
  have hfill := fill_meets (w := w) (arrayMod_get hpArr (n := "fill") (s := fill) (by first | mem_step | simp [arrayMod]))
  have hco_hw : 1 < 2 ^ w → Meets w prog (idx "compOff")
      ((compOffSpec w).withCost fun x _ => 260 * x.1.n + 150 * x.1.m + 130) := fun hw1 => by
    have hpCO := wramGraphMod_placed_compOff hpWram
    exact compOff_meets hw1
      (hpCO.get (n := "compOff") (b := fun idx => compOff (idx "compOffLoop")) (by first | mem_step | simp [compOffMod]))
      (compOffLoop_meets hw1
        (hpCO.get (n := "compOffLoop") (b := fun idx => compOffLoop (idx "compOffBfs")) (by first | mem_step | simp [compOffMod]))
        (compOffBfs_meets hw1
          (hpCO.get (n := "compOffBfs") (b := fun idx => compOffBfs (idx "compOffScan")) (by first | mem_step | simp [compOffMod]))
          (compOffScan_meets hw1
            (hpCO.get (n := "compOffScan") (b := fun _ => compOffScan) (by first | mem_step | simp [compOffMod])))))
  have hunion := flatUnionMaskProc_meets (w := w)
    (hpHP.get (n := "flat_je_union_mask") (b := fun _ => flatUnionMaskProc) (by first | mem_step | simp [flatJumpElimHelpersMod]))
  have hsh_find := flatFindPos_meets (w := w)
    (hpSH.get (n := "flat_sh_find_pos") (b := fun _ => flatFindPos) (by first | mem_step | simp [flatStripHelpersMod]))
  have hsh_cs := copySlice_meets (w := w)
    (hpSH.get (n := "flat_sh_copy_slice") (b := fun _ => copySlice) (by first | mem_step | simp [flatStripHelpersMod]))
  have hextBank := flatExtractBankSlice_meets (w := w)
    (hpSH.get (n := "flat_sh_extract_bank")
      (b := fun idx => flatExtractBankSlice (idx "flat_sh_find_pos") (idx "flat_sh_copy_slice"))
      (by first | mem_step | simp [flatStripHelpersMod])) hsh_find hsh_cs
  have hvm := flatBuildStripVertMaskProc_meets (w := w)
    (hpSH.get (n := "flat_sh_build_vert_mask") (b := fun _ => flatBuildStripVertMaskProc)
      (by first | mem_step | simp [flatStripHelpersMod]))
  have hem := flatBuildStripEdgeMaskProc_meets (w := w)
    (hpSH.get (n := "flat_sh_build_edge_mask") (b := fun _ => flatBuildStripEdgeMaskProc)
      (by first | mem_step | simp [flatStripHelpersMod]))
  have htx_hdr := flatPathHeader_meets (w := w)
    (hpTX.get (n := "flat_ts_path_header") (b := fun _ => flatPathHeader) (by first | mem_step | simp [flatTxSliceMod]))
  have htx_ms := markSlice_meets (w := w)
    (hpTX.get (n := "flat_ts_mark_slice") (b := fun _ => markSlice) (by first | mem_step | simp [flatTxSliceMod]))
  have htx_cp := copy_meets (w := w)
    (hpTX.get (n := "flat_ts_copy") (b := fun _ => copy) (by first | mem_step | simp [flatTxSliceMod]))
  have htx_skip := flatSkipPaths_meets (w := w)
    (hpTX.get (n := "flat_ts_skip_paths") (b := fun idx => flatSkipPaths (idx "flat_ts_path_header"))
      (by first | mem_step | simp [flatTxSliceMod])) htx_hdr
  have htx_ext := flatExtractTxSlice_meets (w := w)
    (hpTX.get (n := "flat_ts_extract_slice")
      (b := fun idx => flatExtractTxSlice (idx "flat_ts_skip_paths") (idx "flat_ts_copy"))
      (by first | mem_step | simp [flatTxSliceMod])) htx_skip htx_cp
  have htx_step := flatMarkPathStep_meets (w := w)
    (hpTX.get (n := "flat_ts_mark_path_step")
      (b := fun idx => flatMarkPathStep (idx "flat_ts_path_header") (idx "flat_ts_mark_slice"))
      (by first | mem_step | simp [flatTxSliceMod])) htx_hdr htx_ms
  have htx_vo := flatMarkPathVertsOnly_meets (w := w)
    (hpTX.get (n := "flat_ts_mark_path_verts")
      (b := fun idx => flatMarkPathVertsOnly (idx "flat_ts_path_header") (idx "flat_ts_mark_slice"))
      (by first | mem_step | simp [flatTxSliceMod])) htx_hdr htx_ms
  have htx_allV := flatMarkAllPathsVerts_meets (w := w)
    (hpTX.get (n := "flat_ts_mark_all_verts")
      (b := fun idx => flatMarkAllPathsVerts (idx "flat_ts_mark_path_verts"))
      (by first | mem_step | simp [flatTxSliceMod])) htx_vo
  have htx_bd := flatMarkBoundaryPath_meets (w := w)
    (hpTX.get (n := "flat_ts_mark_bd_path")
      (b := fun idx => flatMarkBoundaryPath (idx "flat_ts_path_header") (idx "flat_ts_mark_slice"))
      (by first | mem_step | simp [flatTxSliceMod])) htx_hdr htx_ms
  have htx_mark := flatMarkTxSlice_meets (w := w)
    (hpTX.get (n := "flat_ts_mark_slice_tx")
      (b := fun idx => flatMarkTxSlice (idx "flat_ts_skip_paths") (idx "flat_ts_mark_bd_path")
        (idx "flat_ts_mark_path_step"))
      (by first | mem_step | simp [flatTxSliceMod])) htx_skip htx_bd htx_step
  have htx_chk := flatCheckPathMissesMask_meets (w := w)
    (hpTX.get (n := "flat_ts_check_path_mask")
      (b := fun idx => flatCheckPathMissesMask (idx "flat_ts_path_header"))
      (by first | mem_step | simp [flatTxSliceMod])) htx_hdr
  have htx_surv := flatSelectSurvivingTx_meets (w := w)
    (hpTX.get (n := "flat_ts_select_surviving")
      (b := fun idx => flatSelectSurvivingTx (idx "flat_ts_check_path_mask") (idx "flat_ts_copy"))
      (by first | mem_step | simp [flatTxSliceMod])) htx_chk htx_cp
  have hss : Meets w prog (idx "sc_ss_extract_substrip")
      ((stripExtractSubstripSpec w).withCost fun x _ =>
        stripExtractCost x.S.graph.n x.S.graph.m x.sLen x.P.encode.length) := by
    by_cases hw1 : 1 < 2 ^ w
    · exact stripExtractSubstrip_meets (w := w)
        (hpTop.get (n := "sc_ss_extract_substrip")
          (b := fun idx => stripExtractSubstrip (idx "fill") (idx "sc_ss_tx_flat_ts_mark_slice_tx")
            (idx "sc_ss_sh_flat_sh_extract_bank") (idx "sc_ss_hp_flat_je_union_mask") (idx "compOff")
            (idx "sc_ss_mark_bank") (idx "sc_ss_sh_flat_sh_build_vert_mask")
            (idx "sc_ss_sh_flat_sh_build_edge_mask"))
          (by first | mem_step | simp [stripSubstripTopMod]))
        hfill htx_mark hextBank hunion (hco_hw hw1) hmb hvm hem
    · have hproc := hpTop.get (n := "sc_ss_extract_substrip")
        (b := fun idx => stripExtractSubstrip (idx "fill") (idx "sc_ss_tx_flat_ts_mark_slice_tx")
          (idx "sc_ss_sh_flat_sh_extract_bank") (idx "sc_ss_hp_flat_je_union_mask") (idx "compOff")
          (idx "sc_ss_mark_bank") (idx "sc_ss_sh_flat_sh_build_vert_mask")
          (idx "sc_ss_sh_flat_sh_build_edge_mask"))
        (by first | mem_step | simp [stripSubstripTopMod])
      sep_enter _ with _ hFit
      exact absurd hFit.holds.2.2.2.2.2.2.2.2.2.2.2.2.2 hw1
  exact ⟨hovl, hss, htx_allV, htx_ext, htx_surv, hunion⟩

end

end MinorDecomp.Wall
