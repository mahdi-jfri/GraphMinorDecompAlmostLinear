module

public import MinorDecomp.Wall.Lemma131AlgoEmit
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The output words of Lemma 13.1: the procedure

The entry of Lemma 13.1 (`lemma131Spec`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) writes its output as
`lemma131Words Zl i₀ vs es cyl R` (`encParts` of the parts `Zl`, `[i₀]`, `vs`, `es`, `cyl`,
`R.map.encode` and the cells of `R`). The procedure `c1eEmit` writes these words from the parts in
memory: the first `zc` words of a list `zList` (so `Zl = zList.take zc`), the number `i₀`, the lists
`vs`, `es` and `cyl`, and the words `R.encode` of the rendition `R`.

It reads the number `F` of flags and the number of cells from `R.encode`, writes the number of
parts and the starts of the first six parts, writes the starts of the cells with `c1eStarts`,
and copies the parts. The map of `R` and its cells are the words of `R.encode` before and after
the number of cells. The main result is `c1eEmit_meets`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Write `lemma131Words (zList.take zc) i0 vs es cyl R` at `out`, from `zList` at `zP`, `vs` at
`vP`, `es` at `eP`, `cyl` at `yP` and `R.encode` at `rP`. -/
wram_def c1eEmit (startsP copyP : ℕ) (zP, zc, i0, vP, vn, eP, en, yP, yn, rP, rn, out) {
  F := mem[rP + 0]
  ml := 4 * F + 1
  nC := mem[rP + ml]
  k := nC + 6
  s0 := k + 2
  s1 := s0 + zc
  s2 := s1 + 1
  s3 := s2 + vn
  s4 := s3 + en
  s5 := s4 + yn
  s6 := s5 + ml
  mem[out] := k
  mem[out + 1] := s0
  mem[out + 2] := s1
  mem[out + 3] := s2
  mem[out + 4] := s3
  mem[out + 5] := s4
  mem[out + 6] := s5
  d := out + 7
  q := ml + 1
  z := startsP(rP, q, nC, s6, d)
  c := 0
  b := out + s0
  z := copyP(zP, c, b, c, zc)
  b := out + s1
  mem[b] := i0
  b := out + s2
  z := copyP(vP, c, b, c, vn)
  b := out + s3
  z := copyP(eP, c, b, c, en)
  b := out + s4
  z := copyP(yP, c, b, c, yn)
  b := out + s5
  z := copyP(rP, c, b, c, ml)
  b := out + s6
  m := rn - q
  z := copyP(rP, q, b, c, m)
  r := b + m
  return r
}

/-- The input of `c1eEmit`: the parts of the output words and the free memory `rem` left to the
caller. -/
structure C1eEmitIn where
  /-- The list whose first `zc` words are the apices. -/
  zList : List ℕ
  /-- The number of apices. -/
  zc : ℕ
  /-- The cell of the working disk. -/
  i0 : ℕ
  /-- The vertices of the working society in `G`. -/
  vs : List ℕ
  /-- The edges of the working society in `G`. -/
  es : List ℕ
  /-- The words of the working cylinder. -/
  cyl : List ℕ
  /-- The collapsed sphere rendition. -/
  R : SurfaceRendition
  /-- The free memory left to the caller. -/
  rem : ℕ

/-- The output words. -/
def C1eEmitIn.words (x : C1eEmitIn) : List ℕ :=
  lemma131Words (x.zList.take x.zc) x.i0 x.vs x.es x.cyl x.R

/-- The time of `c1eEmit`. -/
def c1eEmitCost (x : C1eEmitIn) : ℕ := 100 * x.words.length + 500

/-- Word-RAM specification of `c1eEmit`.

* **Arguments:** `[zP, zc, i0, vP, |vs|, eP, |es|, yP, |cyl|, rP, |R.encode|, out]`.
* **Precondition:** `zc ≤ |zList|`; the parts are in memory, and `|words| + rem` free words are
  at `out`.
* **Postcondition:** the words are at `out`, and the returned pointer is their end. -/
def c1eEmitSpec (w : ℕ) : Spec C1eEmitIn where
  pre := fun x args => ⨆ (zP : ℕ) (vP : ℕ) (eP : ℕ) (yP : ℕ) (rP : ℕ) (out : ℕ),
    ⌜args = [zP, x.zc, x.i0, vP, x.vs.length, eP, x.es.length, yP, x.cyl.length, rP,
        x.R.encode.length, out] ∧
      x.zc ≤ x.zList.length ∧ zP + x.zList.length < 2 ^ w ∧ vP + x.vs.length < 2 ^ w ∧
      eP + x.es.length < 2 ^ w ∧ yP + x.cyl.length < 2 ^ w ∧ rP + x.R.encode.length < 2 ^ w ∧
      out + x.words.length + x.rem < 2 ^ w⌝ *
    Assn.list zP x.zList * Assn.list vP x.vs * Assn.list eP x.es * Assn.list yP x.cyl *
    Assn.list rP x.R.encode * Assn.free out (x.words.length + x.rem)
  post := fun x args v => ⨆ (zP : ℕ) (vP : ℕ) (eP : ℕ) (yP : ℕ) (rP : ℕ) (out : ℕ),
    ⌜args = [zP, x.zc, x.i0, vP, x.vs.length, eP, x.es.length, yP, x.cyl.length, rP,
        x.R.encode.length, out] ∧ v = out + x.words.length⌝ *
    Assn.list zP x.zList * Assn.list vP x.vs * Assn.list eP x.es * Assn.list yP x.cyl *
    Assn.list rP x.R.encode * Assn.list out x.words * Assn.free v x.rem

end

private lemma c1e_emit_free (a n1 n2 n3 n4 n5 n6 n7 n8 n9 r : ℕ) :
    Assn.free a (n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + r) =
      Assn.list a (List.replicate n1 0) * Assn.free (a + n1) n2 *
      Assn.list (a + n1 + n2) (List.replicate n3 0) *
      Assn.list (a + n1 + n2 + n3) (List.replicate n4 0) *
      Assn.list (a + n1 + n2 + n3 + n4) (List.replicate n5 0) *
      Assn.list (a + n1 + n2 + n3 + n4 + n5) (List.replicate n6 0) *
      Assn.list (a + n1 + n2 + n3 + n4 + n5 + n6) (List.replicate n7 0) *
      Assn.list (a + n1 + n2 + n3 + n4 + n5 + n6 + n7) (List.replicate n8 0) *
      Assn.list (a + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8) (List.replicate n9 0) *
      Assn.free (a + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9) r := by
  rw [c1r_free_add, c1r_free_add a (n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8),
    c1r_free_add a (n1 + n2 + n3 + n4 + n5 + n6 + n7), c1r_free_add a (n1 + n2 + n3 + n4 + n5 + n6),
    c1r_free_add a (n1 + n2 + n3 + n4 + n5), c1r_free_add a (n1 + n2 + n3 + n4),
    c1r_free_add a (n1 + n2 + n3), c1r_free_add a (n1 + n2), c1r_free_add a n1]
  simp only [c1r_free_eq, ← Nat.add_assoc]

private lemma c1e_copy_fresh (A : List ℕ) (i m : ℕ) :
    (List.replicate m 0).take 0 ++ ((A.drop i).take m ++ (List.replicate m 0).drop (0 + m)) =
      (A.drop i).take m := by
  simp

private lemma c1e_words_join (out zc : ℕ) (Zl : List ℕ) (i0 : ℕ) (vs es cyl : List ℕ)
    (R : SurfaceRendition) (hz : Zl.length = zc) :
    Assn.list out [R.cells.length + 6, R.cells.length + 6 + 2, R.cells.length + 6 + 2 + zc,
        R.cells.length + 6 + 2 + zc + 1, R.cells.length + 6 + 2 + zc + 1 + vs.length,
        R.cells.length + 6 + 2 + zc + 1 + vs.length + es.length,
        R.cells.length + 6 + 2 + zc + 1 + vs.length + es.length + cyl.length] *
      Assn.list (out + 7) (partStarts (R.cells.length + 6 + 2 + zc + 1 + vs.length + es.length +
        cyl.length + (4 * R.map.F + 1)) (R.cells.map Cell.encode)) *
      Assn.list (out + 7 + (R.cells.length + 1)) Zl *
      Assn.list (out + 7 + (R.cells.length + 1) + zc) [i0] *
      Assn.list (out + 7 + (R.cells.length + 1) + zc + 1) vs *
      Assn.list (out + 7 + (R.cells.length + 1) + zc + 1 + vs.length) es *
      Assn.list (out + 7 + (R.cells.length + 1) + zc + 1 + vs.length + es.length) cyl *
      Assn.list (out + 7 + (R.cells.length + 1) + zc + 1 + vs.length + es.length + cyl.length)
        R.map.encode *
      Assn.list (out + 7 + (R.cells.length + 1) + zc + 1 + vs.length + es.length + cyl.length +
        (4 * R.map.F + 1)) (R.cells.flatMap Cell.encode) =
    Assn.list out (lemma131Words Zl i0 vs es cyl R) := by
  subst hz
  rw [c1e_words_eq]
  simp only [Assn.list_append, partStarts_length, List.length_map, List.length_cons,
    List.length_nil, c1e_nodeMap_encode_length, Nat.zero_add, Nat.reduceAdd]
  simp only [mul_assoc, Nat.add_assoc]

set_option maxHeartbeats 2000000 in
/-- `c1eEmit` meets `c1eEmitSpec` in time `c1eEmitCost`, given `c1eStarts` and `copySlice`. -/
public theorem c1eEmit_meets {w : ℕ} {p : Program} {f startsP copyP : ℕ}
    (hproc : p.procs[f]? = some (c1eEmit startsP copyP))
    (hstarts : Meets w p startsP ((c1eStartsSpec w).withCost fun x _ => 90 * x.cs.length + 30))
    (hcopy : Meets w p copyP
      ((WordRAM.Std.copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)) :
    Meets w p f ((c1eEmitSpec w).withCost fun x _ => c1eEmitCost x) := by
  sep_enter ⟨zList, zc, i0, vs, es, cyl, R, rem⟩ with hzc hzw hvw hew hyw hrw hout
  dsimp only [c1eEmitCost, C1eEmitIn.words] at hout ⊢
  obtain ⟨hF, hN, hRlen, hmenc, hflat, hRget⟩ := c1e_encode_facts R
  have hml := c1e_nodeMap_encode_length R.map
  have hWlen := c1e_words_length (zList.take zc) i0 vs es cyl R
  have hzt : (zList.take zc).length = zc := by simp; wr_omega
  rw [hzt] at hWlen
  rw [show (lemma131Words (zList.take zc) i0 vs es cyl R).length + rem =
      7 + (R.cells.length + 1) + zc + 1 + vs.length + es.length + cyl.length +
        (4 * R.map.F + 1) + (R.cells.flatMap Cell.encode).length + rem by wr_omega,
    c1e_emit_free]
  have hl0 : 0 < R.encode.length := by wr_omega
  have hF0 : R.encode[0] = R.map.F := by rw [← List.getD_eq_getElem _ 0 hl0]; exact hF
  have hl1 : 4 * R.map.F + 1 < R.encode.length := by wr_omega
  have hN0 : R.encode[4 * R.map.F + 1] = R.cells.length := by
    rw [← List.getD_eq_getElem _ 0 hl1]; exact hN
  have hw4 : 4 < 2 ^ w := by wr_omega
  sep_step
  rw [hF0] at hF_1
  subst hF_1
  sep_step
  subst hml_1
  sep_step
  rw [hN0] at hnC
  subst hnC
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step
  sep_step
  sep_step from (⟨R.encode, 4 * R.map.F + 1 + 1, R.cells,
    R.cells.length + 6 + 2 + zc + 1 + vs.length + es.length + cyl.length + (4 * R.map.F + 1)⟩ :
      C1eStartsIn)
  subst hk hs1 hs3 hs4 hs5 hs6 hq
  clear h_1 h_3
  sep_step
  sep_step
  sep_step from (zList, List.replicate zc 0, 0, 0, zc)
  sep_step
  sep_step
  sep_step
  sep_step from (vs, List.replicate vs.length 0, 0, 0, vs.length)
  sep_step
  sep_step from (es, List.replicate es.length 0, 0, 0, es.length)
  sep_step
  sep_step from (cyl, List.replicate cyl.length 0, 0, 0, cyl.length)
  sep_step
  sep_step from (R.encode, List.replicate (4 * R.map.F + 1) 0, 0, 0, 4 * R.map.F + 1)
  sep_step
  sep_step
  sep_step from (R.encode, List.replicate (R.cells.flatMap Cell.encode).length 0,
    4 * R.map.F + 1 + 1, 0, R.encode.length - (4 * R.map.F + 1 + 1))
  have hm' : R.encode.length - (4 * R.map.F + 1 + 1) = (R.cells.flatMap Cell.encode).length := by
    wr_omega
  rw [hm'] at hflat hm
  subst hb hb_1 hb_2 hb_3 hb_4 hb_5 hb_6 hm
  clear h_4
  simp only [hm', c1e_copy_fresh]
  rw [hmenc, hflat]
  simp only [List.drop_zero, List.take_length, List.replicate_succ, List.replicate_zero,
    List.set_cons_zero, List.set_cons_succ]
  sep_apply c1e_words_join out zc (zList.take zc) i0 vs es cyl R hzt
  sep_run
  · simp only [C1eEmitIn.words]; wr_omega

end MinorDecomp.Wall
