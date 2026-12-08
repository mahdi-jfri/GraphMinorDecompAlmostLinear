/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueOuter
public import MinorDecomp.Wall.L131CylEmitMath
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Glue procedures of the band programs: incremental `encParts` emitters

Generic incremental `encParts` emitters over `l131EncHdrPref`, shared by `lpPackSphereWords` and
`lpPackBandWords`:

1. `lpEmitEncPart`: writes one slice `S[srcOff .. srcOff + len)` as part `j` of `encParts ps`,
   updating header slot `j + 1` and returning `partStart ps (j + 1)`, in `O(len + 1)` time.
2. `lpEmitEncCsr`: emits `cnt` CSR-packed lists `(pFlat, pOffs)` as consecutive parts
   `j0 .. j0 + cnt - 1` of `encParts ps`, in `O(cnt + |flat| + 1)` time.
3. `lpEmitEncFixed`: emits `cnt` fixed-length lists of length `stride` from a flat buffer `pFlat`
   as consecutive parts `j0 .. j0 + cnt - 1` of `encParts ps`, in `O(cnt * stride + cnt + 1)` time.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

public section

/-! ## Pure flat-slice helpers -/

/-- Total length of a flat list of equal-length rows of length `stride`. -/
theorem lpFixed_flatten_length (ls : List (List ℕ)) (stride : ℕ)
    (h : ∀ x ∈ ls, x.length = stride) : ls.flatten.length = ls.length * stride := by
  induction ls with
  | nil => simp
  | cons a as ih =>
    have ha := h a (List.mem_cons_self ..)
    have has : ∀ x ∈ as, x.length = stride := fun x hx => h x (List.mem_cons_of_mem a hx)
    simp only [List.flatten_cons, List.length_append, List.length_cons, ha, ih has]
    ring

/-- Slice `ls[i]` sits at `[i * stride .. (i + 1) * stride)` in `ls.flatten` when every row has
length `stride`. -/
theorem lpFixed_flatten_slice (ls : List (List ℕ)) (stride : ℕ)
    (h : ∀ x ∈ ls, x.length = stride) {i : ℕ} (hi : i < ls.length) :
    (ls.flatten.drop (i * stride)).take stride = ls[i]'hi := by
  induction ls generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    have ha := h a (List.mem_cons_self ..)
    have has : ∀ x ∈ as, x.length = stride := fun x hx => h x (List.mem_cons_of_mem a hx)
    cases i with
    | zero =>
      simp only [Nat.zero_mul, List.drop_zero, List.flatten_cons, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (by wr_omega), ← ha, List.take_length]
    | succ i' =>
      have hi' : i' < as.length := by simpa using hi
      simp only [List.flatten_cons, List.getElem_cons_succ]
      rw [show (i' + 1) * stride = a.length + i' * stride by rw [ha, Nat.succ_mul]; wr_omega,
        List.drop_append, List.drop_of_length_le (by wr_omega), List.nil_append,
        Nat.add_sub_cancel_left]
      exact ih has hi'

/-- Slice `ls[i]` sits at `[offs[i] .. offs[i+1])` in `ls.flatten` where `offs = csrListOffs ls`. -/
theorem lpCsr_flatten_slice (ls : List (List ℕ)) {i : ℕ} (hi : i < ls.length) :
    let offs := csrListOffs ls
    let lo := offs[i]'(by simp [offs, csrListOffs]; wr_omega)
    let hiOff := offs[i + 1]'(by simp [offs, csrListOffs]; wr_omega)
    lo ≤ hiOff ∧ hiOff ≤ ls.flatten.length ∧ hiOff - lo = (ls[i]'hi).length ∧
    (ls.flatten.drop lo).take (hiOff - lo) = ls[i]'hi := by
  intro offs lo hiOff
  have hlo : lo = (ls.take i).flatten.length := by
    simp only [lo, offs, csrListOffs, List.getElem_ofFn, List.length_flatten]
  have hhi : hiOff = (ls.take (i + 1)).flatten.length := by
    simp only [hiOff, offs, csrListOffs, List.getElem_ofFn, List.length_flatten]
  have hstep : (ls.take (i + 1)).flatten = (ls.take i).flatten ++ ls[i]'hi := by
    rw [List.take_succ_eq_append_getElem hi, List.flatten_append, List.flatten_singleton]
  have hhi_eq : hiOff = lo + (ls[i]'hi).length := by
    rw [hhi, hstep, List.length_append, hlo]
  have hsplit : ls.flatten = (ls.take i).flatten ++ ls[i]'hi ++ (ls.drop (i + 1)).flatten := by
    conv_lhs => rw [← List.take_append_drop (i + 1) ls]
    rw [List.flatten_append, hstep]
  have hlen : ls.flatten.length = hiOff + (ls.drop (i + 1)).flatten.length := by
    rw [hsplit, List.length_append, List.length_append, hhi_eq, hlo]
  refine ⟨by wr_omega, by wr_omega, by wr_omega, ?_⟩
  rw [show hiOff - lo = (ls[i]'hi).length by wr_omega, hsplit, List.append_assoc, hlo,
    List.drop_left, List.take_left]

end

/-! ## 1. `lpEmitEncPart` -/

@[expose] public section

/-- Emit one slice `S[srcOff .. srcOff + len)` as part `j` of `encParts ps`, updating header slot
`j + 1` to `cur` and returning `cur + len`. -/
wram_def lpEmitEncPart (copyOff : ℕ) (pOut, j, cur, pSrc, srcOff, len) {
  mem[pOut + (j + 1)] := cur
  u := copyOff(pSrc, srcOff, pOut + cur, 0, len)
  return cur + len
}

/-- Input of `lpEmitEncPart`. -/
structure EmitEncPartInput where
  ps : List (List ℕ)
  j : ℕ
  src : List ℕ
  srcOff : ℕ
  len : ℕ

/-- Specification of `lpEmitEncPart`. -/
def lpEmitEncPartSpec (w : ℕ) : Spec EmitEncPartInput where
  pre := fun x args =>
    ⨆ (pOut : ℕ) (pSrc : ℕ),
      ⌜args = [pOut, x.j, partStart x.ps x.j, pSrc, x.srcOff, x.len] ∧
        x.j < x.ps.length ∧ x.srcOff + x.len ≤ x.src.length ∧
        (x.src.drop x.srcOff).take x.len = x.ps.getD x.j [] ∧
        pOut + (encParts x.ps).length < 2 ^ w ∧ pSrc + x.src.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pSrc x.src *
      Assn.list pOut (l131EncHdrPref x.ps x.j) *
      Assn.list (pOut + (x.ps.length + 2)) (x.ps.take x.j).flatten *
      Assn.free (pOut + partStart x.ps x.j) ((encParts x.ps).length - partStart x.ps x.j)
  post := fun x args ret =>
    ⨆ (pOut : ℕ) (pSrc : ℕ),
      ⌜args = [pOut, x.j, partStart x.ps x.j, pSrc, x.srcOff, x.len] ∧
        ret = partStart x.ps (x.j + 1)⌝ *
      Assn.list pSrc x.src *
      Assn.list pOut (l131EncHdrPref x.ps (x.j + 1)) *
      Assn.list (pOut + (x.ps.length + 2)) (x.ps.take (x.j + 1)).flatten *
      Assn.free (pOut + partStart x.ps (x.j + 1)) ((encParts x.ps).length - partStart x.ps (x.j + 1))

/-- Cost of `lpEmitEncPart`: `45 * len + 60`. -/
def lpEmitEncPartCost (len : ℕ) : ℕ := 45 * len + 60

end

set_option maxHeartbeats 4000000 in
public theorem lpEmitEncPart_meets {w : ℕ} {p : Program} {fn copyOff : ℕ}
    (hp : p.procs[fn]? = some (lpEmitEncPart copyOff))
    (hcopy : Meets w p copyOff ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20)) :
    Meets w p fn ((lpEmitEncPartSpec w).withCost fun x _ => lpEmitEncPartCost x.len) := by
  sep_enter x with hj hsrc heq hpOut hpSrc hw1
  rcases x with ⟨ps, j, src, srcOff, len⟩
  dsimp only [lpEmitEncPartCost] at *
  have hpsj : (src.drop srcOff).take len = ps[j]'hj := by
    rw [heq, List.getD_eq_getElem _ _ hj]
  have hlen_eq : (ps[j]'hj).length = len := by
    rw [← hpsj, List.length_take, List.length_drop]; wr_omega
  have hhdrL : (l131EncHdrPref ps j).length = ps.length + 2 := l131EncHdrPref_length ps (by wr_omega)
  have hps_succ : partStart ps (j + 1) = partStart ps j + len := by
    rw [partStart_succ ps hj, List.getD_eq_getElem _ _ hj, hlen_eq]
  have hps_le : partStart ps (j + 1) ≤ (encParts ps).length := partStart_le_encParts ps (j + 1)
  have hps0_le : partStart ps j ≤ (encParts ps).length := partStart_le_encParts ps j
  sep_words
  sep_step
  rw [l131EncHdrPref_set_step ps (by wr_omega)]
  sep_apply (show Assn.free (pOut + partStart ps j) ((encParts ps).length - partStart ps j) =
      Assn.list (pOut + partStart ps j) (List.replicate len 0) *
      Assn.free (pOut + partStart ps (j + 1)) ((encParts ps).length - partStart ps (j + 1)) by
    rw [← hlen_eq]; exact assn_encParts_step pOut ps hj)
  sep_step from (src, srcOff, len, List.replicate len 0, 0)
  sep_apply (show Assn.list (pOut + partStart ps j)
      ((List.replicate len 0).take 0 ++ (src.drop srcOff).take len ++
        (List.replicate len 0).drop (0 + len)) =
      Assn.list (pOut + partStart ps j) (ps[j]'hj) by
    rw [List.take_zero, List.nil_append, Nat.zero_add, List.drop_replicate, Nat.sub_self,
      List.replicate_zero, List.append_nil, hpsj])
  sep_apply (assn_encParts_append_part pOut ps hj)
  sep_run

/-! ## 2. `lpEmitEncCsr` -/

@[expose] public section

/-- Emit `cnt` CSR-packed lists `(pFlat, pOffs)` as parts `j0 .. j0 + cnt - 1` of `encParts ps`,
returning `partStart ps (j0 + cnt)`. -/
wram_def lpEmitEncCsr (emitPart : ℕ) (pOut, j0, cur0, pFlat, pOffs, cnt) {
  cur := cur0
  for i in 0 .. cnt {
    lo := mem[pOffs + i]
    hi := mem[pOffs + (i + 1)]
    cur := emitPart(pOut, j0 + i, cur, pFlat, lo, hi - lo)
  }
  return cur
}

/-- Input of `lpEmitEncCsr`. -/
structure EmitEncCsrInput where
  ps : List (List ℕ)
  j0 : ℕ
  ls : List (List ℕ)

/-- Specification of `lpEmitEncCsr`. -/
def lpEmitEncCsrSpec (w : ℕ) : Spec EmitEncCsrInput where
  pre := fun x args =>
    ⨆ (pOut : ℕ) (pFlat : ℕ) (pOffs : ℕ),
      let offs := csrListOffs x.ls
      ⌜args = [pOut, x.j0, partStart x.ps x.j0, pFlat, pOffs, x.ls.length] ∧
        x.j0 + x.ls.length ≤ x.ps.length ∧
        (∀ i (hi : i < x.ls.length), x.ps.getD (x.j0 + i) [] = x.ls[i]'hi) ∧
        pOut + (encParts x.ps).length < 2 ^ w ∧ pFlat + x.ls.flatten.length < 2 ^ w ∧
        pOffs + offs.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pFlat x.ls.flatten * Assn.list pOffs offs *
      Assn.list pOut (l131EncHdrPref x.ps x.j0) *
      Assn.list (pOut + (x.ps.length + 2)) (x.ps.take x.j0).flatten *
      Assn.free (pOut + partStart x.ps x.j0) ((encParts x.ps).length - partStart x.ps x.j0)
  post := fun x args ret =>
    ⨆ (pOut : ℕ) (pFlat : ℕ) (pOffs : ℕ),
      let offs := csrListOffs x.ls
      ⌜args = [pOut, x.j0, partStart x.ps x.j0, pFlat, pOffs, x.ls.length] ∧
        ret = partStart x.ps (x.j0 + x.ls.length)⌝ *
      Assn.list pFlat x.ls.flatten * Assn.list pOffs offs *
      Assn.list pOut (l131EncHdrPref x.ps (x.j0 + x.ls.length)) *
      Assn.list (pOut + (x.ps.length + 2)) (x.ps.take (x.j0 + x.ls.length)).flatten *
      Assn.free (pOut + partStart x.ps (x.j0 + x.ls.length))
        ((encParts x.ps).length - partStart x.ps (x.j0 + x.ls.length))

/-- Cost of `lpEmitEncCsr`: `45 * ls.flatten.length + 120 * ls.length + 40`. -/
def lpEmitEncCsrCost (ls : List (List ℕ)) : ℕ :=
  45 * ls.flatten.length + 120 * ls.length + 40

end

set_option maxHeartbeats 4000000 in
public theorem lpEmitEncCsr_meets {w : ℕ} {p : Program} {fn emitPart : ℕ}
    (hp : p.procs[fn]? = some (lpEmitEncCsr emitPart))
    (hpart : Meets w p emitPart ((lpEmitEncPartSpec w).withCost fun x _ => lpEmitEncPartCost x.len)) :
    Meets w p fn ((lpEmitEncCsrSpec w).withCost fun x _ => lpEmitEncCsrCost x.ls) := by
  sep_enter x with hlen hget hpOut hpFlat hpOffs hw1
  rcases x with ⟨ps, j0, ls⟩
  dsimp only [lpEmitEncCsrCost] at *
  wr_set offs := csrListOffs ls with hoffsdef
  have hoffsL : offs.length = ls.length + 1 := by simp [offs, csrListOffs]
  sep_words
  sep_step
  sep_apply (show Assn.list pOut (l131EncHdrPref ps j0) *
      Assn.list (pOut + (ps.length + 2)) (ps.take j0).flatten *
      Assn.free (pOut + partStart ps j0) ((encParts ps).length - partStart ps j0) =
      Assn.list pOut (l131EncHdrPref ps (j0 + 0)) *
      Assn.list (pOut + (ps.length + 2)) (ps.take (j0 + 0)).flatten *
      Assn.free (pOut + partStart ps (j0 + 0)) ((encParts ps).length - partStart ps (j0 + 0)) by
    simp)
  have h0 : (ls.drop 0).flatten.length = ls.flatten.length := by simp
  sep_for (fun i (st : ℕ × ℕ) =>
    ⟨[pOut, j0, partStart ps j0, pFlat, pOffs, ls.length, partStart ps (j0 + i), i, st.1, st.2],
     i ≤ ls.length,
     45 * (ls.drop i).flatten.length + 105 * (ls.length - i) + 20,
     [Assn.list pFlat ls.flatten, Assn.list pOffs offs,
      Assn.list pOut (l131EncHdrPref ps (j0 + i)),
      Assn.list (pOut + (ps.length + 2)) (ps.take (j0 + i)).flatten,
      Assn.free (pOut + partStart ps (j0 + i)) ((encParts ps).length - partStart ps (j0 + i))]⟩)
    with ⟨lo0, hi0⟩
  · have hi_lt : i < ls.length := by wr_omega
    have hslice := lpCsr_flatten_slice ls hi_lt
    wr_set loV := offs[i]'(by wr_omega) with hlodef
    wr_set hiV := offs[i + 1]'(by wr_omega) with hhidef
    have hlo_le : loV ≤ hiV := hslice.1
    have hhi_le : hiV ≤ ls.flatten.length := hslice.2.1
    have hsub : hiV - loV = (ls[i]'hi_lt).length := hslice.2.2.1
    have hdrop : (ls.drop i).flatten.length = (ls[i]'hi_lt).length + (ls.drop (i + 1)).flatten.length := by
      rw [← List.cons_getElem_drop_succ (h := hi_lt), List.flatten_cons, List.length_append]
    have hpsL : ps.length + 2 ≤ (encParts ps).length := by rw [encParts_length]; wr_omega
    sep_step
    sep_step; subst hi
    have hcur_eq : j0 + i + 1 = j0 + (i + 1) := by wr_omega
    have hpeq : (ls.flatten.drop loV).take (hiV - loV) = ps.getD (j0 + i) [] := by
      rw [hget i hi_lt]; exact hslice.2.2.2
    sep_step from (⟨ps, j0 + i, ls.flatten, loV, hiV - loV⟩ : EmitEncPartInput)
    simp only [hcur_eq, lpEmitEncPartCost] at *; sep_entail
  · sep_run

/-! ## 3. `lpEmitEncFixed` -/

@[expose] public section

/-- Emit `cnt` fixed-length lists of length `stride` from flat buffer `pFlat` as parts
`j0 .. j0 + cnt - 1` of `encParts ps`, returning `partStart ps (j0 + cnt)`. -/
wram_def lpEmitEncFixed (emitPart : ℕ) (pOut, j0, cur0, pFlat, cnt, stride) {
  cur := cur0
  off := 0
  for i in 0 .. cnt {
    cur := emitPart(pOut, j0 + i, cur, pFlat, off, stride)
    off := off + stride
  }
  return cur
}

/-- Input of `lpEmitEncFixed`. -/
structure EmitEncFixedInput where
  ps : List (List ℕ)
  j0 : ℕ
  ls : List (List ℕ)
  stride : ℕ

/-- Specification of `lpEmitEncFixed`. -/
def lpEmitEncFixedSpec (w : ℕ) : Spec EmitEncFixedInput where
  pre := fun x args =>
    ⨆ (pOut : ℕ) (pFlat : ℕ),
      ⌜args = [pOut, x.j0, partStart x.ps x.j0, pFlat, x.ls.length, x.stride] ∧
        x.j0 + x.ls.length ≤ x.ps.length ∧
        (∀ y ∈ x.ls, y.length = x.stride) ∧
        (∀ i (hi : i < x.ls.length), x.ps.getD (x.j0 + i) [] = x.ls[i]'hi) ∧
        pOut + (encParts x.ps).length < 2 ^ w ∧ pFlat + x.ls.flatten.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pFlat x.ls.flatten *
      Assn.list pOut (l131EncHdrPref x.ps x.j0) *
      Assn.list (pOut + (x.ps.length + 2)) (x.ps.take x.j0).flatten *
      Assn.free (pOut + partStart x.ps x.j0) ((encParts x.ps).length - partStart x.ps x.j0)
  post := fun x args ret =>
    ⨆ (pOut : ℕ) (pFlat : ℕ),
      ⌜args = [pOut, x.j0, partStart x.ps x.j0, pFlat, x.ls.length, x.stride] ∧
        ret = partStart x.ps (x.j0 + x.ls.length)⌝ *
      Assn.list pFlat x.ls.flatten *
      Assn.list pOut (l131EncHdrPref x.ps (x.j0 + x.ls.length)) *
      Assn.list (pOut + (x.ps.length + 2)) (x.ps.take (x.j0 + x.ls.length)).flatten *
      Assn.free (pOut + partStart x.ps (x.j0 + x.ls.length))
        ((encParts x.ps).length - partStart x.ps (x.j0 + x.ls.length))

/-- Cost of `lpEmitEncFixed`: `45 * ls.flatten.length + 120 * ls.length + 40`. -/
def lpEmitEncFixedCost (ls : List (List ℕ)) : ℕ :=
  45 * ls.flatten.length + 120 * ls.length + 40

end

set_option maxHeartbeats 4000000 in
public theorem lpEmitEncFixed_meets {w : ℕ} {p : Program} {fn emitPart : ℕ}
    (hp : p.procs[fn]? = some (lpEmitEncFixed emitPart))
    (hpart : Meets w p emitPart ((lpEmitEncPartSpec w).withCost fun x _ => lpEmitEncPartCost x.len)) :
    Meets w p fn ((lpEmitEncFixedSpec w).withCost fun x _ => lpEmitEncFixedCost x.ls) := by
  sep_enter x with hlen hstr hget hpOut hpFlat hw1
  rcases x with ⟨ps, j0, ls, stride⟩
  dsimp only [lpEmitEncFixedCost] at *
  have hflatL : ls.flatten.length = ls.length * stride := lpFixed_flatten_length ls stride hstr
  have hpsL : ps.length + 2 ≤ (encParts ps).length := by rw [encParts_length]; wr_omega
  sep_words
  sep_step
  sep_step
  sep_apply (show Assn.list pOut (l131EncHdrPref ps j0) *
      Assn.list (pOut + (ps.length + 2)) (ps.take j0).flatten *
      Assn.free (pOut + partStart ps j0) ((encParts ps).length - partStart ps j0) =
      Assn.list pOut (l131EncHdrPref ps (j0 + 0)) *
      Assn.list (pOut + (ps.length + 2)) (ps.take (j0 + 0)).flatten *
      Assn.free (pOut + partStart ps (j0 + 0)) ((encParts ps).length - partStart ps (j0 + 0)) by
    simp)
  sep_for (fun i =>
    ⟨[pOut, j0, partStart ps j0, pFlat, ls.length, stride, partStart ps (j0 + i), i * stride, i],
     i ≤ ls.length,
     45 * (ls.flatten.length - i * stride) + 105 * (ls.length - i) + 20,
     [Assn.list pFlat ls.flatten,
      Assn.list pOut (l131EncHdrPref ps (j0 + i)),
      Assn.list (pOut + (ps.length + 2)) (ps.take (j0 + i)).flatten,
      Assn.free (pOut + partStart ps (j0 + i)) ((encParts ps).length - partStart ps (j0 + i))]⟩)
  · have hi : i < ls.length := by wr_omega
    have hmul : i * stride + stride ≤ ls.flatten.length := by
      rw [hflatL, show i * stride + stride = (i + 1) * stride by rw [Nat.succ_mul]]
      exact Nat.mul_le_mul_right stride hi
    have hslice : (ls.flatten.drop (i * stride)).take stride = ps.getD (j0 + i) [] := by
      rw [hget i hi]; exact lpFixed_flatten_slice ls stride hstr hi
    have hcur_eq : j0 + i + 1 = j0 + (i + 1) := by wr_omega
    sep_step from (⟨ps, j0 + i, ls.flatten, i * stride, stride⟩ : EmitEncPartInput)
    rw [hcur_eq] at hcur ⊢
    sep_step
    have hoff_eq : i * stride + stride = (i + 1) * stride := by rw [Nat.succ_mul]
    have hoffZ : ((i + 1 : ℕ) : ℤ) * (stride : ℤ) = (i : ℤ) * (stride : ℤ) + (stride : ℤ) := by
      push_cast; ring
    dsimp only [lpEmitEncPartCost]
    rw [hoffZ]; wr_omega
  · sep_run

end MinorDecomp
