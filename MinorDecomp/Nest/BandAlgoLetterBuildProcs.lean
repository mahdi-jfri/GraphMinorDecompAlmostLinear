module

public import MinorDecomp.Nest.BandAlgoLetterBuildMath
public import MinorDecomp.Surface.PasteMain
public import WordRAM.Sep.Spec
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-Time Word-RAM Building Blocks for the letter build (`BandAlgoLetterBuildProcs`)

Implements and verifies five deterministic linear-time Word-RAM procedures for the letter build of
Lemma 10.7 (`lem:band-step`), reusing `pcMark`, `pcRank`, `pcEmitMap`, and
`pcLocate` from `MinorDecomp/Surface/Paste*.lean`:

1. `lbCopySlice`: copies a slice `(src.drop off).take len` to `pDst` (`O(len + 1)`).
2. `lbRemapFlags`: in-place remaps an array of `cnt` flag indices through a rank table `rk` with
   offset `addOff` (`O(cnt + 1)`), computing `pasteInLN` (`addOff = 0`) and `pasteInRN`
   (`addOff = n1`).
3. `lbSimplePaste`: glues two encoded `NodeMap`s `(M₁, x₁)` and `(M₂, x₂)` along simple faces of
   equal length `m`, writing `(NodeMap.pasteN M₁ M₂ x₁ x₂ h1 h2 hL hS₂).encode` to `pOut` and
   leaving the rank tables `rk1`, `rk2` live in workspace (`O(F₁ + F₂ + 1)`).
4. `lbFillHostHole`: serializes `(letterFillHostDet H holeIdx Vh Eh).encode` directly from
   `H.encode`, `Vh`, and `Eh` (`O(|H.encode| + |Vh| + |Eh| + 1)`).
5. `lbEmitEncParts5`: serializes `encParts [W0, W1, W2, W3, W4]` (which is `lemma107Words Zl B
   vEmb eEmb cyl'`) (`O(l0 + l1 + l2 + l3 + l4 + 1)`).
-/

namespace MinorDecomp.Nest

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp

/-! ## Helper Lemmas -/

private lemma free_split_le (p a b : ℕ) (hab : a ≤ b) :
    Assn.free p b = Assn.free p a * Assn.free (p + a) (b - a) := by
  have hrep : List.replicate b 0 = List.replicate a 0 ++ List.replicate (b - a) 0 := by
    rw [← List.replicate_add, Nat.add_sub_cancel' hab]
  rw [Assn.free, Assn.free, Assn.free, hrep, Assn.list_append, List.length_replicate]

private lemma free_one_eq (p : ℕ) : Assn.free p 1 = (p ↦ 0) := by
  simp [Assn.free]

private lemma list_set_pref_at {D pref : List ℕ} {i v : ℕ}
    (hpref : pref.length = i) (hi : i < D.length) :
    (pref ++ D.drop i).set i v = (pref ++ [v]) ++ D.drop (i + 1) := by
  rw [List.set_append, ite_eq_right (by wr_omega), hpref, Nat.sub_self,
    List.drop_eq_getElem_cons hi, List.set_cons_zero]
  simp [List.append_assoc]

private lemma nodeMap_encode_eq_tabs (M : NodeMap) :
    M.encode = [M.F] ++ tab M.F M.t0N ++ tab M.F M.t1N ++ tab M.F M.t2N ++ tab M.F M.labN := by
  unfold NodeMap.encode Map.encode
  have ht0 : (List.ofFn fun z : Fin M.F => (M.t0 z).1) = tab M.F M.t0N := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [tab, Map.t0N, show i < M.F by simpa using h1]
  have ht1 : (List.ofFn fun z : Fin M.F => (M.t1 z).1) = tab M.F M.t1N := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [tab, Map.t1N, show i < M.F by simpa using h1]
  have ht2 : (List.ofFn fun z : Fin M.F => (M.t2 z).1) = tab M.F M.t2N := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [tab, Map.t2N, show i < M.F by simpa using h1]
  have hlb : (List.ofFn fun z : Fin M.F => labCode (M.lab z)) = tab M.F M.labN := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [tab, NodeMap.labN, show i < M.F by simpa using h1]
  rw [ht0, ht1, ht2, hlb]
  simp [List.append_assoc]

private lemma nodeMap_encode_split (pM : ℕ) (M : NodeMap) :
    Assn.list pM M.encode =
      (pM ↦ M.F) *
      Assn.list (pM + 1) (tab M.F M.t0N) *
      Assn.list (pM + 1 + M.F) (tab M.F M.t1N) *
      Assn.list (pM + 1 + M.F + M.F) (tab M.F M.t2N) *
      Assn.list (pM + 1 + M.F + M.F + M.F) (tab M.F M.labN) := by
  rw [nodeMap_encode_eq_tabs M]
  simp only [Assn.list_append, Assn.list_singleton, List.length_append, surf_length_tab,
    List.length_singleton, Nat.add_assoc]

private lemma closed_two_mul_faceLength_le (M : Map) (hM : M.IsClosed) (x : Fin M.F) :
    2 * M.faceLength x ≤ M.F := by
  have hcard : Nat.card { z : Fin M.F // M.SameFace x z } = 2 * M.faceLength x := by
    rw [← Nat.card_congr (Map.faceFlagsEquiv hM x), Nat.card_prod, Nat.card_fin,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    wr_omega
  have hle : Nat.card { z : Fin M.F // M.SameFace x z } ≤ Nat.card (Fin M.F) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [hcard, Nat.card_fin] at hle
  exact hle

private lemma surfSide_bounded_of_closed (M : NodeMap) (_hM : M.IsClosed) (x : Fin M.F)
    {m : ℕ} (hL : M.faceLength x = m) {K₂ : ℕ} (h2m : 2 * m ≤ K₂) :
    (surfSide M x.1 m M.F).Bounded K₂ := by
  have hFpos : 0 < M.F := Nat.lt_of_le_of_lt (Nat.zero_le _) x.2
  refine ⟨surf_t0N_le M.toMap, surf_t1N_le M.toMap, fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · dsimp only [surfSide]
    unfold Map.t2N
    split_ifs with h
    · exact (M.t2 ⟨z, h⟩).2
    · exact hFpos
  · unfold surfSide surfWalkAt surfWalkUpTo
    dsimp only
    rw [dite_eq_left x.2]
    split_ifs
    · exact (M.faceAt x z).2
    · exact hFpos
  · dsimp only [surfSide]
    split_ifs with h
    · exact (surfCount_le _ z).trans h
    · wr_omega
  · dsimp only [surfSide]
    unfold surfMarkAt
    rw [dite_eq_left x.2]
    unfold surfMarkUpTo
    split_ifs with hex
    · have hfc : M.faceCode x z < 2 * m := by
        rw [← hL]
        unfold Map.faceCode
        split_ifs with h
        · exact (Nat.find_spec h).1
        · obtain ⟨c, hc, _⟩ := hex
          wr_omega
      change M.faceCode x z + 1 ≤ K₂
      wr_omega
    · wr_omega

private lemma cell_encode_eq (c : Cell) :
    c.encode = [c.ports.length] ++ c.ports ++ [c.verts.length] ++ c.verts ++
      [c.edges.length] ++ c.edges ++ [c.face] := by
  simp [Cell.encode, encList, List.append_assoc]

private lemma cell_encode_length (c : Cell) :
    c.encode.length = c.ports.length + c.verts.length + c.edges.length + 4 := by
  rw [cell_encode_eq]
  simp only [List.length_append, List.length_singleton]
  wr_omega

private lemma rendition_encode_split (H : Rendition) :
    H.encode = H.map.encode ++ [H.outer, H.cells.length] ++ H.cells.flatMap Cell.encode ++
      [H.center] := by
  simp [Rendition.encode, List.append_assoc]

private lemma rendition_encode_cells_split (H : Rendition) (idx : Fin H.cells.length) :
    H.cells.flatMap Cell.encode =
      (H.cells.take idx.1).flatMap Cell.encode ++
      H.cells[idx].encode ++
      (H.cells.drop (idx.1 + 1)).flatMap Cell.encode := by
  have h1 : H.cells = H.cells.take idx.1 ++ [H.cells[idx]] ++ H.cells.drop (idx.1 + 1) := by
    have hdrop : H.cells.drop idx.1 = H.cells[idx] :: H.cells.drop (idx.1 + 1) :=
      List.drop_eq_getElem_cons idx.2
    conv_lhs => rw [← List.take_append_drop idx.1 H.cells, hdrop]
    simp
  conv_lhs => rw [h1]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc]

private lemma letterFillHostDet_encode_eq (H : Rendition) (idx : Fin H.cells.length)
    (Vh Eh : List ℕ) :
    let c := H.cells[idx]
    let cNew : Cell := ⟨c.ports, Vh, Eh, c.face⟩
    (letterFillHostDet H idx.1 Vh Eh).encode =
      H.map.encode ++ [H.outer, H.cells.length] ++
      (H.cells.take idx.1).flatMap Cell.encode ++
      cNew.encode ++
      (H.cells.drop (idx.1 + 1)).flatMap Cell.encode ++
      [idx.1] := by
  intro c cNew
  have hset : H.cells.set idx.1 cNew =
      H.cells.take idx.1 ++ [cNew] ++ H.cells.drop (idx.1 + 1) := by
    rw [List.set_eq_take_cons_drop _ idx.2]
    simp [List.append_assoc]
  have hc_getD : H.cells.getD idx.1 ⟨[], [], [], 0⟩ = c := List.getD_eq_getElem _ _ idx.2
  simp only [letterFillHostDet, Rendition.encode, hc_getD, List.length_set]
  rw [show (⟨c.ports, Vh, Eh, c.face⟩ : Cell) = cNew from rfl, hset]
  simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc, List.cons_append,
    List.nil_append]

/-! ## 1. `lbCopySlice`: Copy a Contiguous Slice in `O(len + 1)` -/

@[expose] public section

/-- Copy `len` words starting at `pSrc + off` into `pDst`, returning `len`. -/
wram_def lbCopySlice (pSrc, off, len, pDst) {
  for i in 0 .. len {
    v := mem[pSrc + off + i]
    mem[pDst + i] := v
  }
  return len
}

structure CopySliceInput where
  src : List ℕ
  off : ℕ
  len : ℕ

def lbCopySliceSpec (w : ℕ) : Spec CopySliceInput where
  pre := fun x args =>
    ⨆ (pSrc : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, x.off, x.len, pDst] ∧
        x.off + x.len ≤ x.src.length ∧
        pSrc + x.src.length < 2 ^ w ∧
        pDst + x.len < 2 ^ w ∧
        1 < 2 ^ w⌝ *
      Assn.list pSrc x.src * Assn.free pDst x.len
  post := fun x args ret =>
    ⨆ (pSrc : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, x.off, x.len, pDst] ∧ ret = x.len⌝ *
      Assn.list pSrc x.src * Assn.list pDst ((x.src.drop x.off).take x.len)

def lbCopySliceCost (len : ℕ) : ℕ := 80 * len + 30

end

public theorem lbCopySlice_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some lbCopySlice) :
    Meets w p f ((lbCopySliceSpec w).withCost fun x _ => lbCopySliceCost x.len) := by
  sep_enter x with hle hpSrc hpDst hw
  dsimp only [lbCopySliceCost]
  let sl := (x.src.drop x.off).take x.len
  have hslL : sl.length = x.len := by simp [sl]; wr_omega
  let D := List.replicate x.len 0
  have hDlen : D.length = x.len := List.length_replicate
  let pref (k : ℕ) := sl.take k ++ D.drop k
  have hinit : Assn.free pDst x.len = Assn.list pDst (pref 0) := by simp [Assn.free, pref, D]
  sep_apply hinit
  sep_for (fun i (st : ℕ) =>
    ⟨[pSrc, x.off, x.len, pDst, i, st],
     i ≤ x.len,
     60 * (x.len - i) + 12,
     [Assn.list pSrc x.src, Assn.list pDst (pref i)]⟩) with v0
  · have hi : i < x.len := by wr_omega
    have hsi : x.off + i < x.src.length := by wr_omega
    have hsl_get : sl[i]'(by wr_omega) = x.src[x.off + i]'hsi := by
      simp [sl, List.getElem_take, List.getElem_drop]
    have hprefL : (pref i).length = x.len := by simp [pref, hslL, hDlen]; wr_omega
    sep_step; subst v
    have hset : (pref i).set i (x.src[x.off + i]'hsi) = pref (i + 1) := by
      have h1 := list_set_pref_at (D := D) (pref := sl.take i) (i := i)
        (v := x.src[x.off + i]'hsi) (by simp [hslL]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [show pref i = _ from rfl, h1]; congr 1
      rw [List.take_succ_eq_append_getElem (by wr_omega), hsl_get]
    sep_step
  · have hfin : pref x.len = sl := by simp [pref, hslL, D]
    rw [hfin]
    sep_step

/-! ## 2. `lbRemapFlags`: In-Place Flag Remapping Through a Rank Table in `O(cnt + 1)` -/

@[expose] public section

/-- Remap `cnt` flag indices stored at `pFlags` in place via `addOff + rk[f]`, returning `0`. -/
wram_def lbRemapFlags (pFlags, cnt, pRk, addOff) {
  for i in 0 .. cnt {
    f := mem[pFlags + i]
    nf := mem[pRk + f]
    mem[pFlags + i] := addOff + nf
  }
  return 0
}

structure RemapFlagsInput where
  fs : List ℕ
  rk : List ℕ
  addOff : ℕ

def lbRemapFlagsSpec (w : ℕ) : Spec RemapFlagsInput where
  pre := fun x args =>
    ⨆ (pFlags : ℕ) (pRk : ℕ),
      ⌜args = [pFlags, x.fs.length, pRk, x.addOff] ∧
        (∀ f ∈ x.fs, f < x.rk.length ∧ x.addOff + x.rk.getD f 0 < 2 ^ w) ∧
        pFlags + x.fs.length < 2 ^ w ∧
        pRk + x.rk.length < 2 ^ w ∧
        1 < 2 ^ w⌝ *
      Assn.list pFlags x.fs * Assn.list pRk x.rk
  post := fun x args ret =>
    ⨆ (pFlags : ℕ) (pRk : ℕ),
      ⌜args = [pFlags, x.fs.length, pRk, x.addOff] ∧ ret = 0⌝ *
      Assn.list pFlags (x.fs.map fun f => x.addOff + x.rk.getD f 0) * Assn.list pRk x.rk

def lbRemapFlagsCost (cnt : ℕ) : ℕ := 100 * cnt + 30

end

public theorem lbRemapFlags_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lbRemapFlags) :
    Meets w p fn ((lbRemapFlagsSpec w).withCost fun x _ => lbRemapFlagsCost x.fs.length) := by
  sep_enter x with hbd hpFlags hpRk hw
  dsimp only [lbRemapFlagsCost]
  let out := x.fs.map fun f => x.addOff + x.rk.getD f 0
  have houtL : out.length = x.fs.length := List.length_map _
  let pref (k : ℕ) := out.take k ++ x.fs.drop k
  have hinit : Assn.list pFlags x.fs = Assn.list pFlags (pref 0) := by simp [pref]
  sep_apply hinit
  sep_for (fun i (st : ℕ × ℕ) =>
    ⟨[pFlags, x.fs.length, pRk, x.addOff, i, st.1, st.2],
     i ≤ x.fs.length,
     80 * (x.fs.length - i) + 12,
     [Assn.list pFlags (pref i), Assn.list pRk x.rk]⟩) with st
  · have hi : i < x.fs.length := by wr_omega
    have hprefL : (pref i).length = x.fs.length := by simp [pref, houtL]; wr_omega
    have hget : (pref i)[i]'(by wr_omega) = x.fs[i]'hi := by
      have htL : (out.take i).length = i := by simp [houtL]; wr_omega
      dsimp only [pref]
      rw [List.getElem_append_right (by wr_omega)]
      simp [htL]
    obtain ⟨hflt, hfsum⟩ := hbd (x.fs[i]'hi) (List.getElem_mem hi)
    have hrk_get : x.rk[x.fs[i]'hi]'hflt = x.rk.getD (x.fs[i]'hi) 0 :=
      (List.getD_eq_getElem x.rk 0 hflt).symm
    sep_step; rw [hget] at hf; subst f
    sep_step; rw [hrk_get] at hnf; subst nf
    have hset : (pref i).set i (x.addOff + x.rk.getD (x.fs[i]'hi) 0) = pref (i + 1) := by
      have h1 := list_set_pref_at (D := x.fs) (pref := out.take i) (i := i)
        (v := x.addOff + x.rk.getD (x.fs[i]'hi) 0) (by simp [houtL]; wr_omega) hi
      rw [show pref i = _ from rfl, h1]; congr 1
      rw [List.take_succ_eq_append_getElem (by wr_omega)]
      simp [out]
    sep_step
  · have hfin : pref x.fs.length = out := by simp [pref, houtL]
    rw [hfin]
    sep_step

/-! ## 3. `lbSimplePaste`: Simple-Face Paste Emitting `(NodeMap.pasteN ...).encode` -/

@[expose] public section

/-- Glue two encoded `NodeMap`s at `pM1` and `pM2` along simple faces `(x1, x2)` of length `m`,
using workspace `pWk` of size `3 * F1 + 3 * F2 + 2`, writing `(NodeMap.pasteN ...).encode` into
`pOut` and returning its length. Leaves rank tables `rk1` at `pWk + 2 * F1` and `rk2` at
`pWk + 3 * F1 + 1 + 2 * F2`. -/
wram_def lbSimplePaste (markP rankP emitMapP : ℕ) (pM1, x1, pM2, x2, m, pWk, pOut) {
  f1 := mem[pM1]
  f2 := mem[pM2]
  mk1 := pWk
  wl1 := mk1 + f1
  rk1 := wl1 + f1
  mk2 := rk1 + f1 + 1
  wl2 := mk2 + f2
  rk2 := wl2 + f2
  t1 := markP(pM1 + 1, pM1 + 1 + f1, x1, m, mk1, wl1)
  n1 := rankP(mk1, f1, rk1)
  t2 := markP(pM2 + 1, pM2 + 1 + f2, x2, m, mk2, wl2)
  n2 := rankP(mk2, f2, rk2)
  k := emitMapP(pM1 + 1, mk1, wl1, rk1, f1, pM2 + 1, mk2, wl2, rk2, f2, n1, n2, pOut, 0)
  return k
}

structure SimplePasteInput where
  M₁ : NodeMap
  M₂ : NodeMap
  x₁ : Fin M₁.F
  x₂ : Fin M₂.F
  h1 : M₁.IsClosed
  h2 : M₂.IsClosed
  hL : M₁.faceLength x₁ = M₂.faceLength x₂
  hS₁ : M₁.IsSimpleFace x₁
  hS₂ : M₂.IsSimpleFace x₂
  r : ℕ

def lbSimplePasteSpec (w : ℕ) : Spec SimplePasteInput where
  pre := fun x args =>
    ⨆ (pM1 : ℕ) (pM2 : ℕ) (pWk : ℕ) (pOut : ℕ),
      ⌜args = [pM1, x.x₁.1, pM2, x.x₂.1, x.M₁.faceLength x.x₁, pWk, pOut] ∧
        1 + 4 * (x.M₁.F + x.M₂.F) ≤ x.r ∧
        pM1 + 1 + 4 * x.M₁.F < 2 ^ w ∧
        pM2 + 1 + 4 * x.M₂.F < 2 ^ w ∧
        pWk + 3 * x.M₁.F + 3 * x.M₂.F + 2 < 2 ^ w ∧
        pOut + x.r < 2 ^ w ∧
        2 * (x.M₁.F + x.M₂.F) + 2 < 2 ^ w ∧
        1 < 2 ^ w⌝ *
      Assn.list pM1 x.M₁.encode *
      Assn.list pM2 x.M₂.encode *
      Assn.free pWk (3 * x.M₁.F + 3 * x.M₂.F + 2) *
      Assn.free pOut x.r
  post := fun x args ret =>
    let P := NodeMap.pasteN x.M₁ x.M₂ x.x₁ x.x₂ x.h1 x.h2 x.hL x.hS₂
    ⨆ (pM1 : ℕ) (pM2 : ℕ) (pWk : ℕ) (pOut : ℕ),
      ⌜args = [pM1, x.x₁.1, pM2, x.x₂.1, x.M₁.faceLength x.x₁, pWk, pOut] ∧
        ret = P.encode.length⌝ *
      Assn.list pM1 x.M₁.encode *
      Assn.list pM2 x.M₂.encode *
      Assn.list pOut (P.encode ++ List.replicate (x.r - P.encode.length) 0) *
      Assn.list pWk (tab x.M₁.F (surfMarkUpTo x.M₁.toMap x.x₁ (x.M₁.faceLength x.x₁))) *
      Assn.list (pWk + x.M₁.F) (tab x.M₁.F (surfWalkUpTo x.M₁.toMap x.x₁ (x.M₁.faceLength x.x₁))) *
      Assn.list (pWk + 2 * x.M₁.F) (tab (x.M₁.F + 1) (NodeMap.pasteInLN x.M₁ x.x₁)) *
      Assn.list (pWk + 3 * x.M₁.F + 1) (tab x.M₂.F (surfMarkUpTo x.M₂.toMap x.x₂ (x.M₂.faceLength x.x₂))) *
      Assn.list (pWk + 3 * x.M₁.F + 1 + x.M₂.F)
        (tab x.M₂.F (surfWalkUpTo x.M₂.toMap x.x₂ (x.M₂.faceLength x.x₂))) *
      Assn.list (pWk + 3 * x.M₁.F + 1 + 2 * x.M₂.F)
        (tab (x.M₂.F + 1) fun z => if z ≤ x.M₂.F then surfCount (x.M₂.outFace x.x₂) z else 0)

def lbSimplePasteCost (F1 F2 : ℕ) : ℕ := 600 * (F1 + F2) + 500

end

set_option maxHeartbeats 1200000 in
public theorem lbSimplePaste_meets {w : ℕ} {p : Program} {f markP rankP emitMapP : ℕ}
    (hp : p.procs[f]? = some (lbSimplePaste markP rankP emitMapP))
    (hMark : Meets w p markP ((pcMarkSpec w).withCost fun x _ => 80 * x.1.faceLength x.2.2 + 20))
    (hRank : Meets w p rankP ((pcRankSpec w).withCost fun x _ => 40 * x.2.2 + 30))
    (hEmit : Meets w p emitMapP ((pcEmitMapSpec w).withCost fun x _ => 300 * (x.1.K + x.2.1.K) + 300)) :
    Meets w p f ((lbSimplePasteSpec w).withCost fun x _ => lbSimplePasteCost x.M₁.F x.M₂.F) := by
  sep_enter x with hr hpM1 hpM2 hpWk hpOut hFbound hw1
  dsimp only [lbSimplePasteCost]
  wr_set F1 := x.M₁.F
  wr_set F2 := x.M₂.F
  wr_set m := x.M₁.faceLength x.x₁
  have h2m1 : 2 * m ≤ F1 := closed_two_mul_faceLength_le x.M₁.toMap x.h1 x.x₁
  have h2m2 : 2 * m ≤ F2 := by
    have := closed_two_mul_faceLength_le x.M₂.toMap x.h2 x.x₂
    have hL := x.hL
    dsimp only [m, F2] at *
    wr_omega
  -- Split `M₁.encode`, `M₂.encode`, and workspace `pWk`:
  sep_apply (nodeMap_encode_split pM1 x.M₁)
  sep_apply (nodeMap_encode_split pM2 x.M₂)
  have hwk_split : Assn.free pWk (3 * F1 + 3 * F2 + 2) =
      Assn.free pWk F1 * Assn.free (pWk + F1) F1 * Assn.free (pWk + F1 + F1) (F1 + 1) *
      Assn.free (pWk + F1 + F1 + F1 + 1) F2 *
      Assn.free (pWk + F1 + F1 + F1 + 1 + F2) F2 *
      Assn.free (pWk + F1 + F1 + F1 + 1 + F2 + F2) (F2 + 1) := by
    rw [free_split_le pWk F1 (3 * F1 + 3 * F2 + 2) (by wr_omega)]
    rw [free_split_le (pWk + F1) F1 (3 * F1 + 3 * F2 + 2 - F1) (by wr_omega)]
    rw [free_split_le (pWk + F1 + F1) (F1 + 1) (3 * F1 + 3 * F2 + 2 - F1 - F1) (by wr_omega)]
    rw [free_split_le (pWk + F1 + F1 + (F1 + 1)) F2 (3 * F1 + 3 * F2 + 2 - F1 - F1 - (F1 + 1)) (by wr_omega)]
    rw [free_split_le (pWk + F1 + F1 + (F1 + 1) + F2) F2 (3 * F1 + 3 * F2 + 2 - F1 - F1 - (F1 + 1) - F2) (by wr_omega)]
    have hrem : 3 * F1 + 3 * F2 + 2 - F1 - F1 - (F1 + 1) - F2 - F2 = F2 + 1 := by wr_omega
    rw [hrem]
    simp only [mul_assoc]
    rfl
  sep_apply hwk_split
  sep_step; try subst f1
  sep_step; try subst f2
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step from (⟨x.M₁.toMap, F1, x.x₁⟩ : (M : Map) × ℕ × Fin M.F)
  sep_step from (surfMarkUpTo x.M₁.toMap x.x₁ m, F1, F1)
  try subst n1
  sep_step from (⟨x.M₂.toMap, F2, x.x₂⟩ : (M : Map) × ℕ × Fin M.F)
  sep_step from (surfMarkUpTo x.M₂.toMap x.x₂ (x.M₂.faceLength x.x₂), F2, F2)
  try subst n2
  subst wl1 rk1 mk2 wl2 rk2
  -- Align `surfMarkUpTo`/`surfWalkUpTo` with `surfSide`:
  have hmk1_eq : surfMarkUpTo x.M₁.toMap x.x₁ m = surfMarkAt x.M₁.toMap x.x₁.1 m := by
    funext u; simp [surfMarkAt, x.x₁.2]
  have hwl1_eq : surfWalkUpTo x.M₁.toMap x.x₁ m = surfWalkAt x.M₁.toMap x.x₁.1 m := by
    funext u; simp [surfWalkAt, x.x₁.2]
  have hmk2_eq : surfMarkUpTo x.M₂.toMap x.x₂ (x.M₂.faceLength x.x₂) = surfMarkAt x.M₂.toMap x.x₂.1 m := by
    funext u; simp [surfMarkAt, x.x₂.2, h_3]
  have hwl2_eq : surfWalkUpTo x.M₂.toMap x.x₂ (x.M₂.faceLength x.x₂) = surfWalkAt x.M₂.toMap x.x₂.1 m := by
    funext u; simp [surfWalkAt, x.x₂.2, h_3]
  wr_set s1 := surfSide x.M₁ x.x₁.1 m F1
  wr_set s2 := surfSide x.M₂ x.x₂.1 m F2
  wr_set n1v := surfCount (fun u => surfMarkAt x.M₁.toMap x.x₁.1 m u == 0) F1
  wr_set n2v := surfCount (fun u => surfMarkAt x.M₂.toMap x.x₂.1 m u == 0) F2
  have hb1 : s1.Bounded F2 := surfSide_bounded_of_closed x.M₁ x.h1 x.x₁ rfl h2m2
  have hb2 : s2.Bounded F1 := surfSide_bounded_of_closed x.M₂ x.h2 x.x₂ x.hL.symm h2m1
  have hn1_le : n1v ≤ F1 := surfCount_le _ F1
  have hn2_le : n2v ≤ F2 := surfCount_le _ F2
  have hout_init : Assn.free pOut x.r = Assn.list pOut ([] ++ List.replicate x.r 0) := by
    simp [Assn.free]
  sep_apply hout_init
  sep_apply (show Assn.list pWk (tab F1 (surfMarkUpTo x.M₁.toMap x.x₁ m)) =
      Assn.list pWk (tab s1.K s1.mr) by dsimp only [s1, surfSide]; rw [hmk1_eq])
  sep_apply (show Assn.list (pWk + F1) (tab F1 (surfWalkUpTo x.M₁.toMap x.x₁ m)) =
      Assn.list (pWk + F1) (tab s1.K s1.wl) by dsimp only [s1, surfSide]; rw [hwl1_eq])
  sep_apply (show Assn.list (pWk + F1 + F1) (tab (F1 + 1) fun z =>
      if z ≤ F1 then surfCount (fun u => surfMarkUpTo x.M₁.toMap x.x₁ m u == 0) z else 0) =
      Assn.list (pWk + F1 + F1) (tab (s1.K + 1) s1.rk) by dsimp only [s1, surfSide]; rw [hmk1_eq])
  sep_apply (show Assn.list (pWk + F1 + F1 + F1 + 1)
      (tab F2 (surfMarkUpTo x.M₂.toMap x.x₂ (x.M₂.faceLength x.x₂))) =
      Assn.list (pWk + F1 + F1 + F1 + 1) (tab s2.K s2.mr) by dsimp only [s2, surfSide]; rw [hmk2_eq])
  sep_apply (show Assn.list (pWk + F1 + F1 + F1 + 1 + F2)
      (tab F2 (surfWalkUpTo x.M₂.toMap x.x₂ (x.M₂.faceLength x.x₂))) =
      Assn.list (pWk + F1 + F1 + F1 + 1 + F2) (tab s2.K s2.wl) by dsimp only [s2, surfSide]; rw [hwl2_eq])
  sep_apply (show Assn.list (pWk + F1 + F1 + F1 + 1 + F2 + F2) (tab (F2 + 1) fun z =>
      if z ≤ F2 then surfCount (fun u => surfMarkUpTo x.M₂.toMap x.x₂ (x.M₂.faceLength x.x₂) u == 0) z else 0) =
      Assn.list (pWk + F1 + F1 + F1 + 1 + F2 + F2) (tab (s2.K + 1) s2.rk) by dsimp only [s2, surfSide]; rw [hmk2_eq])
  sep_apply (show Assn.list (pM1 + 1) (tab F1 x.M₁.t0N) =
      Assn.list (pM1 + 1) (tab s1.K s1.t0) from rfl)
  sep_apply (show Assn.list (pM1 + 1 + F1) (tab F1 x.M₁.t1N) =
      Assn.list (pM1 + 1 + s1.K) (tab s1.K s1.t1) from rfl)
  sep_apply (show Assn.list (pM1 + 1 + F1 + F1) (tab F1 x.M₁.t2N) =
      Assn.list (pM1 + 1 + s1.K + s1.K) (tab s1.K s1.t2) from rfl)
  sep_apply (show Assn.list (pM1 + 1 + F1 + F1 + F1) (tab F1 x.M₁.labN) =
      Assn.list (pM1 + 1 + s1.K + s1.K + s1.K) (tab s1.K s1.lb) from rfl)
  sep_apply (show Assn.list (pM2 + 1) (tab F2 x.M₂.t0N) =
      Assn.list (pM2 + 1) (tab s2.K s2.t0) from rfl)
  sep_apply (show Assn.list (pM2 + 1 + F2) (tab F2 x.M₂.t1N) =
      Assn.list (pM2 + 1 + s2.K) (tab s2.K s2.t1) from rfl)
  sep_apply (show Assn.list (pM2 + 1 + F2 + F2) (tab F2 x.M₂.t2N) =
      Assn.list (pM2 + 1 + s2.K + s2.K) (tab s2.K s2.t2) from rfl)
  sep_apply (show Assn.list (pM2 + 1 + F2 + F2 + F2) (tab F2 x.M₂.labN) =
      Assn.list (pM2 + 1 + s2.K + s2.K + s2.K) (tab s2.K s2.lb) from rfl)
  -- bounds under `s1.K` and `s2.K` for `emitMapP`
  have hs12W : n1v + n2v + s1.K + s2.K < 2 ^ w := by dsimp only [s1, s2, surfSide]; wr_omega
  have hpM1s : pM1 + 1 + 4 * s1.K < 2 ^ w := hpM1
  have hpM2s : pM2 + 1 + 4 * s2.K < 2 ^ w := hpM2
  have hr_s : 1 + 4 * (s1.K + s2.K) ≤ x.r := hr
  sep_step from (s1, s2, n1v, n2v, ([] : List ℕ), x.r)
  try subst k
  sep_apply (show Assn.list (pM1 + 1) (tab s1.K s1.t0) =
      Assn.list (pM1 + 1) (tab F1 x.M₁.t0N) from rfl)
  sep_apply (show Assn.list (pM1 + 1 + s1.K) (tab s1.K s1.t1) =
      Assn.list (pM1 + 1 + F1) (tab F1 x.M₁.t1N) from rfl)
  sep_apply (show Assn.list (pM1 + 1 + s1.K + s1.K) (tab s1.K s1.t2) =
      Assn.list (pM1 + 1 + F1 + F1) (tab F1 x.M₁.t2N) from rfl)
  sep_apply (show Assn.list (pM1 + 1 + s1.K + s1.K + s1.K) (tab s1.K s1.lb) =
      Assn.list (pM1 + 1 + F1 + F1 + F1) (tab F1 x.M₁.labN) from rfl)
  sep_apply (show Assn.list (pM2 + 1) (tab s2.K s2.t0) =
      Assn.list (pM2 + 1) (tab F2 x.M₂.t0N) from rfl)
  sep_apply (show Assn.list (pM2 + 1 + s2.K) (tab s2.K s2.t1) =
      Assn.list (pM2 + 1 + F2) (tab F2 x.M₂.t1N) from rfl)
  sep_apply (show Assn.list (pM2 + 1 + s2.K + s2.K) (tab s2.K s2.t2) =
      Assn.list (pM2 + 1 + F2 + F2) (tab F2 x.M₂.t2N) from rfl)
  sep_apply (show Assn.list (pM2 + 1 + s2.K + s2.K + s2.K) (tab s2.K s2.lb) =
      Assn.list (pM2 + 1 + F2 + F2 + F2) (tab F2 x.M₂.labN) from rfl)
  -- Reassemble `M₁.encode`, `M₂.encode`, and rewrite `surfMapOut = (NodeMap.pasteN ...).encode`:
  have hmap_eq : surfMapOut s1 s2 n1v n2v =
      (NodeMap.pasteN x.M₁ x.M₂ x.x₁ x.x₂ x.h1 x.h2 x.hL x.hS₂).encode := by
    rw [surfMapOut_eq x.h1 x.h2 x.x₁ x.x₂ rfl x.hL.symm rfl rfl,
      NodeMap.pasteN_encode x.h1 x.h2 x.hL x.hS₂ x.hS₁]
  have hrk1_eq : tab (s1.K + 1) s1.rk = tab (F1 + 1) (NodeMap.pasteInLN x.M₁ x.x₁) := by
    refine surf_tab_congr fun z hz => ?_
    have hzF : z ≤ F1 := by wr_omega
    simp only [s1, surfSide, hzF, ↓reduceIte, NodeMap.pasteInLN]
    exact surfCount_congr fun u hu => by rw [← hmk1_eq]; exact surf_mark_beq x.h1 x.x₁ (by wr_omega)
  have hrk2_eq : tab (s2.K + 1) s2.rk =
      tab (F2 + 1) (fun z => if z ≤ F2 then surfCount (x.M₂.outFace x.x₂) z else 0) := by
    refine surf_tab_congr fun z hz => ?_
    have hzF : z ≤ F2 := by wr_omega
    simp only [s2, surfSide, hzF, ↓reduceIte]
    exact surfCount_congr fun u hu => by rw [← hmk2_eq]; exact surf_mark_beq x.h2 x.x₂ (by wr_omega)
  sep_apply (nodeMap_encode_split pM1 x.M₁).symm
  sep_apply (nodeMap_encode_split pM2 x.M₂).symm
  rw [hmap_eq]
  simp only [List.length_nil, Nat.zero_add]
  have hmr1 : tab s1.K s1.mr = tab F1 (surfMarkUpTo x.M₁.toMap x.x₁ m) := by
    dsimp only [s1, surfSide]; rw [hmk1_eq]
  have hwl1 : tab s1.K s1.wl = tab F1 (surfWalkUpTo x.M₁.toMap x.x₁ m) := by
    dsimp only [s1, surfSide]; rw [hwl1_eq]
  have hmr2 : tab s2.K s2.mr = tab F2 (surfMarkUpTo x.M₂.toMap x.x₂ (x.M₂.faceLength x.x₂)) := by
    dsimp only [s2, surfSide]; rw [hmk2_eq]
  have hwl2 : tab s2.K s2.wl = tab F2 (surfWalkUpTo x.M₂.toMap x.x₂ (x.M₂.faceLength x.x₂)) := by
    dsimp only [s2, surfSide]; rw [hwl2_eq]
  rw [hmr1, hwl1, hrk1_eq, hmr2, hwl2, hrk2_eq]
  have haddr1 : pWk + x.M₁.F + x.M₁.F = pWk + 2 * x.M₁.F := by wr_omega
  have haddr2 : pWk + 2 * x.M₁.F + x.M₁.F + 1 = pWk + 3 * x.M₁.F + 1 := by wr_omega
  have haddr3 : pWk + 3 * x.M₁.F + 1 + x.M₂.F + x.M₂.F = pWk + 3 * x.M₁.F + 1 + 2 * x.M₂.F := by wr_omega
  rw [haddr1, haddr2, haddr3]
  sep_step
  · dsimp only [n1v]; rw [hmk1_eq]
  · dsimp only [n2v]; rw [hmk2_eq]
  all_goals first | exact x.h1 | exact x.h2 | exact x.hL

/-! ## 4. `lbFillHostHole`: Serialize `(letterFillHostDet H holeIdx Vh Eh).encode` -/

@[expose] public section

/-- Serialize `(letterFillHostDet H holeIdx Vh Eh).encode` from `H.encode` (length `hLen`) at `pH`,
`Vh` at `pVh`, and `Eh` at `pEh`, writing into `pOut` and returning the output length. -/
wram_def lbFillHostHole (locateP copyP : ℕ) (pH, hLen, holeIdx, pVh, lenVh, pEh, lenEh, pOut) {
  f := mem[pH]
  cellsStart := 4 * f + 3
  t0 := copyP(pH, 0, cellsStart, pOut)
  pHole := locateP(pH, cellsStart, holeIdx)
  preLen := pHole - cellsStart
  t1 := copyP(pH, cellsStart, preLen, pOut + cellsStart)
  pos := cellsStart + preLen
  pLen := mem[pH + pHole]
  vOld := mem[pH + pHole + pLen + 1]
  eOld := mem[pH + pHole + pLen + vOld + 2]
  hFace := mem[pH + pHole + pLen + vOld + eOld + 3]
  afterHole := pHole + pLen + vOld + eOld + 4
  t2 := copyP(pH, pHole, pLen + 1, pOut + pos)
  pos := pos + pLen + 1
  mem[pOut + pos] := lenVh
  pos := pos + 1
  t3 := copyP(pVh, 0, lenVh, pOut + pos)
  pos := pos + lenVh
  mem[pOut + pos] := lenEh
  pos := pos + 1
  t4 := copyP(pEh, 0, lenEh, pOut + pos)
  pos := pos + lenEh
  mem[pOut + pos] := hFace
  pos := pos + 1
  sufLen := hLen - 1 - afterHole
  t5 := copyP(pH, afterHole, sufLen, pOut + pos)
  pos := pos + sufLen
  mem[pOut + pos] := holeIdx
  pos := pos + 1
  return pos
}

structure FillHostHoleInput where
  H : Rendition
  holeIdx : Fin H.cells.length
  Vh : List ℕ
  Eh : List ℕ

def lbFillHostHoleSpec (w : ℕ) : Spec FillHostHoleInput where
  pre := fun x args =>
    let B := letterFillHostDet x.H x.holeIdx.1 x.Vh x.Eh
    ⨆ (pH : ℕ) (pVh : ℕ) (pEh : ℕ) (pOut : ℕ),
      ⌜args = [pH, x.H.encode.length, x.holeIdx.1, pVh, x.Vh.length, pEh, x.Eh.length, pOut] ∧
        pH + x.H.encode.length < 2 ^ w ∧
        pVh + x.Vh.length < 2 ^ w ∧
        pEh + x.Eh.length < 2 ^ w ∧
        pOut + B.encode.length < 2 ^ w ∧
        1 < 2 ^ w⌝ *
      Assn.list pH x.H.encode * Assn.list pVh x.Vh * Assn.list pEh x.Eh *
      Assn.free pOut B.encode.length
  post := fun x args ret =>
    let B := letterFillHostDet x.H x.holeIdx.1 x.Vh x.Eh
    ⨆ (pH : ℕ) (pVh : ℕ) (pEh : ℕ) (pOut : ℕ),
      ⌜args = [pH, x.H.encode.length, x.holeIdx.1, pVh, x.Vh.length, pEh, x.Eh.length, pOut] ∧
        ret = B.encode.length⌝ *
      Assn.list pH x.H.encode * Assn.list pVh x.Vh * Assn.list pEh x.Eh *
      Assn.list pOut B.encode

def lbFillHostHoleCost (hLen vLen eLen : ℕ) : ℕ := 240 * (hLen + vLen + eLen) + 400

end

set_option maxHeartbeats 1200000 in
public theorem lbFillHostHole_meets {w : ℕ} {p : Program} {fn locateP copyP : ℕ}
    (hp : p.procs[fn]? = some (lbFillHostHole locateP copyP))
    (hLoc : Meets w p locateP ((pcLocateSpec w).withCost fun x _ => 60 * x.2.2.2 + 10))
    (hCopy : Meets w p copyP ((lbCopySliceSpec w).withCost fun x _ => lbCopySliceCost x.len)) :
    Meets w p fn ((lbFillHostHoleSpec w).withCost fun x _ =>
      lbFillHostHoleCost x.H.encode.length x.Vh.length x.Eh.length) := by
  sep_enter x with hpH hpVh hpEh hpOut hw1
  dsimp only [lbFillHostHoleCost]
  wr_set F := x.H.map.F
  wr_set c := x.H.cells[x.holeIdx]
  wr_set cNew : Cell := ⟨c.ports, x.Vh, x.Eh, c.face⟩
  wr_set B := letterFillHostDet x.H x.holeIdx.1 x.Vh x.Eh
  wr_set hdr := x.H.map.encode ++ [x.H.outer, x.H.cells.length]
  wr_set preC := (x.H.cells.take x.holeIdx.1).flatMap Cell.encode
  wr_set sufC := (x.H.cells.drop (x.holeIdx.1 + 1)).flatMap Cell.encode
  have hhdrL : hdr.length = 4 * F + 3 := by
    simp [hdr, surf_encode_length, F]; wr_omega
  have hH_eq : x.H.encode = hdr ++ preC ++ c.encode ++ sufC ++ [x.H.center] := by
    rw [rendition_encode_split, rendition_encode_cells_split x.H x.holeIdx]
    simp [hdr, preC, sufC, c, List.append_assoc]
  have hB_eq : B.encode = hdr ++ preC ++ ([c.ports.length] ++ c.ports) ++
      [x.Vh.length] ++ x.Vh ++ [x.Eh.length] ++ x.Eh ++ [c.face] ++ sufC ++ [x.holeIdx.1] := by
    rw [letterFillHostDet_encode_eq x.H x.holeIdx x.Vh x.Eh, cell_encode_eq cNew]
    simp [hdr, preC, sufC, cNew, List.append_assoc]
  have hH_len : x.H.encode.length =
      (4 * F + 3) + preC.length + (c.ports.length + c.verts.length + c.edges.length + 4) +
        sufC.length + 1 := by
    rw [hH_eq]
    simp only [List.length_append, List.length_singleton, hhdrL, cell_encode_length]
  have hB_len : B.encode.length =
      (4 * F + 3) + preC.length + (c.ports.length + 1) + 1 + x.Vh.length + 1 + x.Eh.length + 1 +
        sufC.length + 1 := by
    rw [hB_eq]
    simp only [List.length_append, List.length_singleton, hhdrL]
    wr_omega
  have hH_drop_hdr : x.H.encode.drop (4 * F + 3) = x.H.cells.flatMap Cell.encode ++ [x.H.center] := by
    rw [rendition_encode_split, List.append_assoc, List.drop_left' (by simp [surf_encode_length, F]; wr_omega)]
  have hH_drop_hole : x.H.encode.drop (4 * F + 3 + preC.length) =
      c.encode ++ (sufC ++ [x.H.center]) := by
    have h1 : hdr ++ preC ++ c.encode ++ sufC ++ [x.H.center] =
        (hdr ++ preC) ++ (c.encode ++ (sufC ++ [x.H.center])) := by simp [List.append_assoc]
    rw [hH_eq, h1, List.drop_left' (by simp [hhdrL])]
  have hH_get0 : x.H.encode[0]'(by rw [hH_len]; wr_omega) = F := by
    simp only [Rendition.encode, NodeMap.encode, Map.encode, List.cons_append, List.getElem_cons_zero]
    rfl
  have hH_take_hdr : (x.H.encode.drop 0).take (4 * F + 3) = hdr := by
    rw [List.drop_zero, hH_eq]
    have h1 : hdr ++ preC ++ c.encode ++ sufC ++ [x.H.center] =
        hdr ++ (preC ++ c.encode ++ sufC ++ [x.H.center]) := by simp [List.append_assoc]
    rw [h1, List.take_left' hhdrL]
  have hH_take_pre : (x.H.encode.drop (4 * F + 3)).take preC.length = preC := by
    rw [hH_eq]
    have h1 : hdr ++ preC ++ c.encode ++ sufC ++ [x.H.center] =
        hdr ++ (preC ++ (c.encode ++ sufC ++ [x.H.center])) := by simp [List.append_assoc]
    rw [h1, List.drop_left' hhdrL, List.take_left' rfl]
  have hH_take_ports : (x.H.encode.drop (4 * F + 3 + preC.length)).take (c.ports.length + 1) =
      [c.ports.length] ++ c.ports := by
    rw [hH_drop_hole, cell_encode_eq c]
    have h1 : ([c.ports.length] ++ c.ports ++ [c.verts.length] ++ c.verts ++
        [c.edges.length] ++ c.edges ++ [c.face]) ++ (sufC ++ [x.H.center]) =
        ([c.ports.length] ++ c.ports) ++ ([c.verts.length] ++ c.verts ++ [c.edges.length] ++
          c.edges ++ [c.face] ++ sufC ++ [x.H.center]) := by simp [List.append_assoc]
    rw [h1, List.take_left' (by simp)]
  have hH_take_suf : (x.H.encode.drop (4 * F + 3 + preC.length + c.ports.length + c.verts.length +
      c.edges.length + 4)).take sufC.length = sufC := by
    rw [hH_eq]
    have h1 : hdr ++ preC ++ c.encode ++ sufC ++ [x.H.center] =
        (hdr ++ preC ++ c.encode) ++ (sufC ++ [x.H.center]) := by simp [List.append_assoc]
    rw [h1, List.drop_left' (by simp [hhdrL, cell_encode_length]; wr_omega), List.take_left' rfl]
  have hH_pLen : ∀ q (hq : q = 4 * F + 3 + preC.length),
      x.H.encode[q]'(by rw [hH_len]; wr_omega) = c.ports.length := by
    intro q hq; subst hq
    calc x.H.encode[4 * F + 3 + preC.length]'(by rw [hH_len]; wr_omega)
        = x.H.encode[4 * F + 3 + preC.length + 0]'(by rw [hH_len]; wr_omega) := by congr 1
      _ = (List.drop (4 * F + 3 + preC.length) x.H.encode)[0]'(by simp [hH_len]; wr_omega) := by
          rw [List.getElem_drop]
      _ = c.ports.length := by
          simp only [hH_drop_hole, cell_encode_eq c, List.append_assoc, List.cons_append, List.nil_append,
            List.getElem_cons_zero]
  have hH_vOld : ∀ q (hq : q = 4 * F + 3 + preC.length + c.ports.length + 1),
      x.H.encode[q]'(by rw [hH_len]; wr_omega) = c.verts.length := by
    intro q hq; subst hq
    calc x.H.encode[4 * F + 3 + preC.length + c.ports.length + 1]'(by rw [hH_len]; wr_omega)
        = x.H.encode[4 * F + 3 + preC.length + (c.ports.length + 1)]'(by rw [hH_len]; wr_omega) := by
          simp only [Nat.add_assoc]
      _ = (List.drop (4 * F + 3 + preC.length) x.H.encode)[c.ports.length + 1]'(by simp [hH_len]; wr_omega) := by
          rw [List.getElem_drop]
      _ = c.verts.length := by
          simp only [hH_drop_hole, cell_encode_eq c]
          have h1 : ([c.ports.length] ++ c.ports ++ [c.verts.length] ++ c.verts ++
              [c.edges.length] ++ c.edges ++ [c.face]) ++ (sufC ++ [x.H.center]) =
              ([c.ports.length] ++ c.ports) ++ (c.verts.length :: (c.verts ++ [c.edges.length] ++
                c.edges ++ [c.face] ++ sufC ++ [x.H.center])) := by simp [List.append_assoc]
          simp only [h1]
          rw [List.getElem_append_right (by simp)]
          convert List.getElem_cons_zero c.verts.length _ (by simp)
          simp
  have hH_eOld : ∀ q (hq : q = 4 * F + 3 + preC.length + c.ports.length + c.verts.length + 2),
      x.H.encode[q]'(by rw [hH_len]; wr_omega) = c.edges.length := by
    intro q hq; subst hq
    calc x.H.encode[4 * F + 3 + preC.length + c.ports.length + c.verts.length + 2]'(by rw [hH_len]; wr_omega)
        = x.H.encode[4 * F + 3 + preC.length + (c.ports.length + c.verts.length + 2)]'(by rw [hH_len]; wr_omega) := by
          simp only [Nat.add_assoc]
      _ = (List.drop (4 * F + 3 + preC.length) x.H.encode)[c.ports.length + c.verts.length + 2]'(by simp [hH_len]; wr_omega) := by
          rw [List.getElem_drop]
      _ = c.edges.length := by
          simp only [hH_drop_hole, cell_encode_eq c]
          have h1 : ([c.ports.length] ++ c.ports ++ [c.verts.length] ++ c.verts ++
              [c.edges.length] ++ c.edges ++ [c.face]) ++ (sufC ++ [x.H.center]) =
              ([c.ports.length] ++ c.ports ++ [c.verts.length] ++ c.verts) ++
                (c.edges.length :: (c.edges ++ [c.face] ++ sufC ++ [x.H.center])) := by simp [List.append_assoc]
          simp only [h1]
          rw [List.getElem_append_right (by simp; wr_omega)]
          convert List.getElem_cons_zero c.edges.length _ (by simp)
          simp
  have hH_face : ∀ q (hq : q = 4 * F + 3 + preC.length + c.ports.length + c.verts.length + c.edges.length + 3),
      x.H.encode[q]'(by rw [hH_len]; wr_omega) = c.face := by
    intro q hq; subst hq
    calc x.H.encode[4 * F + 3 + preC.length + c.ports.length + c.verts.length + c.edges.length + 3]'(by rw [hH_len]; wr_omega)
        = x.H.encode[4 * F + 3 + preC.length + (c.ports.length + c.verts.length + c.edges.length + 3)]'(by rw [hH_len]; wr_omega) := by
          simp only [Nat.add_assoc]
      _ = (List.drop (4 * F + 3 + preC.length) x.H.encode)[c.ports.length + c.verts.length + c.edges.length + 3]'(by simp [hH_len]; wr_omega) := by
          rw [List.getElem_drop]
      _ = c.face := by
          simp only [hH_drop_hole, cell_encode_eq c]
          have h1 : ([c.ports.length] ++ c.ports ++ [c.verts.length] ++ c.verts ++
              [c.edges.length] ++ c.edges ++ [c.face]) ++ (sufC ++ [x.H.center]) =
              ([c.ports.length] ++ c.ports ++ [c.verts.length] ++ c.verts ++ [c.edges.length] ++ c.edges) ++
                (c.face :: (sufC ++ [x.H.center])) := by simp [List.append_assoc]
          simp only [h1]
          rw [List.getElem_append_right (by simp; wr_omega)]
          convert List.getElem_cons_zero c.face _ (by simp)
          simp; wr_omega
  have hhole_le : x.holeIdx.1 ≤ preC.length := by
    have hlen : ∀ (cs : List Cell), cs.length ≤ (cs.flatMap Cell.encode).length := by
      intro cs; induction cs with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.length_cons, List.flatMap_cons, List.length_append, cell_encode_length]; wr_omega
    have h1 := hlen (x.H.cells.take x.holeIdx.1)
    rw [List.length_take_of_le (le_of_lt x.holeIdx.2)] at h1
    exact h1
  -- Split `Assn.free pOut B.encode.length` into the exact 10 output segments using short offsets:
  wr_set a0 := 4 * F + 3
  wr_set a1 := a0 + preC.length
  wr_set a2 := a1 + (c.ports.length + 1)
  wr_set a3 := a2 + 1
  wr_set a4 := a3 + x.Vh.length
  wr_set a5 := a4 + 1
  wr_set a6 := a5 + x.Eh.length
  wr_set a7 := a6 + 1
  wr_set a8 := a7 + sufC.length
  have hB_len_a : B.encode.length = a8 + 1 := by dsimp only [a8, a7, a6, a5, a4, a3, a2, a1, a0]; wr_omega
  have hout_split : Assn.free pOut B.encode.length =
      Assn.free pOut a0 *
      Assn.free (pOut + a0) preC.length *
      Assn.free (pOut + a1) (c.ports.length + 1) *
      (pOut + a2 ↦ 0) *
      Assn.free (pOut + a3) x.Vh.length *
      (pOut + a4 ↦ 0) *
      Assn.free (pOut + a5) x.Eh.length *
      (pOut + a6 ↦ 0) *
      Assn.free (pOut + a7) sufC.length *
      (pOut + a8 ↦ 0) := by
    rw [hB_len_a]
    rw [free_split_le pOut a0 _ (by wr_omega)]
    rw [free_split_le (pOut + a0) preC.length _ (by wr_omega)]
    rw [free_split_le (pOut + a0 + preC.length) (c.ports.length + 1) _ (by wr_omega)]
    rw [free_split_le (pOut + a0 + preC.length + (c.ports.length + 1)) 1 _ (by wr_omega)]
    rw [free_split_le (pOut + a0 + preC.length + (c.ports.length + 1) + 1) x.Vh.length _ (by wr_omega)]
    rw [free_split_le (pOut + a0 + preC.length + (c.ports.length + 1) + 1 + x.Vh.length) 1 _ (by wr_omega)]
    rw [free_split_le (pOut + a0 + preC.length + (c.ports.length + 1) + 1 + x.Vh.length + 1) x.Eh.length _ (by wr_omega)]
    rw [free_split_le (pOut + a0 + preC.length + (c.ports.length + 1) + 1 + x.Vh.length + 1 + x.Eh.length) 1 _ (by wr_omega)]
    rw [free_split_le (pOut + a0 + preC.length + (c.ports.length + 1) + 1 + x.Vh.length + 1 + x.Eh.length + 1) sufC.length _ (by wr_omega)]
    have hrem : a8 + 1 - a0 - preC.length - (c.ports.length + 1) - 1 - x.Vh.length - 1 -
        x.Eh.length - 1 - sufC.length = 1 := by wr_omega
    rw [hrem]
    simp only [free_one_eq, mul_assoc]
    repeat (first | rfl | apply congrArg₂ (· * ·) | (congr 1; wr_omega))
  have hjoin :
      Assn.list pOut hdr *
      Assn.list (pOut + a0) preC *
      Assn.list (pOut + a1) ([c.ports.length] ++ c.ports) *
      (pOut + a2 ↦ x.Vh.length) *
      Assn.list (pOut + a3) x.Vh *
      (pOut + a4 ↦ x.Eh.length) *
      Assn.list (pOut + a5) x.Eh *
      (pOut + a6 ↦ c.face) *
      Assn.list (pOut + a7) sufC *
      (pOut + a8 ↦ x.holeIdx.1) =
      Assn.list pOut B.encode := by
    rw [hB_eq]
    simp only [Assn.list_append, Assn.list_singleton, hhdrL, List.length_append, List.length_singleton,
      mul_assoc]
    repeat (first | rfl | apply congrArg₂ (· * ·) | (congr 1; wr_omega))
  have hH_drop_a0 : x.H.encode.drop a0 = x.H.cells.flatMap Cell.encode ++ [x.H.center] := hH_drop_hdr
  sep_apply hout_split
  sep_step; rw [hH_get0] at hf; subst f
  sep_step; rw [show cellsStart = a0 by wr_omega]
  sep_step from (⟨x.H.encode, 0, a0⟩ : CopySliceInput)
  sep_step from (x.H.encode, a0, x.H.cells, x.holeIdx.1)
  have hpre_fold : (List.flatMap Cell.encode (List.take x.holeIdx.1 x.H.cells)).length = preC.length := rfl
  rw [hpre_fold] at hpHole
  have hpHole_a1 : pHole = a1 := by dsimp only [a1]; wr_omega
  rw [hpHole_a1]
  sep_step; rw [show a1 - a0 = preC.length by wr_omega]
  sep_step from (⟨x.H.encode, a0, preC.length⟩ : CopySliceInput)
  sep_step; rw [show pos = a1 by wr_omega]
  sep_step; rw [hH_pLen _ (by wr_omega)] at hpLen; subst pLen
  sep_step; rw [hH_vOld _ (by wr_omega)] at hvOld; subst vOld
  sep_step; rw [hH_eOld _ (by wr_omega)] at heOld; subst eOld
  sep_step; rw [hH_face _ (by wr_omega)] at hhFace; subst hFace
  sep_step; rw [show afterHole = a1 + c.ports.length + c.verts.length + c.edges.length + 4 by wr_omega]
  sep_step from (⟨x.H.encode, a1, c.ports.length + 1⟩ : CopySliceInput)
  sep_step; rw [show pos = a2 by wr_omega]
  sep_step
  sep_step; rw [show a2 + 1 = a3 from rfl]
  sep_step from (⟨x.Vh, 0, x.Vh.length⟩ : CopySliceInput)
  sep_step; rw [show pos = a4 by wr_omega]
  sep_step
  sep_step; rw [show a4 + 1 = a5 from rfl]
  sep_step from (⟨x.Eh, 0, x.Eh.length⟩ : CopySliceInput)
  sep_step; rw [show pos = a6 by wr_omega]
  sep_step
  sep_step; rw [show a6 + 1 = a7 from rfl]
  sep_step; rw [show sufLen = sufC.length by wr_omega]
  sep_step from (⟨x.H.encode, a1 + c.ports.length + c.verts.length + c.edges.length + 4, sufC.length⟩ : CopySliceInput)
  sep_step; rw [show pos = a8 by wr_omega]
  sep_step
  sep_step; rw [show a8 + 1 = B.encode.length by wr_omega]
  have hVh_take : (x.Vh.drop 0).take x.Vh.length = x.Vh := by simp
  have hEh_take : (x.Eh.drop 0).take x.Eh.length = x.Eh := by simp
  rw [hH_take_hdr, hH_take_pre, hH_take_ports, hVh_take, hEh_take, hH_take_suf]
  sep_apply hjoin
  sep_step
  · dsimp only [lbCopySliceCost, a0]; wr_omega
  · exact hH_drop_a0

/-! ## 5. `lbEmitEncParts5`: Serialize `encParts [W0, W1, W2, W3, W4]` (`lemma107Words`) -/

@[expose] public section

/-- Serialize `encParts [W0, W1, W2, W3, W4]` (which is `lemma107Words Zl B vEmb eEmb cyl'`) into
`pOut`, returning the total word length. -/
wram_def lbEmitEncParts5 (copyP : ℕ) (p0, l0, p1, l1, p2, l2, p3, l3, p4, l4, pOut) {
  s0 := 7
  s1 := s0 + l0
  s2 := s1 + l1
  s3 := s2 + l2
  s4 := s3 + l3
  s5 := s4 + l4
  mem[pOut + 0] := 5
  mem[pOut + 1] := s0
  mem[pOut + 2] := s1
  mem[pOut + 3] := s2
  mem[pOut + 4] := s3
  mem[pOut + 5] := s4
  mem[pOut + 6] := s5
  t0 := copyP(p0, 0, l0, pOut + s0)
  t1 := copyP(p1, 0, l1, pOut + s1)
  t2 := copyP(p2, 0, l2, pOut + s2)
  t3 := copyP(p3, 0, l3, pOut + s3)
  t4 := copyP(p4, 0, l4, pOut + s4)
  return s5
}

structure EmitParts5Input where
  W0 : List ℕ
  W1 : List ℕ
  W2 : List ℕ
  W3 : List ℕ
  W4 : List ℕ

def lbEmitEncParts5Spec (w : ℕ) : Spec EmitParts5Input where
  pre := fun x args =>
    let out := encParts [x.W0, x.W1, x.W2, x.W3, x.W4]
    ⨆ (p0 : ℕ) (p1 : ℕ) (p2 : ℕ) (p3 : ℕ) (p4 : ℕ) (pOut : ℕ),
      ⌜args = [p0, x.W0.length, p1, x.W1.length, p2, x.W2.length, p3, x.W3.length, p4, x.W4.length, pOut] ∧
        p0 + x.W0.length < 2 ^ w ∧ p1 + x.W1.length < 2 ^ w ∧
        p2 + x.W2.length < 2 ^ w ∧ p3 + x.W3.length < 2 ^ w ∧
        p4 + x.W4.length < 2 ^ w ∧ pOut + out.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list p0 x.W0 * Assn.list p1 x.W1 * Assn.list p2 x.W2 * Assn.list p3 x.W3 *
      Assn.list p4 x.W4 * Assn.free pOut out.length
  post := fun x args ret =>
    let out := encParts [x.W0, x.W1, x.W2, x.W3, x.W4]
    ⨆ (p0 : ℕ) (p1 : ℕ) (p2 : ℕ) (p3 : ℕ) (p4 : ℕ) (pOut : ℕ),
      ⌜args = [p0, x.W0.length, p1, x.W1.length, p2, x.W2.length, p3, x.W3.length, p4, x.W4.length, pOut] ∧
        ret = out.length⌝ *
      Assn.list p0 x.W0 * Assn.list p1 x.W1 * Assn.list p2 x.W2 * Assn.list p3 x.W3 *
      Assn.list p4 x.W4 * Assn.list pOut out

def lbEmitEncParts5Cost (l0 l1 l2 l3 l4 : ℕ) : ℕ := 120 * (l0 + l1 + l2 + l3 + l4) + 300

end

public theorem lbEmitEncParts5_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (lbEmitEncParts5 copyP))
    (hCopy : Meets w p copyP ((lbCopySliceSpec w).withCost fun x _ => lbCopySliceCost x.len)) :
    Meets w p f ((lbEmitEncParts5Spec w).withCost fun x _ =>
      lbEmitEncParts5Cost x.W0.length x.W1.length x.W2.length x.W3.length x.W4.length) := by
  sep_enter x with hp0 hp1 hp2 hp3 hp4 hpOut hw1
  dsimp only [lbEmitEncParts5Cost]
  wr_set out := encParts [x.W0, x.W1, x.W2, x.W3, x.W4]
  have hout_eq : out = [5, 7, 7 + x.W0.length, 7 + x.W0.length + x.W1.length,
      7 + x.W0.length + x.W1.length + x.W2.length,
      7 + x.W0.length + x.W1.length + x.W2.length + x.W3.length,
      7 + x.W0.length + x.W1.length + x.W2.length + x.W3.length + x.W4.length] ++
      x.W0 ++ x.W1 ++ x.W2 ++ x.W3 ++ x.W4 := by
    simp [out, encParts, partStarts, List.append_assoc]
  have hout_len : out.length =
      7 + x.W0.length + x.W1.length + x.W2.length + x.W3.length + x.W4.length := by
    rw [hout_eq]; simp; wr_omega
  have hout_split : Assn.free pOut out.length =
      (pOut + 0 ↦ 0) * (pOut + 1 ↦ 0) * (pOut + 2 ↦ 0) * (pOut + 3 ↦ 0) *
      (pOut + 4 ↦ 0) * (pOut + 5 ↦ 0) * (pOut + 6 ↦ 0) *
      Assn.free (pOut + 7) x.W0.length *
      Assn.free (pOut + (7 + x.W0.length)) x.W1.length *
      Assn.free (pOut + (7 + x.W0.length + x.W1.length)) x.W2.length *
      Assn.free (pOut + (7 + x.W0.length + x.W1.length + x.W2.length)) x.W3.length *
      Assn.free (pOut + (7 + x.W0.length + x.W1.length + x.W2.length + x.W3.length)) x.W4.length := by
    rw [hout_len]
    rw [free_split_le pOut 1 _ (by wr_omega)]
    rw [free_split_le (pOut + 1) 1 _ (by wr_omega)]
    rw [free_split_le (pOut + 1 + 1) 1 _ (by wr_omega)]
    rw [free_split_le (pOut + 1 + 1 + 1) 1 _ (by wr_omega)]
    rw [free_split_le (pOut + 1 + 1 + 1 + 1) 1 _ (by wr_omega)]
    rw [free_split_le (pOut + 1 + 1 + 1 + 1 + 1) 1 _ (by wr_omega)]
    rw [free_split_le (pOut + 1 + 1 + 1 + 1 + 1 + 1) 1 _ (by wr_omega)]
    rw [free_split_le (pOut + 1 + 1 + 1 + 1 + 1 + 1 + 1) x.W0.length _ (by wr_omega)]
    rw [free_split_le (pOut + 1 + 1 + 1 + 1 + 1 + 1 + 1 + x.W0.length) x.W1.length _ (by wr_omega)]
    rw [free_split_le (pOut + 1 + 1 + 1 + 1 + 1 + 1 + 1 + x.W0.length + x.W1.length) x.W2.length _ (by wr_omega)]
    rw [free_split_le (pOut + 1 + 1 + 1 + 1 + 1 + 1 + 1 + x.W0.length + x.W1.length + x.W2.length) x.W3.length _ (by wr_omega)]
    have hrem : 7 + x.W0.length + x.W1.length + x.W2.length + x.W3.length + x.W4.length -
        1 - 1 - 1 - 1 - 1 - 1 - 1 - x.W0.length - x.W1.length - x.W2.length - x.W3.length =
        x.W4.length := by wr_omega
    rw [hrem]
    simp only [free_one_eq, mul_assoc]
    repeat (first | rfl | apply congrArg₂ (· * ·) | (congr 1; wr_omega))
  sep_apply hout_split
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step from (⟨x.W0, 0, x.W0.length⟩ : CopySliceInput)
  sep_step from (⟨x.W1, 0, x.W1.length⟩ : CopySliceInput)
  sep_step from (⟨x.W2, 0, x.W2.length⟩ : CopySliceInput)
  sep_step from (⟨x.W3, 0, x.W3.length⟩ : CopySliceInput)
  sep_step from (⟨x.W4, 0, x.W4.length⟩ : CopySliceInput)
  simp only [List.drop_zero, List.take_length]
  have hjoin :
      (pOut + 0 ↦ 5) * (pOut + 1 ↦ 7) * (pOut + 2 ↦ 7 + x.W0.length) *
      (pOut + 3 ↦ 7 + x.W0.length + x.W1.length) *
      (pOut + 4 ↦ 7 + x.W0.length + x.W1.length + x.W2.length) *
      (pOut + 5 ↦ 7 + x.W0.length + x.W1.length + x.W2.length + x.W3.length) *
      (pOut + 6 ↦ 7 + x.W0.length + x.W1.length + x.W2.length + x.W3.length + x.W4.length) *
      Assn.list (pOut + 7) x.W0 *
      Assn.list (pOut + (7 + x.W0.length)) x.W1 *
      Assn.list (pOut + (7 + x.W0.length + x.W1.length)) x.W2 *
      Assn.list (pOut + (7 + x.W0.length + x.W1.length + x.W2.length)) x.W3 *
      Assn.list (pOut + (7 + x.W0.length + x.W1.length + x.W2.length + x.W3.length)) x.W4 =
      Assn.list pOut out := by
    rw [hout_eq]
    simp only [Assn.list_append, Assn.list_cons, Assn.list_nil, mul_one,
      List.length_append, List.length_cons, List.length_nil]
    simp only [mul_assoc]
    rfl
  sep_apply hjoin
  sep_step
  · dsimp only [lbCopySliceCost]; wr_omega
  · dsimp only [out] at hout_len; rw [hout_len]; wr_omega

end MinorDecomp.Nest
