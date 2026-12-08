/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLayersTraceMath
public import MinorDecomp.Nest.BandAlgoRectMain
public import MinorDecomp.Nest.BandAlgoPasteTwo
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Verified Linear-Time Word-RAM Procedures for Level-Cycle Splicing & Tracing (P3)

Provides the verified deterministic Word-RAM procedures (with `Meets` theorems and linear time
bounds) for level-cycle construction and chord-cycle tracing in **Lemma 10.7** (`lem:band-step`):

1. `layerSpliceArc`: extracts `cycleArcPath C p q` in `O(steps)` time.
2. `layerCopyOff` & `layerGlueCycle` / `layerGlueCycle_meets`: glues CSR-packed path segments into
   `gluePathsToCycle segs` in `O(∑ |seg|)` time.
3. `layerTraceCycle` / `layerTraceCycle_meets`: calls `rectLookupChord` (`BandAlgoRectMain.lean`)
   to compute `traceCycleDet D isNode edgeCell (chordLookup10 chordTab)` in `O(|D.verts|)` time.
-/

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 1. Cycle-Arc Extraction (`layerSpliceArc`) -/

@[expose] public section

/-- Extract the forward arc of `C` starting at `p` of `steps` edges into `(outV, outE)`. -/
wram_def layerSpliceArc (cVerts, cEdges, L, p, steps, outV, outE) {
  idx := p
  for d in 0 .. steps {
    v := mem[cVerts + idx]
    e := mem[cEdges + idx]
    mem[outV + d] := v
    mem[outE + d] := e
    idx := idx + 1
    if idx == L {
      idx := 0
    }
  }
  vLast := mem[cVerts + idx]
  mem[outV + steps] := vLast
  return steps
}

end

private lemma mod_succ_step {x L : ℕ} (hx : x < L) :
    (if x + 1 = L then 0 else x + 1) = (x + 1) % L := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact (Nat.mod_eq_of_lt (by wr_omega)).symm

/-! ## 2. Cyclic Path Gluing (`layerCopyOff`, `layerGlueCycle`) -/

@[expose] public section

/-- Copy `len` words from `src + srcOff` to `dst + dstOff` inside larger buffers. -/
wram_def layerCopyOff (src, srcOff, dst, dstOff, len) {
  for i in 0 .. len {
    v := mem[src + srcOff + i]
    mem[dst + dstOff + i] := v
  }
  return 0
}

def layerCopyOffSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (S, srcOff, len, D, dstOff) args =>
    ⨆ (src : ℕ) (dst : ℕ),
      ⌜args = [src, srcOff, dst, dstOff, len] ∧
        srcOff + len ≤ S.length ∧ dstOff + len ≤ D.length ∧
        src + S.length < 2 ^ w ∧ dst + D.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list src S * Assn.list dst D
  post := fun (S, srcOff, len, D, dstOff) args ret =>
    ⨆ (src : ℕ) (dst : ℕ),
      ⌜args = [src, srcOff, dst, dstOff, len] ∧ ret = 0⌝ *
      Assn.list src S *
      Assn.list dst (D.take dstOff ++ (S.drop srcOff).take len ++ D.drop (dstOff + len))

/-- CSR offsets of the path vertices of `segs`. -/
def glueSegVOffs (segs : List Path) : List ℕ :=
  List.ofFn fun s : Fin (segs.length + 1) => ((segs.take s.1).flatMap Path.verts).length

/-- CSR offsets of the path edges of `segs`. -/
def glueSegEOffs (segs : List Path) : List ℕ :=
  List.ofFn fun s : Fin (segs.length + 1) => ((segs.take s.1).flatMap Path.edges).length

/-- Glue `k` CSR-packed path segments into `gluePathsToCycle segs` (`outV`, `outE`). -/
wram_def layerGlueCycle (copyOff : ℕ) (segVFlat, segVOffs, segEFlat, segEOffs, k, outV, outE) {
  pos := 0
  for s in 0 .. k {
    vs := mem[segVOffs + s]
    ve := mem[segVOffs + s + 1]
    es := mem[segEOffs + s]
    len := ve - vs - 1
    r := copyOff(segVFlat, vs, outV, pos, len)
    r := copyOff(segEFlat, es, outE, pos, len)
    pos := pos + len
  }
  return pos
}

def layerGlueCycleSpec (w : ℕ) : Spec (List Path) where
  pre := fun segs args =>
    let vFlat := segs.flatMap Path.verts
    let eFlat := segs.flatMap Path.edges
    let tot := (gluePathsToCycle segs).edges.length
    ⨆ (segVFlat : ℕ) (segVOffs : ℕ) (segEFlat : ℕ) (segEOffs : ℕ) (outV : ℕ) (outE : ℕ),
      ⌜args = [segVFlat, segVOffs, segEFlat, segEOffs, segs.length, outV, outE] ∧
        (∀ P ∈ segs, 1 ≤ P.verts.length ∧ P.edges.length = P.verts.length - 1) ∧
        segVFlat + vFlat.length < 2 ^ w ∧ segVOffs + segs.length + 1 < 2 ^ w ∧
        segEFlat + eFlat.length < 2 ^ w ∧ segEOffs + segs.length + 1 < 2 ^ w ∧
        outV + tot < 2 ^ w ∧ outE + tot < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list segVFlat vFlat * Assn.list segVOffs (glueSegVOffs segs) *
      Assn.list segEFlat eFlat * Assn.list segEOffs (glueSegEOffs segs) *
      Assn.free outV tot * Assn.free outE tot
  post := fun segs args ret =>
    let vFlat := segs.flatMap Path.verts
    let eFlat := segs.flatMap Path.edges
    let C := gluePathsToCycle segs
    ⨆ (segVFlat : ℕ) (segVOffs : ℕ) (segEFlat : ℕ) (segEOffs : ℕ) (outV : ℕ) (outE : ℕ),
      ⌜args = [segVFlat, segVOffs, segEFlat, segEOffs, segs.length, outV, outE] ∧
        ret = C.edges.length⌝ *
      Assn.list segVFlat vFlat * Assn.list segVOffs (glueSegVOffs segs) *
      Assn.list segEFlat eFlat * Assn.list segEOffs (glueSegEOffs segs) *
      Assn.list outV C.verts * Assn.list outE C.edges

end

public theorem layerCopyOff_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some layerCopyOff) :
    Meets w p fn ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20) := by
  sep_enter ⟨S, srcOff, len, D, dstOff⟩ with hsL hdL hsw hdw hw1
  let buf (i : ℕ) : List ℕ := D.take dstOff ++ (S.drop srcOff).take i ++ D.drop (dstOff + i)
  have hbuf0 : buf 0 = D := by simp [buf]
  sep_apply (show Assn.list dst D = Assn.list dst (buf 0) by rw [hbuf0])
  sep_for (fun i (st : ℕ) =>
    ⟨[src, srcOff, dst, dstOff, len, i, st], i ≤ len, 35 * (len - i) + 4,
     [Assn.list src S, Assn.list dst (buf i)]⟩) with v0
  · have hi : i < len := by wr_omega
    have hbuflen : (buf i).length = D.length := by simp [buf]; wr_omega
    have hset : (buf i).set (dstOff + i) (S[srcOff + i]'(by wr_omega)) = buf (i + 1) := by
      apply List.ext_getElem (by simp [buf]; wr_omega)
      intro k h1 h2
      by_cases hkeq : k = dstOff + i
      · subst hkeq
        rw [List.getElem_set_self]
        dsimp only [buf]
        rw [List.getElem_append_left (by simp; wr_omega),
          List.getElem_append_right (by simp)]
        simp [show dstOff + i - min dstOff D.length = i by wr_omega]
      · rw [List.getElem_set_ne (Ne.symm hkeq)]
        dsimp only [buf]
        by_cases hk1 : k < dstOff
        · simp only [List.getElem_append_left (by simp; wr_omega : k < (D.take dstOff ++ (S.drop srcOff).take i).length),
            List.getElem_append_left (by simp; wr_omega : k < (D.take dstOff ++ (S.drop srcOff).take (i + 1)).length),
            List.getElem_append_left (by simp; wr_omega : k < (D.take dstOff).length),
            List.getElem_take]
        · by_cases hk2 : k < dstOff + i
          · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by simp; wr_omega),
              List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by simp; wr_omega)]
            simp
          · rw [List.getElem_append_right (by simp; wr_omega), List.getElem_append_right (by simp; wr_omega)]
            simp [show dstOff + i + (k - (min dstOff D.length + min i (S.length - srcOff))) =
              dstOff + (i + 1) + (k - (min dstOff D.length + min (i + 1) (S.length - srcOff))) by wr_omega]
    sep_step
    sep_run
  · sep_run

private lemma take_flatMap_dropLast_len {segs : List Path}
    (hseg : ∀ P ∈ segs, 1 ≤ P.verts.length ∧ P.edges.length = P.verts.length - 1) (s : ℕ) :
    ((segs.take s).flatMap fun P => P.verts.dropLast).length =
      ((segs.take s).flatMap Path.edges).length := by
  induction segs generalizing s with
  | nil => simp
  | cons P rest ih =>
    cases s with
    | zero => simp
    | succ s =>
      simp only [List.take_succ_cons, List.flatMap_cons, List.length_append, List.length_dropLast]
      have hP := hseg P List.mem_cons_self
      rw [hP.2, ih (fun Q hQ => hseg Q (List.mem_cons_of_mem P hQ)) s]

set_option maxHeartbeats 800000 in
public theorem layerGlueCycle_meets {w : ℕ} {p : Program} {fn copyOff : ℕ}
    (hp : p.procs[fn]? = some (layerGlueCycle copyOff))
    (hcp : Meets w p copyOff ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20)) :
    Meets w p fn ((layerGlueCycleSpec w).withCost fun segs _ =>
      110 * (gluePathsToCycle segs).edges.length + 140 * segs.length + 50) := by
  sep_enter segs with hseg hvf hvo hef heo hoV hoE hw1
  let vFlat := segs.flatMap Path.verts
  let eFlat := segs.flatMap Path.edges
  let tot := (gluePathsToCycle segs).edges.length
  let vPref (s : ℕ) : List ℕ := (segs.take s).flatMap fun P => P.verts.dropLast
  let ePref (s : ℕ) : List ℕ := (segs.take s).flatMap Path.edges
  have hveLen : ∀ s, (vPref s).length = (ePref s).length := take_flatMap_dropLast_len hseg
  have heLeTot : ∀ s ≤ segs.length, (ePref s).length ≤ tot := by
    intro s hs
    have hsplit : eFlat = ePref s ++ (segs.drop s).flatMap Path.edges := by
      rw [← List.flatMap_append, List.take_append_drop]
    have := congrArg List.length hsplit
    simp only [List.length_append] at this
    change (ePref s).length ≤ eFlat.length; wr_omega
  sep_step
  sep_apply (show Assn.free outV tot = Assn.list outV (vPref 0 ++ List.replicate (tot - (ePref 0).length) 0) by
    simp [Assn.free, vPref, ePref])
  sep_apply (show Assn.free outE tot = Assn.list outE (ePref 0 ++ List.replicate (tot - (ePref 0).length) 0) by
    simp [Assn.free, ePref])
  sep_for (fun s (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[segVFlat, segVOffs, segEFlat, segEOffs, segs.length, outV, outE,
      (ePref s).length, s, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
     s ≤ segs.length,
     110 * (tot - (ePref s).length) + 120 * (segs.length - s) + 10,
     [Assn.list segVFlat vFlat, Assn.list segVOffs (glueSegVOffs segs),
      Assn.list segEFlat eFlat, Assn.list segEOffs (glueSegEOffs segs),
      Assn.list outV (vPref s ++ List.replicate (tot - (ePref s).length) 0),
      Assn.list outE (ePref s ++ List.replicate (tot - (ePref s).length) 0)]⟩)
    with ⟨vs0, ve0, es0, len0, r0⟩
  · have hs : s < segs.length := by wr_omega
    let Ps := segs[s]'hs
    have hPs := hseg Ps (List.getElem_mem hs)
    have hvoLen : (glueSegVOffs segs).length = segs.length + 1 := by simp [glueSegVOffs]
    have heoLen : (glueSegEOffs segs).length = segs.length + 1 := by simp [glueSegEOffs]
    let vsN := ((segs.take s).flatMap Path.verts).length
    let veN := ((segs.take (s + 1)).flatMap Path.verts).length
    let esN := ((segs.take s).flatMap Path.edges).length
    have hve_eq : veN = vsN + Ps.verts.length := by
      dsimp only [veN, vsN]
      rw [List.take_succ_eq_append_getElem hs, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.length_append]
    have hlen_eq : veN - vsN - 1 = Ps.edges.length := by wr_omega
    have hpos_next : (ePref (s + 1)).length = (ePref s).length + Ps.edges.length := by
      dsimp only [ePref]
      rw [List.take_succ_eq_append_getElem hs, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.length_append]
    have hpos_le : (ePref (s + 1)).length ≤ tot := heLeTot (s + 1) (by wr_omega)
    have hvs_le : vsN + Ps.edges.length ≤ vFlat.length := by
      have hsp : vFlat = (segs.take (s + 1)).flatMap Path.verts ++ (segs.drop (s + 1)).flatMap Path.verts := by
        rw [← List.flatMap_append, List.take_append_drop]
      have := congrArg List.length hsp; simp only [List.length_append] at this
      have : veN ≤ vFlat.length := by dsimp only [veN]; wr_omega
      wr_omega
    have hes_le : esN + Ps.edges.length ≤ eFlat.length := by
      change (ePref s).length + Ps.edges.length ≤ tot; wr_omega
    have hvSlice : (vFlat.drop vsN).take Ps.edges.length = Ps.verts.dropLast := by
      have hsp : vFlat = (segs.take s).flatMap Path.verts ++ (Ps.verts ++ (segs.drop (s + 1)).flatMap Path.verts) := by
        rw [← List.flatMap_cons, ← List.drop_eq_getElem_cons hs, ← List.flatMap_append, List.take_append_drop]
      rw [hsp]
      dsimp only [vsN]
      rw [List.drop_left, List.take_append_of_le_length (by wr_omega), List.dropLast_eq_take, hPs.2]
    have heSlice : (eFlat.drop esN).take Ps.edges.length = Ps.edges := by
      have hsp : eFlat = (segs.take s).flatMap Path.edges ++ (Ps.edges ++ (segs.drop (s + 1)).flatMap Path.edges) := by
        rw [← List.flatMap_cons, ← List.drop_eq_getElem_cons hs, ← List.flatMap_append, List.take_append_drop]
      rw [hsp]
      dsimp only [esN]
      rw [List.drop_left, List.take_append_of_le_length le_rfl, List.take_length]
    have hvPref_succ : vPref (s + 1) = vPref s ++ Ps.verts.dropLast := by
      dsimp only [vPref]
      rw [List.take_succ_eq_append_getElem hs, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
    have hePref_succ : ePref (s + 1) = ePref s ++ Ps.edges := by
      dsimp only [ePref]
      rw [List.take_succ_eq_append_getElem hs, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
    have hvOut_next : (vPref s ++ List.replicate (tot - (ePref s).length) 0).take (ePref s).length ++
        (vFlat.drop vsN).take Ps.edges.length ++
        (vPref s ++ List.replicate (tot - (ePref s).length) 0).drop ((ePref s).length + Ps.edges.length) =
        vPref (s + 1) ++ List.replicate (tot - (ePref (s + 1)).length) 0 := by
      have hvl := hveLen s
      rw [List.take_append_of_le_length (by wr_omega), List.take_of_length_le (by wr_omega),
        hvSlice, List.drop_append, List.drop_eq_nil_of_le (by wr_omega), List.nil_append,
        show (ePref s).length + Ps.edges.length - (vPref s).length = Ps.edges.length by wr_omega,
        List.drop_replicate,
        show tot - (ePref s).length - Ps.edges.length = tot - (ePref (s + 1)).length by wr_omega,
        hvPref_succ]
    have heOut_next : (ePref s ++ List.replicate (tot - (ePref s).length) 0).take (ePref s).length ++
        (eFlat.drop esN).take Ps.edges.length ++
        (ePref s ++ List.replicate (tot - (ePref s).length) 0).drop ((ePref s).length + Ps.edges.length) =
        ePref (s + 1) ++ List.replicate (tot - (ePref (s + 1)).length) 0 := by
      rw [List.take_left, heSlice, List.drop_append, List.drop_eq_nil_of_le (by wr_omega), List.nil_append,
        show (ePref s).length + Ps.edges.length - (ePref s).length = Ps.edges.length by wr_omega,
        List.drop_replicate,
        show tot - (ePref s).length - Ps.edges.length = tot - (ePref (s + 1)).length by wr_omega,
        hePref_succ]
    have hvs_g : (glueSegVOffs segs)[s]'(by rw [hvoLen]; wr_omega) = vsN := by
      simp only [glueSegVOffs, List.getElem_ofFn]; rfl
    have hve_g : (glueSegVOffs segs)[s + 1]'(by rw [hvoLen]; wr_omega) = veN := by
      simp only [glueSegVOffs, List.getElem_ofFn]; rfl
    have hes_g : (glueSegEOffs segs)[s]'(by rw [heoLen]; wr_omega) = esN := by
      simp only [glueSegEOffs, List.getElem_ofFn]; rfl
    sep_step; obtain rfl : vs = vsN := hvs.trans hvs_g
    sep_step; obtain rfl : ve = veN := hve.trans hve_g
    sep_step; obtain rfl : es = esN := hes.trans hes_g
    sep_step; rw [hlen_eq] at *
    have hvOutL : (vPref s ++ List.replicate (tot - (ePref s).length) 0).length = tot := by
      have := heLeTot s (by wr_omega); simp [hveLen]; wr_omega
    have heOutL : (ePref s ++ List.replicate (tot - (ePref s).length) 0).length = tot := by
      have := heLeTot s (by wr_omega); simp; wr_omega
    sep_step from (vFlat, vsN, Ps.edges.length, vPref s ++ List.replicate (tot - (ePref s).length) 0, (ePref s).length)
    sep_step from (eFlat, esN, Ps.edges.length, ePref s ++ List.replicate (tot - (ePref s).length) 0, (ePref s).length)
    rw [hvOut_next, heOut_next]
    sep_run
  · have hposFin : (ePref segs.length).length = tot := by simp [ePref, tot, gluePathsToCycle]
    have hvFin : vPref segs.length ++ List.replicate (tot - (ePref segs.length).length) 0 =
        (gluePathsToCycle segs).verts := by
      rw [hposFin, Nat.sub_self, List.replicate_zero, List.append_nil]; simp [vPref, gluePathsToCycle]
    have heFin : ePref segs.length ++ List.replicate (tot - (ePref segs.length).length) 0 =
        (gluePathsToCycle segs).edges := by
      rw [hposFin, Nat.sub_self, List.replicate_zero, List.append_nil]; simp [ePref, gluePathsToCycle]
    rw [hvFin, heFin, hposFin]
    sep_run

/-! ## 3. Deterministic Chord-Cycle Tracer (`layerTraceCycle`) -/

@[expose] public section

/-- Input bundle for `layerTraceCycle`. -/
structure TraceCycleInput where
  D : Cycle
  isNodeTab : List ℕ
  edgeCellTab : List ℕ
  chordTab : List ℕ

/-- Linear-time Word-RAM chord-cycle tracer matching `traceCycleDet` (`BandAlgoLayersTraceMath.lean`),
reusing `rectLookupChord` (`BandAlgoRectMain.lean`). -/
wram_def layerTraceCycle (lookupChord : ℕ)
    (dVerts, dEdges, L, isNodePtr, edgeCellPtr, chordPtr, tmpIdxs, outGamma) {
  cnt := 0
  for idx in 0 .. L {
    v := mem[dVerts + idx]
    fl := mem[isNodePtr + v]
    if fl == 0 {
      nop := 0
    } else {
      mem[tmpIdxs + cnt] := idx
      cnt := cnt + 1
    }
  }
  for t in 0 .. cnt {
    ii := mem[tmpIdxs + t]
    nt := t + 1
    if nt == cnt {
      nt := 0
    }
    jj := mem[tmpIdxs + nt]
    u := mem[dVerts + ii]
    v := mem[dVerts + jj]
    e := mem[dEdges + ii]
    c := mem[edgeCellPtr + e]
    ch := lookupChord(chordPtr, c, u, v)
    mem[outGamma + t] := ch
  }
  return cnt
}

def layerTraceCycleSpec (w : ℕ) : Spec TraceCycleInput where
  pre := fun x args =>
    ⨆ (dVerts : ℕ) (dEdges : ℕ) (isNodePtr : ℕ) (edgeCellPtr : ℕ) (chordPtr : ℕ)
      (tmpIdxs : ℕ) (outGamma : ℕ),
      ⌜args = [dVerts, dEdges, x.D.verts.length, isNodePtr, edgeCellPtr, chordPtr, tmpIdxs, outGamma] ∧
        x.D.edges.length = x.D.verts.length ∧
        (∀ v ∈ x.D.verts, v < x.isNodeTab.length) ∧
        (∀ e ∈ x.D.edges, e < x.edgeCellTab.length ∧
          10 * x.edgeCellTab.getD e 0 + 10 ≤ x.chordTab.length) ∧
        dVerts + x.D.verts.length < 2 ^ w ∧ dEdges + x.D.edges.length < 2 ^ w ∧
        isNodePtr + x.isNodeTab.length < 2 ^ w ∧ edgeCellPtr + x.edgeCellTab.length < 2 ^ w ∧
        chordPtr + x.chordTab.length < 2 ^ w ∧
        tmpIdxs + x.D.verts.length < 2 ^ w ∧ outGamma + x.D.verts.length < 2 ^ w ∧
        10 < 2 ^ w⌝ *
      Assn.list dVerts x.D.verts * Assn.list dEdges x.D.edges *
      Assn.list isNodePtr x.isNodeTab * Assn.list edgeCellPtr x.edgeCellTab *
      Assn.list chordPtr x.chordTab *
      Assn.free tmpIdxs x.D.verts.length * Assn.free outGamma x.D.verts.length
  post := fun x args ret =>
    let isNode := fun v => decide (x.isNodeTab.getD v 0 ≠ 0)
    let idxs := traceCycleNodeIdxs x.D isNode
    let gam := traceCycleDet x.D isNode (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)
    ⨆ (dVerts : ℕ) (dEdges : ℕ) (isNodePtr : ℕ) (edgeCellPtr : ℕ) (chordPtr : ℕ)
      (tmpIdxs : ℕ) (outGamma : ℕ),
      ⌜args = [dVerts, dEdges, x.D.verts.length, isNodePtr, edgeCellPtr, chordPtr, tmpIdxs, outGamma] ∧
        ret = idxs.length ∧ idxs.length ≤ x.D.verts.length⌝ *
      Assn.list dVerts x.D.verts * Assn.list dEdges x.D.edges *
      Assn.list isNodePtr x.isNodeTab * Assn.list edgeCellPtr x.edgeCellTab *
      Assn.list chordPtr x.chordTab *
      Assn.list tmpIdxs (idxs ++ List.replicate (x.D.verts.length - idxs.length) 0) *
      Assn.list outGamma (gam ++ List.replicate (x.D.verts.length - gam.length) 0)

end

set_option maxHeartbeats 1200000 in
public theorem layerTraceCycle_meets {w : ℕ} {p : Program} {fn lookupChord : ℕ}
    (hp : p.procs[fn]? = some (layerTraceCycle lookupChord))
    (hlk : Meets w p lookupChord ((rectLookupChordSpec w).withCost fun _ _ => 100)) :
    Meets w p fn ((layerTraceCycleSpec w).withCost fun x _ => 320 * x.D.verts.length + 80) := by
  sep_enter x with hEL hvlt helt hdV hdE hiN heC hCh hTmp hOut hw10
  let L := x.D.verts.length
  let isNode : ℕ → Bool := fun v => decide (x.isNodeTab.getD v 0 ≠ 0)
  let idxsPref (k : ℕ) : List ℕ := (List.range k).filter fun idx => isNode (x.D.verts.getD idx 0)
  have hpref_le : ∀ k, (idxsPref k).length ≤ k := fun k => by
    calc (idxsPref k).length ≤ (List.range k).length := List.length_filter_le _ _
      _ = k := List.length_range
  let idxs := traceCycleNodeIdxs x.D isNode
  have hidxs_eq : idxsPref L = idxs := rfl
  let K := idxs.length
  have hKle : K ≤ L := hpref_le L
  sep_step
  sep_apply (show Assn.free tmpIdxs L = Assn.list tmpIdxs (idxsPref 0 ++ List.replicate (L - (idxsPref 0).length) 0) by
    simp [Assn.free, idxsPref])
  sep_for (fun idx (st : ℕ × ℕ × ℕ) =>
    ⟨[dVerts, dEdges, L, isNodePtr, edgeCellPtr, chordPtr, tmpIdxs, outGamma,
      (idxsPref idx).length, idx, st.1, st.2.1, st.2.2, 0, 0, 0, 0, 0, 0, 0, 0],
     idx ≤ L,
     65 * (L - idx) + (240 * L + 30),
     [Assn.list dVerts x.D.verts, Assn.list dEdges x.D.edges,
      Assn.list isNodePtr x.isNodeTab, Assn.list edgeCellPtr x.edgeCellTab,
      Assn.list chordPtr x.chordTab,
      Assn.list tmpIdxs (idxsPref idx ++ List.replicate (L - (idxsPref idx).length) 0),
      Assn.free outGamma L]⟩) with ⟨v0, fl0, nop0⟩
  · have hidx : idx < L := by wr_omega
    have hv_mem : x.D.verts[idx]'hidx ∈ x.D.verts := List.getElem_mem hidx
    have hv_lt : x.D.verts[idx]'hidx < x.isNodeTab.length := hvlt _ hv_mem
    have hfl_get : x.isNodeTab[x.D.verts[idx]'hidx]'hv_lt =
        x.isNodeTab.getD (x.D.verts.getD idx 0) 0 := by
      rw [List.getD_eq_getElem x.D.verts 0 hidx, List.getD_eq_getElem x.isNodeTab 0 hv_lt]
    have hstep_pref : idxsPref (idx + 1) =
        if x.isNodeTab.getD (x.D.verts.getD idx 0) 0 = 0 then idxsPref idx else idxsPref idx ++ [idx] := by
      simp only [idxsPref, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, isNode]
      by_cases h0 : x.isNodeTab.getD (x.D.verts.getD idx 0) 0 = 0
      · rw [ite_eq_left h0, decide_eq_false (not_not.mpr h0)]; simp
      · rw [ite_eq_right h0, decide_eq_true h0]; simp
    have hple : (idxsPref idx).length ≤ idx := hpref_le idx
    have htmpBufL : (idxsPref idx ++ List.replicate (L - (idxsPref idx).length) 0).length = L := by
      simp; wr_omega
    sep_step; obtain rfl : v = x.D.verts[idx]'hidx := hv
    sep_step; obtain rfl : fl = x.isNodeTab.getD (x.D.verts.getD idx 0) 0 := hfl.trans hfl_get
    by_cases hfl0 : x.isNodeTab.getD (x.D.verts.getD idx 0) 0 = 0
    · rw [hstep_pref, ite_eq_left hfl0]; sep_run
    · rw [hstep_pref, ite_eq_right hfl0]
      have hset : (idxsPref idx ++ List.replicate (L - (idxsPref idx).length) 0).set (idxsPref idx).length idx =
          (idxsPref idx ++ [idx]) ++ List.replicate (L - (idxsPref idx ++ [idx]).length) 0 := by
        have h := surf_set_acc (idxsPref idx) (show 0 < L - (idxsPref idx).length by wr_omega) idx
        simpa [show L - (idxsPref idx).length - 1 = L - ((idxsPref idx).length + 1) by wr_omega] using h
      sep_run
  · rw [hidxs_eq]
    let gamPref (t : ℕ) : List ℕ :=
      (List.range t).map fun j =>
        let ii := idxs.getD j 0
        let jj := idxs.getD ((j + 1) % K) 0
        chordLookup10 x.chordTab (x.edgeCellTab.getD (x.D.edges.getD ii 0) 0)
          (x.D.verts.getD ii 0) (x.D.verts.getD jj 0)
    have hgamLen : ∀ t, (gamPref t).length = t := fun t => by simp [gamPref]
    have hgamFin : gamPref K =
        traceCycleDet x.D isNode (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab) := rfl
    sep_apply (show Assn.free outGamma L = Assn.list outGamma (gamPref 0 ++ List.replicate (L - 0) 0) by
      simp [Assn.free, gamPref])
    sep_for (fun t (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      ⟨[dVerts, dEdges, L, isNodePtr, edgeCellPtr, chordPtr, tmpIdxs, outGamma, K,
        st.1, st.2.1, st.2.2.1, st.2.2.2.1, t,
        st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.1,
        st.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.2],
       t ≤ K, 220 * (K - t) + 15,
       [Assn.list dVerts x.D.verts, Assn.list dEdges x.D.edges,
        Assn.list isNodePtr x.isNodeTab, Assn.list edgeCellPtr x.edgeCellTab,
        Assn.list chordPtr x.chordTab,
        Assn.list tmpIdxs (idxs ++ List.replicate (L - K) 0),
        Assn.list outGamma (gamPref t ++ List.replicate (L - t) 0)]⟩)
      with ⟨L0, v0, fl0, nop0, ii0, nt0, jj0, u0, e0, c0, ch0⟩
    · have ht : t < K := by wr_omega
      have htmpLen : (idxs ++ List.replicate (L - K) 0).length = L := by simp [K]; wr_omega
      have houtLen : (gamPref t ++ List.replicate (L - t) 0).length = L := by simp [hgamLen]; wr_omega
      let iN := idxs.getD t 0
      let ntN := (t + 1) % K
      let jN := idxs.getD ntN 0
      have hntL : ntN < K := Nat.mod_lt _ (by wr_omega)
      have hiN_lt : iN < L := by
        have hm : idxs[t]'ht ∈ idxs := List.getElem_mem ht
        rw [show iN = idxs[t]'ht from List.getD_eq_getElem idxs 0 ht]
        exact List.mem_range.mp (List.mem_filter.mp hm).1
      have hjN_lt : jN < L := by
        have hm : idxs[ntN]'hntL ∈ idxs := List.getElem_mem hntL
        rw [show jN = idxs[ntN]'hntL from List.getD_eq_getElem idxs 0 hntL]
        exact List.mem_range.mp (List.mem_filter.mp hm).1
      have hi_get : (idxs ++ List.replicate (L - K) 0)[t]'(by wr_omega) = iN := by
        rw [List.getElem_append_left ht, ← List.getD_eq_getElem idxs 0 ht]
      have hj_get : (idxs ++ List.replicate (L - K) 0)[ntN]'(by wr_omega) = jN := by
        rw [List.getElem_append_left hntL, ← List.getD_eq_getElem idxs 0 hntL]
      have hu_get : x.D.verts[iN]'hiN_lt = x.D.verts.getD iN 0 := (List.getD_eq_getElem _ _ hiN_lt).symm
      have hv_get : x.D.verts[jN]'hjN_lt = x.D.verts.getD jN 0 := (List.getD_eq_getElem _ _ hjN_lt).symm
      have he_get : x.D.edges[iN]'(by wr_omega) = x.D.edges.getD iN 0 :=
        (List.getD_eq_getElem _ _ (by wr_omega)).symm
      obtain ⟨he_lt, hc_lt⟩ := helt _ (List.getElem_mem (show iN < x.D.edges.length by wr_omega))
      rw [he_get] at he_lt hc_lt
      have hc_get : x.edgeCellTab[x.D.edges.getD iN 0]'he_lt =
          x.edgeCellTab.getD (x.D.edges.getD iN 0) 0 :=
        (List.getD_eq_getElem _ _ he_lt).symm
      have hc_bd : 10 * x.edgeCellTab.getD (x.D.edges.getD iN 0) 0 + 10 ≤ x.chordTab.length := hc_lt
      let chN := chordLookup10 x.chordTab (x.edgeCellTab.getD (x.D.edges.getD iN 0) 0)
        (x.D.verts.getD iN 0) (x.D.verts.getD jN 0)
      have hset : (gamPref t ++ List.replicate (L - t) 0).set t chN =
          gamPref (t + 1) ++ List.replicate (L - (t + 1)) 0 := by
        have h := surf_set_acc (gamPref t) (show 0 < L - t by wr_omega) chN
        rw [hgamLen t] at h
        rw [h, show L - t - 1 = L - (t + 1) by wr_omega]
        simp [gamPref, List.range_succ, chN, iN, jN, ntN]
      sep_step; obtain rfl : ii = iN := hii.trans hi_get
      sep_step
      have hnt_step : (if t + 1 = K then 0 else t + 1) = ntN := mod_succ_step ht
      by_cases hntEq : t + 1 = K
      · have hnt0 : 0 = ntN := by rw [← hnt_step, ite_eq_left hntEq]
        have hj_get0 : (idxs ++ List.replicate (L - K) 0)[0]'(by wr_omega) = jN := by
          simpa [hnt0] using hj_get
        sep_step; sep_step
        sep_step; obtain rfl : jj = jN := hjj.trans hj_get0
        sep_step; obtain rfl : u = x.D.verts.getD iN 0 := hu.trans hu_get
        sep_step; obtain rfl : v = x.D.verts.getD jN 0 := hv.trans hv_get
        sep_step; obtain rfl : e = x.D.edges.getD iN 0 := he.trans he_get
        sep_step; obtain rfl : c = x.edgeCellTab.getD (x.D.edges.getD iN 0) 0 := hc.trans hc_get
        sep_step from (x.chordTab, x.edgeCellTab.getD (x.D.edges.getD iN 0) 0,
          x.D.verts.getD iN 0, x.D.verts.getD jN 0)
        sep_run
      · have hnt1 : t + 1 = ntN := by rw [← hnt_step, ite_eq_right hntEq]
        have hj_get1 : (idxs ++ List.replicate (L - K) 0)[t + 1]'(by wr_omega) = jN := by
          simpa [hnt1] using hj_get
        sep_step; sep_step
        sep_step; obtain rfl : jj = jN := hjj.trans hj_get1
        sep_step; obtain rfl : u = x.D.verts.getD iN 0 := hu.trans hu_get
        sep_step; obtain rfl : v = x.D.verts.getD jN 0 := hv.trans hv_get
        sep_step; obtain rfl : e = x.D.edges.getD iN 0 := he.trans he_get
        sep_step; obtain rfl : c = x.edgeCellTab.getD (x.D.edges.getD iN 0) 0 := hc.trans hc_get
        sep_step from (x.chordTab, x.edgeCellTab.getD (x.D.edges.getD iN 0) 0,
          x.D.verts.getD iN 0, x.D.verts.getD jN 0)
        sep_run
    · have hgam_l : (traceCycleDet x.D isNode (fun e => x.edgeCellTab.getD e 0)
          (chordLookup10 x.chordTab)).length = K := by simp [traceCycleDet, K, idxs]
      sep_apply (show Assn.list outGamma (gamPref K ++ List.replicate (L - K) 0) =
          Assn.list outGamma (traceCycleDet x.D isNode (fun e => x.edgeCellTab.getD e 0)
            (chordLookup10 x.chordTab) ++
            List.replicate (x.D.verts.length - (traceCycleDet x.D isNode
              (fun e => x.edgeCellTab.getD e 0) (chordLookup10 x.chordTab)).length) 0) by
        rw [hgamFin, hgam_l])
      sep_run

end MinorDecomp
