/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPasteProcs
public import MinorDecomp.Surface.PasteMain
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Band Skeleton Driver & Single-Face Paste (`bandBuildSkelMain`, `bandPasteTwo`)

Provides the verified linear-time Word-RAM procedures and specs used by `BandAlgoPasteMain.lean`:

1. `nodeMap_encode_eq_tabs`, `assn_list_nodeMap_encode`, `assn_free_split`: zero-copy layout of
   `NodeMap.encode` matching the `tab` inputs of `pcPeriod`, `pcMark`, `pcRank`, `pcEmitMap`.
2. `bandZero`, `bandCopy`, `bandRemapFlags`: verified linear-time scratch-buffer and flag-tracking
   utilities.
3. `bandBuildSkelMain` / `bandBuildSkelMain_meets`: constructs any of the five band/prism
   skeletons (`planar`, `crosscap`, `handle`, `4-gon prism`, `8-gon prism`) directly into
   `NodeMap.encode` in `O(E₀ + |flat|)` time.
4. `bandPasteTwo`: glues two encoded closed maps along simple faces of
   equal length into `NodeMap.pasteWords M₁ M₂ x₁ x₂` while remapping tracked host flags via
   `NodeMap.pasteInLN`, in `O(M₁.F + M₂.F + |flags|)` time.
-/

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 1. Helper Lemmas for `NodeMap.encode` and Scratch Buffers -/

public section

theorem nodeMap_encode_eq_tabs (M : NodeMap) :
    M.encode = [M.F] ++ tab M.F M.t0N ++ tab M.F M.t1N ++ tab M.F M.t2N ++ tab M.F M.labN := by
  have ht0 : List.ofFn (fun z : Fin M.F => (M.t0 z).1) = tab M.F M.t0N := by
    apply List.ext_getElem (by simp)
    intro i h1 h2; simp [Map.t0N, show i < M.F by simpa using h1]
  have ht1 : List.ofFn (fun z : Fin M.F => (M.t1 z).1) = tab M.F M.t1N := by
    apply List.ext_getElem (by simp)
    intro i h1 h2; simp [Map.t1N, show i < M.F by simpa using h1]
  have ht2 : List.ofFn (fun z : Fin M.F => (M.t2 z).1) = tab M.F M.t2N := by
    apply List.ext_getElem (by simp)
    intro i h1 h2; simp [Map.t2N, show i < M.F by simpa using h1]
  have hlb : List.ofFn (fun z : Fin M.F => labCode (M.lab z)) = tab M.F M.labN := by
    apply List.ext_getElem (by simp)
    intro i h1 h2; simp [NodeMap.labN, show i < M.F by simpa using h1]
  simp only [NodeMap.encode, Map.encode, ht0, ht1, ht2, hlb, List.cons_append, List.nil_append,
    List.append_assoc]

theorem assn_list_nodeMap_encode (src : ℕ) (M : NodeMap) :
    Assn.list src M.encode =
      Assn.list src [M.F] *
      Assn.list (src + 1) (tab M.F M.t0N) *
      Assn.list (src + 1 + M.F) (tab M.F M.t1N) *
      Assn.list (src + 1 + M.F + M.F) (tab M.F M.t2N) *
      Assn.list (src + 1 + M.F + M.F + M.F) (tab M.F M.labN) := by
  rw [nodeMap_encode_eq_tabs M]
  simp only [Assn.list_append, List.length_append, List.length_singleton, surf_length_tab,
    Nat.add_assoc]

theorem assn_free_split (p a b : ℕ) :
    Assn.free p (a + b) = Assn.free p a * Assn.free (p + a) b := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

end

/-! ## 2. Leaf Utilities: `bandZero`, `bandCopy`, `bandRemapFlags`, `bandBuildSkelMain` -/

@[expose] public section

/-- Zero `n` words at `buf`, restoring `Assn.free buf n`. -/
wram_def bandZero (buf, n) {
  for i in 0 .. n {
    mem[buf + i] := 0
  }
  return 0
}

def bandZeroSpec (w : ℕ) : Spec (List ℕ) where
  pre := fun L args => ⨆ buf : ℕ,
    ⌜args = [buf, L.length] ∧ buf + L.length < 2 ^ w ∧ 1 < 2 ^ w⌝ * Assn.list buf L
  post := fun L args ret => ⨆ buf : ℕ,
    ⌜args = [buf, L.length] ∧ ret = 0⌝ * Assn.free buf L.length

/-- Copy `n` words from `src` to `dst`. -/
wram_def bandCopy (src, dst, n) {
  for i in 0 .. n {
    v := mem[src + i]
    mem[dst + i] := v
  }
  return 0
}

def bandCopySpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (A, rest, cap) args => ⨆ (src : ℕ) (dst : ℕ),
    ⌜args = [src, dst, A.length] ∧ A.length ≤ cap ∧
      src + A.length + rest.length < 2 ^ w ∧ dst + cap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list src (A ++ rest) * Assn.free dst cap
  post := fun (A, rest, cap) args ret => ⨆ (src : ℕ) (dst : ℕ),
    ⌜args = [src, dst, A.length] ∧ ret = 0⌝ *
    Assn.list src (A ++ rest) * Assn.list dst (A ++ List.replicate (cap - A.length) 0)

/-- Remap `nFlags` tracked host flags in place via the rank table `rk`. -/
wram_def bandRemapFlags (rk, flags, nFlags) {
  for i in 0 .. nFlags {
    f := mem[flags + i]
    nf := mem[rk + f]
    mem[flags + i] := nf
  }
  return 0
}

/-- Top-level skeleton builder writing `NodeMap.encode` of any of the five band/prism skeletons. -/
wram_def bandBuildSkelMain (buildTables emitMap : ℕ)
    (E0, baseT1, baseVCls, corners, offs, flat, t0, t1, t2, lb, out) {
  F := buildTables(E0, baseT1, baseVCls, corners, offs, flat, t0, t1, t2, lb)
  n := emitMap(t0, t1, t2, lb, F, out)
  return n
}

def bandBuildSkelMainSpec (w : ℕ) :
    Spec (Map × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (M, E0, cap, t1L, vClsL, cornersL, offsL, flatL) args =>
    ⨆ (baseT1 : ℕ) (baseVCls : ℕ) (corners : ℕ) (offs : ℕ) (flat : ℕ)
      (t0 : ℕ) (t1 : ℕ) (t2 : ℕ) (lb : ℕ) (out : ℕ),
      ⌜args = [E0, baseT1, baseVCls, corners, offs, flat, t0, t1, t2, lb, out] ∧
        IsCanonicalBaseMap M E0 ∧ 4 * E0 + 4 * flatL.length ≤ cap ∧ cap + 4 < 2 ^ w ∧
        t1L.length = 4 * E0 ∧ vClsL.length = 4 * E0 ∧
        (∀ z < 4 * E0, t1L.getD z 0 = M.t1N z) ∧
        (∀ z < 4 * E0, vClsL.getD z 0 < cornersL.length) ∧
        (∀ c ∈ cornersL, c + 1 < 2 ^ w) ∧
        offsL.length = E0 + 1 ∧ offsL.getD 0 0 = 0 ∧ offsL.getD E0 0 = flatL.length ∧
        (∀ e < E0, offsL.getD e 0 ≤ offsL.getD (e + 1) 0) ∧
        (∀ u ∈ flatL, u + 1 < 2 ^ w) ∧
        baseT1 + t1L.length < 2 ^ w ∧ baseVCls + vClsL.length < 2 ^ w ∧
        corners + cornersL.length < 2 ^ w ∧ offs + offsL.length < 2 ^ w ∧
        flat + flatL.length < 2 ^ w ∧
        out + 1 + 4 * (4 * E0 + 4 * flatL.length) < 2 ^ w⌝ *
      Assn.list baseT1 t1L * Assn.list baseVCls vClsL * Assn.list corners cornersL *
      Assn.list offs offsL * Assn.list flat flatL *
      Assn.free t0 cap * Assn.free t1 cap * Assn.free t2 cap * Assn.free lb cap *
      Assn.free out (1 + 4 * (4 * E0 + 4 * flatL.length))
  post := fun (M, E0, cap, t1L, vClsL, cornersL, offsL, flatL) args ret =>
    ⨆ (baseT1 : ℕ) (baseVCls : ℕ) (corners : ℕ) (offs : ℕ) (flat : ℕ)
      (t0 : ℕ) (t1 : ℕ) (t2 : ℕ) (lb : ℕ) (out : ℕ),
      ⌜args = [E0, baseT1, baseVCls, corners, offs, flat, t0, t1, t2, lb, out] ∧
        ∃ hB : 4 * (csrEdgeLists E0 offsL flatL).length ≤ M.F,
          let B := mkBandSkelDet M vClsL cornersL (csrEdgeLists E0 offsL flatL) hB
          ret = 1 + 4 * B.F⌝ *
      Assn.list baseT1 t1L * Assn.list baseVCls vClsL * Assn.list corners cornersL *
      Assn.list offs offsL * Assn.list flat flatL *
      (if hB : 4 * (csrEdgeLists E0 offsL flatL).length ≤ M.F then
        let B := mkBandSkelDet M vClsL cornersL (csrEdgeLists E0 offsL flatL) hB
        Assn.list t0 (tab cap B.t0N) * Assn.list t1 (tab cap B.t1N) *
        Assn.list t2 (tab cap B.t2N) * Assn.list lb (tab cap B.labN) *
        Assn.list out B.encode
      else Assn.emp)

end

public theorem bandZero_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some bandZero) :
    Meets w p fn ((bandZeroSpec w).withCost fun L _ => 30 * L.length + 20) := by
  sep_enter L with hbuf hw1
  sep_apply (show Assn.list buf L = Assn.list buf (List.replicate 0 0 ++ L.drop 0) by simp)
  sep_for (fun i =>
    ⟨[buf, L.length, i], i ≤ L.length, 20 * (L.length - i) + 4,
     [Assn.list buf (List.replicate i 0 ++ L.drop i)]⟩)
  · have hi : i < L.length := by wr_omega
    have hset : (List.replicate i 0 ++ L.drop i).set i 0 =
        List.replicate (i + 1) 0 ++ L.drop (i + 1) := by
      apply List.ext_getElem (by simp; wr_omega)
      intro k h1 h2
      by_cases hki : k = i
      · subst hki
        rw [List.getElem_set_self, List.getElem_append_left (by simp)]
        simp
      · rw [List.getElem_set_ne (Ne.symm hki)]
        by_cases hlt : k < i
        · rw [List.getElem_append_left (by simp; wr_omega),
            List.getElem_append_left (by simp; wr_omega)]
          simp
        · rw [List.getElem_append_right (by simp; wr_omega),
            List.getElem_append_right (by simp; wr_omega)]
          simp [show i + (k - i) = i + 1 + (k - (i + 1)) by wr_omega]
    sep_run
  · sep_apply (show Assn.list buf (List.replicate L.length 0 ++ L.drop L.length) =
        Assn.free buf L.length by simp [Assn.free])
    sep_run

public theorem bandCopy_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some bandCopy) :
    Meets w p fn ((bandCopySpec w).withCost fun x _ => 40 * x.1.length + 20) := by
  sep_enter ⟨A, rest, cap⟩ with hcap hsrc hdst hw1
  sep_apply (show Assn.free dst cap =
      Assn.list dst (A.take 0 ++ List.replicate (cap - 0) 0) by simp [Assn.free])
  sep_for (fun i (st : ℕ) =>
    ⟨[src, dst, A.length, i, st], i ≤ A.length, 30 * (A.length - i) + 4,
     [Assn.list src (A ++ rest),
      Assn.list dst (A.take i ++ List.replicate (cap - i) 0)]⟩) with v0
  · have hi : i < A.length := by wr_omega
    have hget : (A ++ rest)[i]'(by simp; wr_omega) = A[i]'hi := List.getElem_append_left hi
    have hset : (A.take i ++ List.replicate (cap - i) 0).set i (A[i]'hi) =
        A.take (i + 1) ++ List.replicate (cap - (i + 1)) 0 := by
      have htklen : (A.take i).length = i := by simp; wr_omega
      have hcap' : 0 < cap - i := by wr_omega
      have h := surf_set_acc (A.take i) hcap' (A[i]'hi)
      rw [htklen] at h
      rw [h, List.take_succ_eq_append_getElem hi, show cap - i - 1 = cap - (i + 1) by wr_omega]
    sep_step
    obtain rfl : v = A[i]'hi := hv.trans hget
    sep_run
  · sep_apply (show Assn.list dst (A.take A.length ++ List.replicate (cap - A.length) 0) =
        Assn.list dst (A ++ List.replicate (cap - A.length) 0) by simp)
    sep_run

set_option maxHeartbeats 400000 in
public theorem bandBuildSkelMain_meets {w : ℕ} {p : Program} {fn buildTables emitMap : ℕ}
    (hp : p.procs[fn]? = some (bandBuildSkelMain buildTables emitMap))
    (hbld : Meets w p buildTables ((bandBuildSkelTablesSpec w).withCost fun x _ =>
      500 * x.2.1 + 280 * x.2.2.2.2.2.2.2.length + 100))
    (hemi : Meets w p emitMap ((bandEmitEncodedMapSpec w).withCost fun x _ => 140 * x.1.F + 50)) :
    Meets w p fn ((bandBuildSkelMainSpec w).withCost fun x _ =>
      1100 * x.2.1 + 900 * x.2.2.2.2.2.2.2.length + 200) := by
  sep_enter ⟨M, E0, cap, t1L, vClsL, cornersL, offsL, flatL⟩ with
    hcan hcap hw ht1len hvlen ht1eq hvlt hclt hofflen hoff0 hoffE hmono hflatv hbt hbv hco hof hfl hout
  have hB_le : 4 * (csrEdgeLists E0 offsL flatL).length ≤ M.F := by
    simp [csrEdgeLists, hcan.1]
  let B := mkBandSkelDet M vClsL cornersL (csrEdgeLists E0 offsL flatL) hB_le
  have hBF : B.F = 4 * E0 + 4 * flatL.length := by
    change (subEdgesDet (mkBaseNodeMapDet M vClsL cornersL) _).1.F = _
    rw [subEdgesDet_F]
    have hM0F : (mkBaseNodeMapDet M vClsL cornersL).F = 4 * E0 := hcan.1
    have hfl_eq : ((mkEdgeSubList (mkBaseNodeMapDet M vClsL cornersL)
        (csrEdgeLists E0 offsL flatL) hB_le).flatMap Prod.snd).length = flatL.length := by
      have hmap : (mkEdgeSubList (mkBaseNodeMapDet M vClsL cornersL)
          (csrEdgeLists E0 offsL flatL) hB_le).map Prod.snd = csrEdgeLists E0 offsL flatL := by
        apply List.ext_getElem (by simp [mkEdgeSubList])
        intro i h1 h2; simp [mkEdgeSubList]
      have hflat : (mkEdgeSubList (mkBaseNodeMapDet M vClsL cornersL)
          (csrEdgeLists E0 offsL flatL) hB_le).flatMap Prod.snd =
          (csrEdgeLists E0 offsL flatL).flatMap id := by
        conv_rhs => rw [← hmap]
        rw [List.flatMap_map]; rfl
      rw [hflat]
      have hElen : (csrEdgeLists E0 offsL flatL).length = E0 := by simp [csrEdgeLists]
      have htk : (csrEdgeLists E0 offsL flatL).take E0 = csrEdgeLists E0 offsL flatL :=
        List.take_of_length_le (le_of_eq hElen)
      rw [← htk]
      have hsum : ∀ k ≤ E0, (((csrEdgeLists E0 offsL flatL).take k).flatMap id).length =
          offsL.getD k 0 := by
        intro k hk
        induction k with
        | zero => exact hoff0.symm
        | succ k ih =>
          rw [List.take_succ_eq_append_getElem (by wr_omega), List.flatMap_append, List.length_append,
            ih (by wr_omega), List.flatMap_cons, List.flatMap_nil, List.append_nil, id_eq]
          have hle1 := hmono k (by wr_omega)
          have hle2 : offsL.getD (k + 1) 0 ≤ flatL.length := by
            suffices ∀ d e, e + d = E0 → offsL.getD e 0 ≤ offsL.getD E0 0 from
              (this (E0 - (k + 1)) (k + 1) (by wr_omega)).trans (le_of_eq hoffE)
            intro d; induction d with
            | zero =>
              intro e h
              have he : e = E0 := by wr_omega
              rw [he]
            | succ d ihd => intro e h; exact (hmono e (by wr_omega)).trans (ihd (e + 1) (by wr_omega))
          simp only [csrEdgeLists, List.getElem_ofFn, List.length_take, List.length_drop]
          wr_omega
      rw [hsum E0 le_rfl, hoffE]
    rw [hfl_eq, hM0F]
  sep_step from (M, E0, cap, t1L, vClsL, cornersL, offsL, flatL)
  obtain ⟨_, hFeq⟩ := ‹∃ hB : 4 * (csrEdgeLists E0 offsL flatL).length ≤ M.F, _›
  obtain rfl : F = B.F := hFeq
  rw [dite_eq_left hB_le, ← hBF]
  sep_step from (B, cap)
  have hdif : (if hB : 4 * (csrEdgeLists E0 offsL flatL).length ≤ M.F then
      let B' := mkBandSkelDet M vClsL cornersL (csrEdgeLists E0 offsL flatL) hB
      Assn.list t0 (tab cap B'.t0N) * Assn.list t1 (tab cap B'.t1N) *
      Assn.list t2 (tab cap B'.t2N) * Assn.list lb (tab cap B'.labN) *
      Assn.list out B'.encode
    else Assn.emp) =
      Assn.list t0 (tab cap B.t0N) * Assn.list t1 (tab cap B.t1N) *
      Assn.list t2 (tab cap B.t2N) * Assn.list lb (tab cap B.labN) *
      Assn.list out B.encode := by
    rw [dite_eq_left hB_le]
  sep_run
  · rw [hdif]; sep_entail
  · exact ⟨hB_le, by assumption⟩

/-! ## 3. Single-Face Paste (`bandPasteTwo`) -/

@[expose] public section

/-- Glue two encoded closed `NodeMap`s `src1` (at face flag `x1`) and `src2` (at face flag `x2`)
into `out` (producing `NodeMap.pasteWords M₁ M₂ x₁ x₂`), remap `nFlags` tracked host flags via
`pasteInLN`, restore all scratch buffers to zero, and return the output length in words. -/
wram_def bandPasteTwo (period mark rank emitMap remap zeroP : ℕ)
    (src1, x1, src2, x2, mk1, wl1, rk1, mk2, wl2, rk2, flags, nFlags, out) {
  F1 := mem[src1]
  F2 := mem[src2]
  a1 := src1 + 1
  a2 := src2 + 1
  L1 := period(a1, a1 + F1, x1, F1)
  L2 := period(a2, a2 + F2, x2, F2)
  r := mark(a1, a1 + F1, x1, L1, mk1, wl1)
  r := mark(a2, a2 + F2, x2, L2, mk2, wl2)
  n1 := rank(mk1, F1, rk1)
  n2 := rank(mk2, F2, rk2)
  outLen := emitMap(a1, mk1, wl1, rk1, F1, a2, mk2, wl2, rk2, F2, n1, n2, out, 0)
  r := remap(rk1, flags, nFlags)
  r := zeroP(mk1, F1)
  r := zeroP(wl1, F1)
  r := zeroP(rk1, F1 + 1)
  r := zeroP(mk2, F2)
  r := zeroP(wl2, F2)
  r := zeroP(rk2, F2 + 1)
  return outLen
}

end

end MinorDecomp
