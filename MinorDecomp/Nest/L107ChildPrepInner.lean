module

public import MinorDecomp.Nest.L107ChildPrepRay
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# W2 Inner-Mask Row Loop Helpers (`L107ChildPrepInner`)

Verified deterministic Word-RAM row helpers for `l107ChildRayEndsAndInner`:

1. `l107InitInnerRow`: initializes one inner-mask row from `eCtrMask[eList[idx]]`
   (`O(|eList| + 1)`).
2. `l107MarkMappedSlice`: sets `row[inv[src[start + t]]] := 1` for `t < len` (`O(len + 1)`).
3. `l107ScanSurvInnerRow`: scans surviving cells against `side` to update an inner-mask row to
   `l107ChildInnerMask` (`O(∑ |B.cells[k].encode| + 1)`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep
open scoped Classical

/-! ## 4. `l107InitInnerRow` -/

@[expose] public section

/-- Initialize one inner-mask row at `rowP` with `eCtrMask[eList[idx]]` for `idx < eListLen`. -/
wram_def l107InitInnerRow (eCtrMaskP, eListP, eListLen, rowP) {
  for idx in 0 .. eListLen {
    e := mem[eListP + idx]
    b := mem[eCtrMaskP + e]
    mem[rowP + idx] := b
  }
  return 0
}

def l107InitInnerRowCost (len : ℕ) : ℕ := 45 * len + 25

structure L107InitRowInput where
  eCtrMask : List ℕ
  eList : List ℕ
  E_ctr : List ℕ

def l107InitInnerRowSpec (w : ℕ) : Spec L107InitRowInput where
  pre := fun s args => ⨆ (pMask : ℕ) (pList : ℕ) (pRow : ℕ),
    ⌜args = [pMask, pList, s.eList.length, pRow] ∧ 1 < 2 ^ w ∧
      (∀ idx < s.eList.length, s.eList.getD idx 0 < s.eCtrMask.length ∧
        s.eCtrMask.getD (s.eList.getD idx 0) 0 = if s.eList.getD idx 0 ∈ s.E_ctr then 1 else 0) ∧
      pMask + s.eCtrMask.length < 2 ^ w ∧ pList + s.eList.length < 2 ^ w ∧
      pRow + s.eList.length < 2 ^ w⌝ *
    Assn.list pMask s.eCtrMask * Assn.list pList s.eList * Assn.free pRow s.eList.length
  post := fun s args ret => ⨆ (pMask : ℕ) (pList : ℕ) (pRow : ℕ),
    ⌜args = [pMask, pList, s.eList.length, pRow] ∧ ret = 0⌝ *
    Assn.list pMask s.eCtrMask * Assn.list pList s.eList *
    Assn.list pRow (s.eList.map fun e => if e ∈ s.E_ctr then 1 else 0)

end

private lemma l107p_inner_extend_zero (p : ℕ) (xs : List ℕ) (rem : ℕ) (hrem : 0 < rem) :
    Assn.list p xs * Assn.free (p + xs.length) rem =
      Assn.list p (xs ++ [0]) * Assn.free (p + xs.length + 1) (rem - 1) := by
  have h1 : rem = 1 + (rem - 1) := by wr_omega
  conv_lhs => rw [h1, Assn.free_add']
  rw [show Assn.free (p + xs.length) 1 = Assn.list (p + xs.length) [0] from rfl,
    ← mul_assoc, ← Assn.list_append]

public theorem l107InitInnerRow_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l107InitInnerRow) :
    Meets w p f ((l107InitInnerRowSpec w).withCost fun s _ => l107InitInnerRowCost s.eList.length) := by
  sep_enter s with hw1 hcond hpMask hpList hpRow
  rcases s with ⟨eCtrMask, eList, E_ctr⟩
  dsimp only [l107InitInnerRowCost] at *
  let target := eList.map fun e => if e ∈ E_ctr then 1 else 0
  have hinit : Assn.free pRow eList.length =
      Assn.list pRow (target.take 0) * Assn.free (pRow + 0) (eList.length - 0) := by simp
  sep_apply hinit
  sep_for (fun idx (st : ℕ × ℕ) =>
    ⟨[pMask, pList, eList.length, pRow, idx, st.1, st.2], idx ≤ eList.length,
     35 * (eList.length - idx) + 12,
     [Assn.list pMask eCtrMask, Assn.list pList eList,
      Assn.list pRow (target.take idx), Assn.free (pRow + idx) (eList.length - idx)]⟩) with st
  · have hidx : idx < eList.length := by wr_omega
    have ⟨he_lt, he_val⟩ := hcond idx hidx
    rw [List.getD_eq_getElem eList 0 hidx] at he_lt he_val
    rw [List.getD_eq_getElem eCtrMask 0 he_lt] at he_val
    have htakeL : (target.take idx).length = idx := by simp [target]; wr_omega
    sep_step; (try subst e)
    sep_step; (try subst b)
    have hext := l107p_inner_extend_zero pRow (target.take idx) (eList.length - idx) (by wr_omega)
    rw [htakeL] at hext
    sep_apply hext
    sep_step
    rw [List.set_append, ite_eq_right (by wr_omega), htakeL, Nat.sub_self, List.set_cons_zero,
      he_val, List.take_succ_eq_append_getElem (by simp [target, hidx])]
    simp [target]
  · rw [show target.take eList.length = target from List.take_of_length_le (by simp [target])]
    simp only [Nat.sub_self, Assn.free_zero]
    sep_step

/-! ## 5. `l107MarkMappedSlice` -/

@[expose] public section

/-- Set `maskP[invP[srcP[start + t]]] := 1` for `t < len`. -/
wram_def l107MarkMappedSlice (srcP, start, len, invP, maskP) {
  for t in 0 .. len {
    e := mem[srcP + (start + t)]
    idx := mem[invP + e]
    mem[maskP + idx] := 1
  }
  return 0
}

def l107MarkMappedSliceCost (len : ℕ) : ℕ := 55 * len + 25

structure L107MarkMappedInput where
  src : List ℕ
  start : ℕ
  len : ℕ
  inv : List ℕ
  mask : List ℕ

def l107MarkMappedSliceSpec (w : ℕ) : Spec L107MarkMappedInput where
  pre := fun s args => ⨆ (pSrc : ℕ) (pInv : ℕ) (pMask : ℕ),
    ⌜args = [pSrc, s.start, s.len, pInv, pMask] ∧ 1 < 2 ^ w ∧
      s.start + s.len ≤ s.src.length ∧
      (∀ t < s.len, s.src.getD (s.start + t) 0 < s.inv.length ∧
        s.inv.getD (s.src.getD (s.start + t) 0) 0 < s.mask.length) ∧
      pSrc + s.src.length < 2 ^ w ∧ pInv + s.inv.length < 2 ^ w ∧ pMask + s.mask.length < 2 ^ w⌝ *
    Assn.list pSrc s.src * Assn.list pInv s.inv * Assn.list pMask s.mask
  post := fun s args ret => ⨆ (pSrc : ℕ) (pInv : ℕ) (pMask : ℕ),
    ⌜args = [pSrc, s.start, s.len, pInv, pMask] ∧ ret = 0⌝ *
    Assn.list pSrc s.src * Assn.list pInv s.inv *
    Assn.list pMask (l107MarkListMask s.mask (((s.src.drop s.start).take s.len).map fun e => s.inv.getD e 0))

end

public theorem l107MarkMappedSlice_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l107MarkMappedSlice) :
    Meets w p f ((l107MarkMappedSliceSpec w).withCost fun s _ => l107MarkMappedSliceCost s.len) := by
  sep_enter s with hw1 hle hlt hpSrc hpInv hpMask
  rcases s with ⟨src, start, len, inv, mask⟩
  dsimp only [l107MarkMappedSliceCost] at *
  sep_for (fun t (st : ℕ × ℕ) =>
    ⟨[pSrc, start, len, pInv, pMask, t, st.1, st.2], t ≤ len, 42 * (len - t) + 12,
     [Assn.list pSrc src, Assn.list pInv inv,
      Assn.list pMask (l107MarkListMask mask (((src.drop start).take t).map fun e => inv.getD e 0))]⟩) with st
  · have ht : t < len := by wr_omega
    have ⟨he_lt, hidx_lt⟩ := hlt t ht
    rw [List.getD_eq_getElem src 0 (by wr_omega)] at he_lt hidx_lt
    rw [List.getD_eq_getElem inv 0 he_lt] at hidx_lt
    have hmlen := l107MarkListMask_length mask (((src.drop start).take t).map fun e => inv.getD e 0)
    sep_step; (try subst e)
    sep_step; (try subst idx)
    sep_step
    rw [← l107MarkListMask_append_singleton,
      List.take_succ_eq_append_getElem (by simp; wr_omega), List.map_append, List.map_singleton,
      List.getElem_drop, List.getD_eq_getElem inv 0 he_lt]
  · sep_step

/-! ## 6. `l107ScanSurvInnerRow` -/

@[expose] public section

/-- Update an initialized inner-mask row across all `nSurv` surviving cells against `sideP`. -/
wram_def l107ScanSurvInnerRow (markMapP : ℕ) (sphP, survKsP, nSurv, sideP, eInvP, rowP) {
  p1 := mem[sphP + 2]
  nc := mem[sphP + (p1 + 2)]
  for j in 0 .. nSurv {
    k := mem[survKsP + j]
    faPart := 3 + nc + k
    faStart := mem[sphP + (faPart + 1)]
    fa := mem[sphP + faStart]
    s := mem[sideP + fa]
    if s == 1 {
      cPart := 3 + k
      cStart := mem[sphP + (cPart + 1)]
      nPorts := mem[sphP + cStart]
      vOff := cStart + 1 + nPorts
      nVerts := mem[sphP + vOff]
      eOff := vOff + 1 + nVerts
      nEdges := mem[sphP + eOff]
      tmp := markMapP(sphP, eOff + 1, nEdges, eInvP, rowP)
    }
    live := 0
  }
  return 0
}

def l107ScanSurvInnerRowCost (encLen : ℕ) : ℕ := 100 * encLen + 80

structure L107ScanInnerRowInput where
  G : Graph
  n : ℕ
  B : BandSphere G n
  m : ℕ
  q : ℕ
  hmq : m + q ≤ 3 * n
  E_ctr : List ℕ
  eList : List ℕ
  hnd : eList.Nodup
  hsub : ∀ k ∈ B.l107PeelSurvKs m, ∀ e ∈ B.cells[k].edges, e ∈ eList
  i : Fin q
  side : List ℕ

def l107ScanSurvInnerRowSpec (w : ℕ) : Spec L107ScanInnerRowInput where
  pre := fun x args =>
    let survKs := (x.B.l107PeelSurvKs x.m).map Fin.val
    let eInv := l107ChildInvTable x.G.m x.eList
    let row0 := x.eList.map fun e => if e ∈ x.E_ctr then 1 else 0
    ⨆ (pSph : ℕ) (pSurv : ℕ) (pSide : ℕ) (pEInv : ℕ) (pRow : ℕ),
      ⌜args = [pSph, pSurv, survKs.length, pSide, pEInv, pRow] ∧ 4 < 2 ^ w ∧
        x.side.length = x.B.M.F ∧
        (∀ z : Fin x.B.M.F, x.side.getD z.1 0 = 1 ↔
          x.B.M.SameFaceSide
            (x.B.Γ ⟨x.m + x.i.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left x.i.2 x.m)
              (Nat.le_trans x.hmq (Nat.le_add_right _ 2))⟩) z x.B.fOpen) ∧
        pSph + x.B.words.length < 2 ^ w ∧ pSurv + survKs.length < 2 ^ w ∧
        pSide + x.B.M.F < 2 ^ w ∧ pEInv + x.G.m < 2 ^ w ∧ pRow + x.eList.length < 2 ^ w⌝ *
      Assn.list pSph x.B.words * Assn.list pSurv survKs * Assn.list pSide x.side *
      Assn.list pEInv eInv * Assn.list pRow row0
  post := fun x args ret =>
    let survKs := (x.B.l107PeelSurvKs x.m).map Fin.val
    let eInv := l107ChildInvTable x.G.m x.eList
    ⨆ (pSph : ℕ) (pSurv : ℕ) (pSide : ℕ) (pEInv : ℕ) (pRow : ℕ),
      ⌜args = [pSph, pSurv, survKs.length, pSide, pEInv, pRow] ∧ ret = 0⌝ *
      Assn.list pSph x.B.words * Assn.list pSurv survKs * Assn.list pSide x.side *
      Assn.list pEInv eInv * Assn.list pRow (l107ChildInnerMask x.B x.m x.q x.hmq x.E_ctr x.eList x.i)

end

set_option maxHeartbeats 1200000 in
public theorem l107ScanSurvInnerRow_meets {w : ℕ} {p : Program} {f markMapP : ℕ}
    (hp : p.procs[f]? = some (l107ScanSurvInnerRow markMapP))
    (hMark : Meets w p markMapP ((l107MarkMappedSliceSpec w).withCost fun s _ =>
      l107MarkMappedSliceCost s.len)) :
    Meets w p f ((l107ScanSurvInnerRowSpec w).withCost fun x _ =>
      l107ScanSurvInnerRowCost (x.B.cells.flatMap Cell.encode).length) := by
  sep_enter x with hw4 hsideL hsideIff hpSph hpSurv hpSide hpEInv hpRow
  rcases x with ⟨G, n, B, m, q, hmq, E_ctr, eList, hnd, hsub, i, side⟩
  dsimp only [l107ScanSurvInnerRowCost] at *
  have hplen := B.l107p_parts_length
  have hwlen_ge := l107p_words_len_ge B
  have h1add := (l107p_words_meta_bounds B).2
  have hp1_g := l107p_words_get_start B (i := 1) (by wr_omega)
  have hnc_g := l107p_words_get_nc B
  have hsurv_len : ((B.l107PeelSurvKs m).map Fin.val).length = (B.l107PeelSurvKs m).length :=
    List.length_map _
  have hsum_le := l107p_survKs_encode_sum_le B m
  let survKs := (B.l107PeelSurvKs m).map Fin.val
  let eInv := l107ChildInvTable G.m eList
  have heInvL : eInv.length = G.m := by simp [eInv, l107ChildInvTable]
  let remEnc : ℕ → ℕ := fun j => (((B.l107PeelSurvKs m).drop j).map fun k => B.cells[k].encode.length).sum
  have hrem0 : remEnc 0 ≤ (B.cells.flatMap Cell.encode).length := hsum_le
  have h4surv : 4 * (B.l107PeelSurvKs m).length ≤ remEnc 0 := by
    have haux : ∀ ks : List (Fin B.cells.length), 4 * ks.length ≤ (ks.map fun k => B.cells[k].encode.length).sum := by
      intro ks
      induction ks with
      | nil => simp
      | cons k tl ih =>
        have hc := cell_encode_length B.cells[k]
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        wr_omega
    simpa [remEnc] using haux (B.l107PeelSurvKs m)
  sep_step; (try subst p1); rw [hp1_g]
  sep_step; (try subst nc); rw [hnc_g]
  have hrow0 : (eList.map fun e => if e ∈ E_ctr then 1 else 0) =
      l107InnerMaskPref B m q hmq E_ctr eList i 0 := (l107InnerMaskPref_zero B m q hmq E_ctr eList i).symm
  rw [hrow0]
  sep_for (fun j (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pSph, pSurv, survKs.length, pSide, pEInv, pRow, partStart B.parts 1, B.cells.length, j,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1,
      st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.1,
      st.2.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.2.1,
      st.2.2.2.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.2.2.2.1,
      st.2.2.2.2.2.2.2.2.2.2.2.2.2],
     j ≤ (B.l107PeelSurvKs m).length,
     90 * remEnc j + 40,
     [Assn.list pSph B.words, Assn.list pSurv survKs, Assn.list pSide side,
      Assn.list pEInv eInv, Assn.list pRow (l107InnerMaskPref B m q hmq E_ctr eList i j)]⟩) with st
  · have hj : j < (B.l107PeelSurvKs m).length := by wr_omega
    let ck : Fin B.cells.length := (B.l107PeelSurvKs m)[j]'hj
    have hck_mem : ck ∈ B.l107PeelSurvKs m := List.getElem_mem hj
    have hks_g : survKs[j]'(by simp [survKs, hj]) = ck.1 := by
      simp [survKs, ck]
    have hrem_step : remEnc j = B.cells[ck].encode.length + remEnc (j + 1) := by
      dsimp only [remEnc]
      rw [List.drop_eq_getElem_cons hj, List.map_cons, List.sum_cons]
    have hclen := cell_encode_length B.cells[ck]
    have hfaPart_lt : 3 + B.cells.length + ck.1 < B.parts.length := by wr_omega
    have hfaStart_g := l107p_words_get_start B (i := 3 + B.cells.length + ck.1) (by wr_omega)
    have hfa_g := B.l107p_words_getD_faceA ck
    have hfa_add : partStart B.parts (3 + B.cells.length + ck.1) + 2 ≤ B.words.length := by
      have h : partStart B.parts (3 + B.cells.length + ck.1) +
          (B.parts.getD (3 + B.cells.length + ck.1) []).length ≤ B.words.length :=
        partStart_add_le B.parts hfaPart_lt
      rw [B.l107p_parts_getD_ref ck] at h
      have : 2 ≤ (B.refWords ck).length := by simp [BandSphere.refWords]
      wr_omega
    have hfa_lt : (B.refs ck).faceA.1 < B.M.F := (B.refs ck).faceA.2
    sep_step; (try subst k); rw [hks_g]
    sep_step; (try subst faPart)
    sep_step; (try subst faStart); rw [hfaStart_g]
    sep_step; (try subst fa); rw [← List.getD_eq_getElem _ 0 (by wr_omega), hfa_g]
    sep_step; (try subst s)
    sep_step
    · rw [← List.getD_eq_getElem side 0 (by wr_omega)] at hcond
      have hsfs : B.M.SameFaceSide (B.Γ ⟨m + i.1, by wr_omega⟩) (B.refs ck).faceA B.fOpen :=
        (hsideIff (B.refs ck).faceA).mp hcond
      have h3k_lt : 3 + ck.1 < B.parts.length := by wr_omega
      have hcStart_g := l107p_words_get_start B (i := 3 + ck.1) (by wr_omega)
      have hcadd : partStart B.parts (3 + ck.1) + B.cells[ck].encode.length ≤ B.words.length := by
        have h : partStart B.parts (3 + ck.1) + (B.parts.getD (3 + ck.1) []).length ≤ B.words.length :=
          partStart_add_le B.parts h3k_lt
        rwa [B.l107p_parts_getD_cell ck] at h
      have hports_g : B.words.getD (partStart B.parts (3 + ck.1)) 0 = B.cells[ck].ports.length := by
        have h := encParts_getD_part B.parts h3k_lt (j := 0) (by rw [B.l107p_parts_getD_cell ck]; wr_omega)
        rw [Nat.add_zero, B.l107p_parts_getD_cell ck, l107p_cell_encode_getD_portsLen] at h; exact h
      have hverts_g : B.words.getD (partStart B.parts (3 + ck.1) + 1 + B.cells[ck].ports.length) 0 =
          B.cells[ck].verts.length := by
        have h := encParts_getD_part B.parts h3k_lt (j := 1 + B.cells[ck].ports.length)
          (by rw [B.l107p_parts_getD_cell ck]; wr_omega)
        rw [show partStart B.parts (3 + ck.1) + (1 + B.cells[ck].ports.length) =
            partStart B.parts (3 + ck.1) + 1 + B.cells[ck].ports.length by wr_omega,
          B.l107p_parts_getD_cell ck, l107p_cell_encode_getD_vertsLen] at h; exact h
      have hedges_g : B.words.getD (partStart B.parts (3 + ck.1) + 1 + B.cells[ck].ports.length + 1 +
          B.cells[ck].verts.length) 0 = B.cells[ck].edges.length := by
        have h := encParts_getD_part B.parts h3k_lt
          (j := 2 + B.cells[ck].ports.length + B.cells[ck].verts.length)
          (by rw [B.l107p_parts_getD_cell ck]; wr_omega)
        rw [show partStart B.parts (3 + ck.1) + (2 + B.cells[ck].ports.length + B.cells[ck].verts.length) =
            partStart B.parts (3 + ck.1) + 1 + B.cells[ck].ports.length + 1 + B.cells[ck].verts.length by wr_omega,
          B.l107p_parts_getD_cell ck, l107p_cell_encode_getD_edgesLen] at h; exact h
      have heStart_eq : partStart B.parts (3 + ck.1) + 1 + B.cells[ck].ports.length + 1 +
          B.cells[ck].verts.length + 1 =
          partStart B.parts (3 + ck.1) + 3 + B.cells[ck].ports.length + B.cells[ck].verts.length := by wr_omega
      have hEdge_bounds : ∀ t < B.cells[ck].edges.length,
          B.words.getD (partStart B.parts (3 + ck.1) + 3 + B.cells[ck].ports.length +
            B.cells[ck].verts.length + t) 0 < eInv.length ∧
          eInv.getD (B.words.getD (partStart B.parts (3 + ck.1) + 3 + B.cells[ck].ports.length +
            B.cells[ck].verts.length + t) 0) 0 < (l107InnerMaskPref B m q hmq E_ctr eList i j).length := by
        intro t ht
        have hw_get : B.words.getD (partStart B.parts (3 + ck.1) + 3 + B.cells[ck].ports.length +
            B.cells[ck].verts.length + t) 0 = B.cells[ck].edges[t]'ht := by
          have h := encParts_getD_part B.parts h3k_lt
            (j := 3 + B.cells[ck].ports.length + B.cells[ck].verts.length + t)
            (by rw [B.l107p_parts_getD_cell ck]; wr_omega)
          rw [show partStart B.parts (3 + ck.1) + (3 + B.cells[ck].ports.length + B.cells[ck].verts.length + t) =
              partStart B.parts (3 + ck.1) + 3 + B.cells[ck].ports.length + B.cells[ck].verts.length + t by wr_omega,
            B.l107p_parts_getD_cell ck, l107p_cell_encode_getD_edge B.cells[ck] ht] at h; exact h
        rw [hw_get, heInvL, l107InnerMaskPref_length]
        have he_mem_c : B.cells[ck].edges[t]'ht ∈ B.cells[ck].edges := List.getElem_mem ht
        have he_lt : B.cells[ck].edges[t]'ht < G.m :=
          (B.cell_edges B.cells[ck] (List.getElem_mem ck.2) _ he_mem_c).1
        have he_in : B.cells[ck].edges[t]'ht ∈ eList := hsub ck hck_mem _ he_mem_c
        refine ⟨he_lt, ?_⟩
        rw [l107ChildInvTable_getD he_lt]
        exact List.idxOf_lt_length_of_mem he_in
      have hmap_eq : (((B.words.drop (partStart B.parts (3 + ck.1) + 3 + B.cells[ck].ports.length +
          B.cells[ck].verts.length)).take B.cells[ck].edges.length).map fun e => eInv.getD e 0) =
          B.cells[ck].edges.map (l107ChildEInv eList) := by
        rw [l107p_cell_edges_slice B ck]
        apply List.map_congr_left
        intro e he
        exact l107ChildInvTable_getD (B.cell_edges B.cells[ck] (List.getElem_mem ck.2) e he).1
      sep_step; sep_step; (try subst cPart)
      sep_step; sep_step; (try subst cStart); rw [hcStart_g]
      sep_step; sep_step; (try subst nPorts); rw [← List.getD_eq_getElem B.words 0 (by wr_omega), hports_g]
      sep_step; sep_step; (try subst vOff)
      sep_step; sep_step; (try subst nVerts); rw [← List.getD_eq_getElem B.words 0 (by wr_omega), hverts_g]
      sep_step; sep_step; (try subst eOff)
      sep_step; sep_step; (try subst nEdges); rw [← List.getD_eq_getElem B.words 0 (by wr_omega), hedges_g]
      have hrowL := l107InnerMaskPref_length B m q hmq E_ctr eList i j
      rw [← heStart_eq] at hEdge_bounds hmap_eq
      sep_step from (⟨B.words, partStart B.parts (3 + ck.1) + 1 + B.cells[ck].ports.length + 1 +
        B.cells[ck].verts.length + 1, B.cells[ck].edges.length, eInv,
        l107InnerMaskPref B m q hmq E_ctr eList i j⟩ : L107MarkMappedInput)
      rw [hmap_eq, l107InnerMaskPref_succ_pos B m q hmq E_ctr eList hnd i hj (hsub ck hck_mem) hsfs]
      dsimp only [l107MarkMappedSliceCost]
      sep_step
    · rw [← List.getD_eq_getElem side 0 (by wr_omega)] at hcond
      have hnsfs : ¬ B.M.SameFaceSide (B.Γ ⟨m + i.1, by wr_omega⟩) (B.refs ck).faceA B.fOpen :=
        fun h => hcond ((hsideIff (B.refs ck).faceA).mpr h)
      rw [l107InnerMaskPref_succ_neg B m q hmq E_ctr eList i hj hnsfs]
      sep_step; sep_step
  · rw [hsurv_len, l107InnerMaskPref_full]
    sep_step

end MinorDecomp
