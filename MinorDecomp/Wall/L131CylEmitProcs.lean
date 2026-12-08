module

public import MinorDecomp.Wall.L131CylEmitMath
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Core Emitter Procedures for Piece c-4 of Lemma 13.1

This file implements and verifies the first four worker procedures of the Lemma 13.1 cylinder
emitter (piece c-4, `lem:wall-state`, Section 13 of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026)):

1. `l131RendLen`: scans `R.encode` and returns `R.encode.length` in `50 * R.cells.length + 60`
   steps.
2. `l131EmitCopy`: writes header slot `j + 1 := pos` and copies `len` words from `src` to
   `out + pos` in `30 * len + 45` steps.
3. `l131EmitNodeMapCodes`: writes `M.encode` directly from `t0, t1, t2, labCode` tables (supporting
   unlabeled flags `M.lab z = none`) into `out + pos` in `145 * M.F + 60` steps.
4. `l131EmitShrunk`: writes part 6 (`b = 0`) or part 7 (`b = 1`) of `l131CylPartsForm`, i.e.,
   `List.ofFn (fun i : Fin nC => l131PinShrunk R (b ≠ 0) i)`, reading `pPO, pFace, pBase` from
   `pTab` in `90 * nC + 80` steps.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

private lemma l131Emit_set_pref {D pref : List ℕ} {i v : ℕ}
    (hi : pref.length = i) (hlt : i < D.length) :
    (pref ++ D.drop i).set i v = (pref ++ [v]) ++ D.drop (i + 1) := by
  subst hi
  rw [List.set_append, ite_eq_right (by wr_omega), Nat.sub_self, List.append_assoc, List.singleton_append]
  congr 1
  rw [← List.cons_getElem_drop_succ (h := hlt), List.set_cons_zero]

private lemma l131Emit_free_split_map4 (pOut pos F : ℕ) :
    let D := List.replicate F 0
    Assn.free (pOut + pos) (1 + 4 * F) =
      (pOut + pos ↦ 0) * Assn.list (pOut + (pos + 1)) D * Assn.list (pOut + (pos + 1 + F)) D *
      Assn.list (pOut + (pos + 1 + F + F)) D * Assn.list (pOut + (pos + 1 + F + F + F)) D := by
  intro D
  have h1 := Assn.free_add' (pOut + pos) 1 (4 * F)
  rw [Assn.free_succ, Assn.free_zero, mul_one] at h1
  have h2 := Assn.free_add (pOut + (pos + 1)) F (3 * F)
  have h3 := Assn.free_add (pOut + (pos + 1 + F)) F (2 * F)
  have h4 := Assn.free_add (pOut + (pos + 1 + F + F)) F F
  rw [show 1 + 4 * F = 1 + 4 * F from rfl, h1, show pOut + pos + 1 = pOut + (pos + 1) by wr_omega,
      show 4 * F = F + 3 * F by wr_omega, h2, show pOut + (pos + 1) + F = pOut + (pos + 1 + F) by wr_omega,
      show 3 * F = F + 2 * F by wr_omega, h3,
      show pOut + (pos + 1 + F) + F = pOut + (pos + 1 + F + F) by wr_omega,
      show 2 * F = F + F by wr_omega, h4,
      show pOut + (pos + 1 + F + F) + F = pOut + (pos + 1 + F + F + F) by wr_omega]
  simp only [D, mul_assoc, Assn.free]

private lemma nodeMap_encode_eq_tables (M : NodeMap) :
    M.encode = M.F :: (mapT0Table M.toMap ++ mapT1Table M.toMap ++
      mapT2Table M.toMap ++ nodeMapLabCodeTable M) := by
  simp only [NodeMap.encode, Map.encode, mapT0Table, mapT1Table, mapT2Table, nodeMapLabCodeTable,
    List.cons_append, List.append_assoc]
  congr 1
  have hfn : ∀ {α : Type} (f : Fin M.F → α), List.ofFn f = (List.finRange M.F).map f := by
    intro α f; apply List.ext_getElem (by simp); intro i h1 h2; simp
  rw [hfn, hfn, hfn]

@[expose] public section

/-! ## 1. `l131RendLen`: Length of `R.encode` -/

/-- Scan `R.encode` and return `R.encode.length`. -/
wram_def l131RendLen (rPtr) {
  f0 := mem[rPtr + 0]
  pos := 1 + 4 * f0 + 1
  nC := mem[rPtr + pos]
  pos := pos + 1
  for i in 0 .. nC {
    kp := mem[rPtr + pos]
    pos := pos + 1 + kp
    kv := mem[rPtr + pos]
    pos := pos + 1 + kv
    ke := mem[rPtr + pos]
    pos := pos + 1 + ke + 1
  }
  res := pos + 1
  return res
}

/-- Specification of `l131RendLen`. -/
def l131RendLenSpec (w : ℕ) : Spec Rendition where
  pre := fun R args =>
    ⨆ (pR : ℕ),
      ⌜args = [pR] ∧ pR + R.encode.length < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list pR R.encode
  post := fun R args ret =>
    ⨆ (pR : ℕ),
      ⌜args = [pR] ∧ ret = R.encode.length⌝ *
      Assn.list pR R.encode

/-- Step bound for `l131RendLen`. -/
def l131RendLenCost (nC : ℕ) : ℕ := 55 * nC + 60

/-! ## 2. `l131EmitCopy`: Emit a Contiguous Slice as Part `j` -/

/-- Write start offset `pos` into `hdr[j + 1]`, copy `len` words from `src` to `out + pos`,
and return `pos + len`. -/
wram_def l131EmitCopy (src, len, out, pos, hdr, j) {
  mem[hdr + j + 1] := pos
  for k in 0 .. len {
    v := mem[src + k]
    mem[out + pos + k] := v
  }
  res := pos + len
  return res
}

/-- Specification of `l131EmitCopy`. -/
def l131EmitCopySpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (S, off, len, H, j, pos) args =>
    ⨆ (pS : ℕ) (pOut : ℕ) (pHdr : ℕ),
      ⌜args = [pS + off, len, pOut, pos, pHdr, j] ∧
        off + len ≤ S.length ∧
        j + 1 < H.length ∧
        pS + S.length < 2 ^ w ∧
        pOut + pos + len < 2 ^ w ∧
        pHdr + H.length < 2 ^ w ∧
        1 < 2 ^ w⌝ *
      Assn.list pS S * Assn.list pHdr H * Assn.free (pOut + pos) len
  post := fun (S, off, len, H, j, pos) args ret =>
    ⨆ (pS : ℕ) (pOut : ℕ) (pHdr : ℕ),
      ⌜args = [pS + off, len, pOut, pos, pHdr, j] ∧ ret = pos + len⌝ *
      Assn.list pS S * Assn.list pHdr (H.set (j + 1) pos) *
      Assn.list (pOut + pos) ((S.drop off).take len)

/-- Step bound for `l131EmitCopy`. -/
def l131EmitCopyCost (len : ℕ) : ℕ := 35 * len + 45

/-! ## 3. `l131EmitNodeMapCodes`: Emit `M.encode` from Code Tables -/

/-- Write `M.encode` directly from `(t0, t1, t2, labCode)` tables into `out + pos`,
returning `pos + 1 + 4 * F`. Works even when `M.lab z = none`. -/
wram_def l131EmitNodeMapCodes (t0Ptr, t1Ptr, t2Ptr, labCPtr, F, out, pos) {
  mem[out + pos] := F
  b0 := pos + 1
  b1 := b0 + F
  b2 := b1 + F
  b3 := b2 + F
  for z in 0 .. F {
    a0 := mem[t0Ptr + z]; mem[out + b0 + z] := a0
    a1 := mem[t1Ptr + z]; mem[out + b1 + z] := a1
    a2 := mem[t2Ptr + z]; mem[out + b2 + z] := a2
    lc := mem[labCPtr + z]; mem[out + b3 + z] := lc
  }
  res := b3 + F
  return res
}

/-- Specification of `l131EmitNodeMapCodes`. -/
def l131EmitNodeMapCodesSpec (w : ℕ) : Spec (NodeMap × ℕ) where
  pre := fun (M, pos) args =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLabC : ℕ) (pOut : ℕ),
      ⌜args = [pT0, pT1, pT2, pLabC, M.F, pOut, pos] ∧
        pT0 + M.F < 2 ^ w ∧ pT1 + M.F < 2 ^ w ∧ pT2 + M.F < 2 ^ w ∧ pLabC + M.F < 2 ^ w ∧
        pOut + pos + (1 + 4 * M.F) < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table M.toMap) * Assn.list pT1 (mapT1Table M.toMap) *
      Assn.list pT2 (mapT2Table M.toMap) * Assn.list pLabC (nodeMapLabCodeTable M) *
      Assn.free (pOut + pos) (1 + 4 * M.F)
  post := fun (M, pos) args ret =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLabC : ℕ) (pOut : ℕ),
      ⌜args = [pT0, pT1, pT2, pLabC, M.F, pOut, pos] ∧ ret = pos + 1 + 4 * M.F⌝ *
      Assn.list pT0 (mapT0Table M.toMap) * Assn.list pT1 (mapT1Table M.toMap) *
      Assn.list pT2 (mapT2Table M.toMap) * Assn.list pLabC (nodeMapLabCodeTable M) *
      Assn.list (pOut + pos) M.encode

/-- Step bound for `l131EmitNodeMapCodes`. -/
def l131EmitNodeMapCodesCost (F : ℕ) : ℕ := 150 * F + 60

/-! ## 4. `l131EmitShrunk`: Emit Shrunk-Face Table (Part 6 or Part 7) -/

/-- Write `List.ofFn (fun i : Fin nC => l131PinShrunk R (b ≠ 0) i)` at `out + pos` using the
`pPO, pFace, pBase` pointers from descriptor `pTab`, returning `pos + nC`.
Pass `b = 0` for `false` (part 6) and `b = 1` for `true` (part 7). -/
wram_def l131EmitShrunk (pTab, nC, ctr, b, out, pos) {
  pPO := mem[pTab + 6]
  pFace := mem[pTab + 8]
  pBase := mem[pTab + 9]
  add2 := b + b
  for i in 0 .. nC {
    if i == ctr {
      fc := mem[pFace + i]
      mem[out + pos + i] := fc
    } else {
      p0 := mem[pPO + i]
      p1 := mem[pPO + i + 1]
      kp := p1 - p0
      if kp == 2 {
        bs := mem[pBase + i]
        mem[out + pos + i] := bs + add2
      } else {
        if kp == 3 {
          bs := mem[pBase + i]
          mem[out + pos + i] := bs + 2
        } else {
          fc := mem[pFace + i]
          mem[out + pos + i] := fc
        }
      }
    }
  }
  res := pos + nC
  return res
}

/-- Specification of `l131EmitShrunk`. -/
def l131EmitShrunkSpec (w : ℕ) : Spec (Society × Rendition × L131CylTabPtrs × Bool × ℕ) where
  pre := fun (S, R, pt, b, pos) args =>
    let nC := R.cells.length
    let fP := fun k => (R.cells.getD k emptyCell).ports
    ⨆ (pTab : ℕ) (pOut : ℕ),
      ⌜args = [pTab, nC, R.center, if b then 1 else 0, pOut, pos] ∧
        R.IsRendition S ∧ R.IsCylindrical ∧
        pt.Fits R S w ∧
        pTab + 12 < 2 ^ w ∧
        R.center < 2 ^ w ∧
        pOut + pos + nC < 2 ^ w ∧
        12 < 2 ^ w⌝ *
      Assn.list pTab (pt.desc (l131PinMap R).F) *
      Assn.list pt.pPO (offsets nC fP) *
      Assn.list pt.pFace (R.cells.map Cell.face) *
      Assn.list pt.pBase ((List.range nC).map (l131PinBase R)) *
      Assn.free (pOut + pos) nC
  post := fun (_, R, pt, b, pos) args ret =>
    let nC := R.cells.length
    let fP := fun k => (R.cells.getD k emptyCell).ports
    ⨆ (pTab : ℕ) (pOut : ℕ),
      ⌜args = [pTab, nC, R.center, if b then 1 else 0, pOut, pos] ∧ ret = pos + nC⌝ *
      Assn.list pTab (pt.desc (l131PinMap R).F) *
      Assn.list pt.pPO (offsets nC fP) *
      Assn.list pt.pFace (R.cells.map Cell.face) *
      Assn.list pt.pBase ((List.range nC).map (l131PinBase R)) *
      Assn.list (pOut + pos) (List.ofFn fun i : Fin nC => l131PinShrunk R b i)

/-- Step bound for `l131EmitShrunk`. -/
def l131EmitShrunkCost (nC : ℕ) : ℕ := 95 * nC + 85

end

/-! ## Proofs -/

/-- `l131RendLen` meets `l131RendLenSpec` in `55 * R.cells.length + 60` steps. -/
public theorem l131RendLen_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131RendLen) :
    Meets w p f ((l131RendLenSpec w).withCost fun R _ => l131RendLenCost R.cells.length) := by
  sep_enter R with hpR hw4
  dsimp only [l131RendLenCost]
  obtain ⟨hRlen, hF0_get, _, _, hnC_get, _⟩ := rendition_encode_map_getElem R
  let nC := R.cells.length
  sep_step; subst f0; rw [hF0_get]
  sep_step; subst pos
  sep_step; subst nC_1; rw [hnC_get]
  sep_step; try subst pos
  have hpos0 : 1 + 4 * R.map.F + 1 + 1 = cellEncOffset R 0 := by simp [cellEncOffset]
  rw [hpos0]
  sep_for (fun i (st : ℕ × ℕ × ℕ) =>
    ⟨[pR, R.map.F, cellEncOffset R i, nC, i, st.1, st.2.1, st.2.2, 0],
     i ≤ nC,
     40 * (nC - i) + 20,
     [Assn.list pR R.encode]⟩) with st
  · have hi : i < nC := by wr_omega
    obtain ⟨hnext, hlt, hkp, _, hkv, hke, _, _⟩ := c1_rendition_encode_cell_slice R i hi
    have hkp' : R.encode[cellEncOffset R i]'(by wr_omega) = (R.cells[i]'hi).ports.length := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hkp
    have hkv' : R.encode[cellEncOffset R i + 1 + (R.cells[i]'hi).ports.length]'(by wr_omega) =
        (R.cells[i]'hi).verts.length := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hkv
    have hke' : R.encode[cellEncOffset R i + 1 + (R.cells[i]'hi).ports.length + 1 +
        (R.cells[i]'hi).verts.length]'(by wr_omega) = (R.cells[i]'hi).edges.length := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hke
    sep_step; subst kp; rw [hkp']
    sep_step; try subst pos
    sep_step; subst kv; rw [hkv']
    sep_step; try subst pos
    sep_step; subst ke; rw [hke']
    sep_step
  · have hfin : cellEncOffset R nC + 1 = R.encode.length := by
      simp only [cellEncOffset, nC, List.take_length]; wr_omega
    have hfin_lt : cellEncOffset R R.cells.length + 1 < 2 ^ w := by
      have : cellEncOffset R R.cells.length + 1 = R.encode.length := hfin
      wr_omega
    sep_step
    sep_step

/-- `l131EmitCopy` meets `l131EmitCopySpec` in `35 * len + 45` steps. -/
public theorem l131EmitCopy_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131EmitCopy) :
    Meets w p f ((l131EmitCopySpec w).withCost fun x _ => l131EmitCopyCost x.2.2.1) := by
  sep_enter ⟨S, off, len, H, j, pos⟩ with hoff hj hpS hpOut hpHdr hw1
  dsimp only [l131EmitCopyCost]
  let D := List.replicate len 0
  let slPref (k : ℕ) := (S.drop off).take k
  have hDlen : D.length = len := List.length_replicate
  have hsl_len : ∀ k ≤ len, (slPref k).length = k := fun k hk => by simp [slPref]; wr_omega
  have hinit : Assn.free (pOut + pos) len = Assn.list (pOut + pos) (slPref 0 ++ D.drop 0) := by
    simp [Assn.free, slPref, D]
  sep_apply hinit
  sep_step
  sep_for (fun k (st : ℕ) =>
    ⟨[pS + off, len, pOut, pos, pHdr, j, k, st, 0],
     k ≤ len,
     20 * (len - k) + 18,
     [Assn.list pS S, Assn.list pHdr (H.set (j + 1) pos),
      Assn.list (pOut + pos) (slPref k ++ D.drop k)]⟩) with st
  · have hk : k < len := by wr_omega
    have hidx : off + k < S.length := by wr_omega
    have hcur_len : (slPref k ++ D.drop k).length = len := by
      simp [hsl_len k (le_of_lt hk), hDlen]; wr_omega
    have hset : (slPref k ++ D.drop k).set k (S[off + k]'hidx) = slPref (k + 1) ++ D.drop (k + 1) := by
      rw [l131Emit_set_pref (hsl_len k (le_of_lt hk)) (by wr_omega)]
      congr 1
      dsimp only [slPref]
      rw [List.take_succ_eq_append_getElem (by simp; wr_omega), List.getElem_drop]
    sep_step; try subst v
    sep_step
  · have hfin : slPref len ++ D.drop len = (S.drop off).take len := by simp [slPref, D]
    rw [hfin]
    sep_step
    sep_step

/-- `l131EmitNodeMapCodes` meets `l131EmitNodeMapCodesSpec` in `150 * M.F + 60` steps. -/
public theorem l131EmitNodeMapCodes_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131EmitNodeMapCodes) :
    Meets w p f ((l131EmitNodeMapCodesSpec w).withCost fun x _ => l131EmitNodeMapCodesCost x.1.F) := by
  sep_enter ⟨M, pos⟩ with hpT0 hpT1 hpT2 hpLabC hpOut hw1
  dsimp only [l131EmitNodeMapCodesCost]
  let F := M.F
  let D := List.replicate F 0
  have hDlen : D.length = F := List.length_replicate
  have hT0_l : (mapT0Table M.toMap).length = F := mapT0Table_length M.toMap
  have hT1_l : (mapT1Table M.toMap).length = F := mapT1Table_length M.toMap
  have hT2_l : (mapT2Table M.toMap).length = F := mapT2Table_length M.toMap
  have hLC_l : (nodeMapLabCodeTable M).length = F := nodeMapLabCodeTable_length M
  have hsplit := l131Emit_free_split_map4 pOut pos F
  sep_apply hsplit
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  have hD0 : Assn.list (pOut + (pos + 1)) D =
      Assn.list (pOut + (pos + 1)) ((mapT0Table M.toMap).take 0 ++ D.drop 0) := by simp [D]
  have hD1 : Assn.list (pOut + (pos + 1 + F)) D =
      Assn.list (pOut + (pos + 1 + F)) ((mapT1Table M.toMap).take 0 ++ D.drop 0) := by simp [D]
  have hD2 : Assn.list (pOut + (pos + 1 + F + F)) D =
      Assn.list (pOut + (pos + 1 + F + F)) ((mapT2Table M.toMap).take 0 ++ D.drop 0) := by simp [D]
  have hD3 : Assn.list (pOut + (pos + 1 + F + F + F)) D =
      Assn.list (pOut + (pos + 1 + F + F + F)) ((nodeMapLabCodeTable M).take 0 ++ D.drop 0) := by
    simp [D]
  sep_apply hD0; sep_apply hD1; sep_apply hD2; sep_apply hD3
  sep_for (fun z (st : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pT0, pT1, pT2, pLabC, F, pOut, pos, pos + 1, pos + 1 + F, pos + 1 + F + F,
      pos + 1 + F + F + F, z, st.1, st.2.1, st.2.2.1, st.2.2.2, 0],
     z ≤ F,
     135 * (F - z) + 20,
     [Assn.list pT0 (mapT0Table M.toMap),
      Assn.list pT1 (mapT1Table M.toMap),
      Assn.list pT2 (mapT2Table M.toMap),
      Assn.list pLabC (nodeMapLabCodeTable M),
      pOut + pos ↦ F,
      Assn.list (pOut + (pos + 1)) ((mapT0Table M.toMap).take z ++ D.drop z),
      Assn.list (pOut + (pos + 1 + F)) ((mapT1Table M.toMap).take z ++ D.drop z),
      Assn.list (pOut + (pos + 1 + F + F)) ((mapT2Table M.toMap).take z ++ D.drop z),
      Assn.list (pOut + (pos + 1 + F + F + F)) ((nodeMapLabCodeTable M).take z ++ D.drop z)]⟩) with st
  · have hz : z < F := by wr_omega
    have hset0 : ((mapT0Table M.toMap).take z ++ D.drop z).set z ((mapT0Table M.toMap)[z]'(by wr_omega)) =
        (mapT0Table M.toMap).take (z + 1) ++ D.drop (z + 1) := by
      rw [l131Emit_set_pref (by simp [hT0_l]; wr_omega) (by wr_omega),
          List.take_succ_eq_append_getElem (by wr_omega)]
    have hset1 : ((mapT1Table M.toMap).take z ++ D.drop z).set z ((mapT1Table M.toMap)[z]'(by wr_omega)) =
        (mapT1Table M.toMap).take (z + 1) ++ D.drop (z + 1) := by
      rw [l131Emit_set_pref (by simp [hT1_l]; wr_omega) (by wr_omega),
          List.take_succ_eq_append_getElem (by wr_omega)]
    have hset2 : ((mapT2Table M.toMap).take z ++ D.drop z).set z ((mapT2Table M.toMap)[z]'(by wr_omega)) =
        (mapT2Table M.toMap).take (z + 1) ++ D.drop (z + 1) := by
      rw [l131Emit_set_pref (by simp [hT2_l]; wr_omega) (by wr_omega),
          List.take_succ_eq_append_getElem (by wr_omega)]
    have hset3 : ((nodeMapLabCodeTable M).take z ++ D.drop z).set z ((nodeMapLabCodeTable M)[z]'(by wr_omega)) =
        (nodeMapLabCodeTable M).take (z + 1) ++ D.drop (z + 1) := by
      rw [l131Emit_set_pref (by simp [hLC_l]; wr_omega) (by wr_omega),
          List.take_succ_eq_append_getElem (by wr_omega)]
    sep_step; try subst a0
    sep_step; rw [hset0]
    sep_step; try subst a1
    sep_step; rw [hset1]
    sep_step; try subst a2
    sep_step; rw [hset2]
    sep_step; try subst lc
    sep_step
  · have hfin0 : (mapT0Table M.toMap).take F ++ D.drop F = mapT0Table M.toMap := by
      simp [D, List.take_of_length_le hT0_l.le]
    have hfin1 : (mapT1Table M.toMap).take F ++ D.drop F = mapT1Table M.toMap := by
      simp [D, List.take_of_length_le hT1_l.le]
    have hfin2 : (mapT2Table M.toMap).take F ++ D.drop F = mapT2Table M.toMap := by
      simp [D, List.take_of_length_le hT2_l.le]
    have hfin3 : (nodeMapLabCodeTable M).take F ++ D.drop F = nodeMapLabCodeTable M := by
      simp [D, List.take_of_length_le hLC_l.le]
    rw [hfin0, hfin1, hfin2, hfin3]
    have hjoin : (pOut + pos ↦ F) * Assn.list (pOut + (pos + 1)) (mapT0Table M.toMap) *
        Assn.list (pOut + (pos + 1 + F)) (mapT1Table M.toMap) *
        Assn.list (pOut + (pos + 1 + F + F)) (mapT2Table M.toMap) *
        Assn.list (pOut + (pos + 1 + F + F + F)) (nodeMapLabCodeTable M) =
        Assn.list (pOut + pos) M.encode := by
      rw [nodeMap_encode_eq_tables, Assn.list_cons, Assn.list_append, Assn.list_append,
          Assn.list_append]
      simp only [List.length_append, hT0_l, hT1_l, hT2_l,
        show pOut + pos + 1 = pOut + (pos + 1) by wr_omega,
        show pOut + (pos + 1) + F = pOut + (pos + 1 + F) by wr_omega,
        show pOut + (pos + 1) + (F + F) = pOut + (pos + 1 + F + F) by wr_omega,
        show pOut + (pos + 1) + (F + F + F) = pOut + (pos + 1 + F + F + F) by wr_omega,
        mul_assoc]
      rfl
    sep_apply hjoin
    sep_step
    sep_step

/-- `l131EmitShrunk` meets `l131EmitShrunkSpec` in `95 * R.cells.length + 85` steps. -/
public theorem l131EmitShrunk_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131EmitShrunk) :
    Meets w p f ((l131EmitShrunkSpec w).withCost fun x _ => l131EmitShrunkCost x.2.1.cells.length) := by
  sep_enter ⟨S, R, pt, b, pos⟩ with hR hCyl hFits hpTab hctrW hpOut hw12
  dsimp only [l131EmitShrunkCost]
  have hpLab : pt.pLab + (l131PinMap R).F < 2 ^ w := hFits.2.2.2.1
  have hpPO : pt.pPO + R.cells.length + 1 < 2 ^ w := hFits.2.2.2.2.2.1
  have hpFace : pt.pFace + R.cells.length < 2 ^ w := hFits.2.2.2.2.2.2.2.1
  have hpBase : pt.pBase + R.cells.length < 2 ^ w := hFits.2.2.2.2.2.2.2.2.1
  clear hFits
  let nC := R.cells.length
  let fP := fun k => (R.cells.getD k emptyCell).ports
  let tgt : List ℕ := List.ofFn fun i : Fin nC => l131PinShrunk R b i
  let D := List.replicate nC 0
  have htgt_l : tgt.length = nC := by simp [tgt]
  have hDlen : D.length = nC := List.length_replicate
  have hPO_l : (offsets nC fP).length = nC + 1 := by simp [offsets]
  have hFace_l : (R.cells.map Cell.face).length = nC := by simp [nC]
  have hBase_l : ((List.range nC).map (l131PinBase R)).length = nC := by simp
  have hinit : Assn.free (pOut + pos) nC = Assn.list (pOut + pos) (tgt.take 0 ++ D.drop 0) := by
    simp [Assn.free, D]
  sep_apply hinit
  have hdesc6 : (pt.desc (l131PinMap R).F)[6]'(by simp [L131CylTabPtrs.desc]) = pt.pPO := rfl
  have hdesc8 : (pt.desc (l131PinMap R).F)[8]'(by simp [L131CylTabPtrs.desc]) = pt.pFace := rfl
  have hdesc9 : (pt.desc (l131PinMap R).F)[9]'(by simp [L131CylTabPtrs.desc]) = pt.pBase := rfl
  have hdesc_l : (pt.desc (l131PinMap R).F).length = 12 := rfl
  sep_step; subst pPO; rw [hdesc6]
  sep_step; subst pFace; rw [hdesc8]
  sep_step; subst pBase; rw [hdesc9]
  have hb_lt : (if b then 1 else 0) + (if b then 1 else 0) < 2 ^ w := by split_ifs <;> wr_omega
  sep_step; subst add2
  let add2V : ℕ := if b then 2 else 0
  have hadd2 : (if b then 1 else 0) + (if b then 1 else 0) = add2V := by cases b <;> rfl
  rw [hadd2]
  sep_for (fun i (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pTab, nC, R.center, if b then 1 else 0, pOut, pos, pt.pPO, pt.pFace, pt.pBase, add2V,
      i, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2, 0],
     i ≤ nC,
     80 * (nC - i) + 25,
     [Assn.list pTab (pt.desc (l131PinMap R).F),
      Assn.list pt.pPO (offsets nC fP),
      Assn.list pt.pFace (R.cells.map Cell.face),
      Assn.list pt.pBase ((List.range nC).map (l131PinBase R)),
      Assn.list (pOut + pos) (tgt.take i ++ D.drop i)]⟩) with st
  · have hi : i < nC := by wr_omega
    have hset_val : ∀ v, v = l131PinShrunk R b i →
        (tgt.take i ++ D.drop i).set i v = tgt.take (i + 1) ++ D.drop (i + 1) := by
      intro v hv
      rw [l131Emit_set_pref (by simp [htgt_l]; wr_omega) (by wr_omega),
          List.take_succ_eq_append_getElem (by wr_omega)]
      congr 2; simp [tgt, hv]
    sep_step
    · -- i = R.center
      have hval0 : (R.cells.map Cell.face)[i]'(by wr_omega) = l131PinShrunk R b i := by
        unfold l131PinShrunk; rw [dite_eq_left hhi, ite_eq_left hcond]; simp
      sep_step; try subst fc
      sep_step
      exact hset_val _ hval0
    · -- i ≠ R.center
      have hPO_i : (offsets nC fP)[i]'(by wr_omega) = start fP i := by simp [offsets, fP]
      have hPO_i1 : (offsets nC fP)[i + 1]'(by wr_omega) = start fP (i + 1) := by simp [offsets, fP]
      have hkp_eq : start fP (i + 1) - start fP i = (R.cells[i]'hi).ports.length := by
        rw [start_succ, Nat.add_sub_cancel_left]
        dsimp only [fP]; rw [List.getD_eq_getElem _ _ hi]
      have hstart_le : start fP i ≤ start fP (i + 1) := start_mono fP (by wr_omega)
      sep_step; subst p0; rw [hPO_i]
      sep_step; subst p1; rw [hPO_i1]
      sep_step; subst kp; rw [hkp_eq]
      obtain ⟨hb2, hb3⟩ := l131PinBase_add_le_l131PinMap_F hR hCyl ⟨i, hi⟩ hcond
      dsimp only [Fin.getElem_fin] at hb2 hb3
      sep_step
      · -- kp = 2
        have hbase_g : ((List.range nC).map (l131PinBase R))[i]'(by wr_omega) = l131PinBase R i := by simp
        have hfit : l131PinBase R i + add2V < 2 ^ w := by
          have := hb2 hcond_1; dsimp only [add2V]; cases b <;> simp <;> wr_omega
        have hval : l131PinBase R i + add2V = l131PinShrunk R b i := by
          unfold l131PinShrunk; rw [dite_eq_left hhi, ite_eq_right hcond, ite_eq_left hcond_1]
        sep_step; subst bs; rw [hbase_g]
        sep_step
      · sep_step
        · -- kp = 3
          have hbase_g : ((List.range nC).map (l131PinBase R))[i]'(by wr_omega) = l131PinBase R i := by simp
          have hfit : l131PinBase R i + 2 < 2 ^ w := by have := hb3 hcond_2; wr_omega
          have hval : l131PinBase R i + 2 = l131PinShrunk R b i := by
            unfold l131PinShrunk
            rw [dite_eq_left hhi, ite_eq_right hcond, ite_eq_right hcond_1, ite_eq_left hcond_2]
          sep_step; subst bs; rw [hbase_g]
          sep_step
        · -- kp ∉ {2, 3}
          have hval : (R.cells.map Cell.face)[i]'(by wr_omega) = l131PinShrunk R b i := by
            unfold l131PinShrunk
            rw [dite_eq_left hhi, ite_eq_right hcond, ite_eq_right hcond_1, ite_eq_right hcond_2]
            simp
          sep_step; try subst fc
          sep_step
  · have hfin : tgt.take nC ++ D.drop nC = tgt := by simp [D, List.take_of_length_le htgt_l.le]
    rw [hfin]
    sep_step
    sep_step

end MinorDecomp.Wall
