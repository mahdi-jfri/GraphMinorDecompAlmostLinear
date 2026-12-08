module

public import MinorDecomp.Wall.L131CylEmitProcs2
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Fixed-Parts Emitter Helpers (Parts 0–8) for Piece c-4 of Lemma 13.1

This file defines the input bundle `L131CylEmitInput`, length `l131CylEmitLen`, step budget
`l131CylEmitCost`, and the two helper procedures that emit the 9 fixed header/table parts of
`encParts ps` (parameterized by an abstract `ps : List (List ℕ)` so `whnf` never reduces
`l131CylPartsForm`):

1. `l131EmitParts0to4`: writes header slot 0 (`9 + 5 * σ + nC`) and parts 0–4
   (`[σ, σ, nC]`, `S.graph.encode`, `S.sites`, `R.encode`, `(l131PinMap R).encode`).
2. `l131EmitParts5to8`: writes parts 5–8 (`[R.outer, ctrFace]`, shrunk faces for `false` and `true`,
   and `List.replicate nC 0`).
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-! ## 1. Input Bundle, Length, and Cost -/

/-- Input bundle for `l131CylEmit`. -/
structure L131CylEmitInput where
  S : Society
  R : Rendition
  hR : R.IsRendition S
  hCyl : R.IsCylindrical
  σ : ℕ
  C : Fin σ → Cycle
  P : Fin σ → Path
  masks : Fin σ → List ℕ
  pTab : ℕ
  pS : ℕ
  pR : ℕ
  pC : ℕ
  pP : ℕ
  pMask : ℕ
  hp : ℕ
  rem : ℕ

/-- Combined input encoding length for `l131CylEmit`. -/
def l131CylEmitLen (x : L131CylEmitInput) : ℕ :=
  x.S.encode.length + x.R.encode.length +
    (encodeCycles (List.ofFn x.C)).length +
    (Transaction.encode ⟨List.ofFn x.P⟩).length +
    (List.flatten (List.ofFn x.masks)).length

/-- Linear step bound for `l131CylEmit`. -/
def l131CylEmitCost (x : L131CylEmitInput) : ℕ :=
  1000 * (l131CylEmitLen x + (l131PinMap x.R).F + 1)

/-! ## 2. `l131EmitParts0to4` and `l131EmitParts5to8` -/

/-- Write header slot 0 (`9 + 5 * σ + nC`) and parts 0–4 of `ps`, returning `partStart ps 5`. -/
wram_def l131EmitParts0to4 (copyP emitMapP : ℕ) (pTab, pS, pR, σ, hp, m, nC, rLen) {
  pT0 := mem[pTab + 0]
  pT1 := mem[pTab + 1]
  pT2 := mem[pTab + 2]
  pLabC := mem[pTab + 4]
  fFin := mem[pTab + 5]
  numP := 9 + 5 * σ + nC
  mem[hp + 0] := numP
  pos := numP + 2
  mem[hp + 1] := pos
  mem[hp + pos] := σ
  mem[hp + pos + 1] := σ
  mem[hp + pos + 2] := nC
  pos := pos + 3
  gLen := 2 + 2 * m
  pos := copyP(pS, gLen, hp, pos, hp, 1)
  sLen := mem[pS + gLen]
  pos := copyP(pS + gLen + 1, sLen, hp, pos, hp, 2)
  pos := copyP(pR, rLen, hp, pos, hp, 3)
  mem[hp + 5] := pos
  pos := emitMapP(pT0, pT1, pT2, pLabC, fFin, hp, pos)
  return pos
}

/-- Specification of `l131EmitParts0to4` (parameterized by an abstract `ps : List (List ℕ)`). -/
def l131EmitParts0to4Spec (w : ℕ) :
    Spec (Society × Rendition × ℕ × L131CylTabPtrs × List (List ℕ)) where
  pre := fun (S, R, σ, pt, ps) args =>
    let M' := l131PinMap R
    let L := (encParts ps).length
    ⨆ (pTab : ℕ) (pS : ℕ) (pR : ℕ) (hp : ℕ),
      ⌜args = [pTab, pS, pR, σ, hp, S.graph.m, R.cells.length, R.encode.length] ∧
        ps.length = 9 + 5 * σ + R.cells.length ∧
        ps.getD 0 [] = [σ, σ, R.cells.length] ∧
        ps.getD 1 [] = S.graph.encode ∧
        ps.getD 2 [] = S.sites ∧
        ps.getD 3 [] = R.encode ∧
        ps.getD 4 [] = M'.encode ∧
        pt.Fits R S w ∧
        pTab + 12 < 2 ^ w ∧
        pS + S.encode.length < 2 ^ w ∧
        pR + R.encode.length < 2 ^ w ∧
        hp + L < 2 ^ w ∧
        23 < 2 ^ w⌝ *
      Assn.list pTab (pt.desc M'.F) *
      Assn.list pt.pT0 (mapT0Table M'.toMap) *
      Assn.list pt.pT1 (mapT1Table M'.toMap) *
      Assn.list pt.pT2 (mapT2Table M'.toMap) *
      Assn.list pt.pLabC (List.ofFn fun z => labCode (M'.lab z)) *
      Assn.list pS S.encode *
      Assn.list pR R.encode *
      Assn.list hp (List.replicate (ps.length + 2) 0) *
      Assn.free (hp + partStart ps 0) (L - partStart ps 0)
  post := fun (S, R, σ, pt, ps) args ret =>
    let M' := l131PinMap R
    let L := (encParts ps).length
    ⨆ (pTab : ℕ) (pS : ℕ) (pR : ℕ) (hp : ℕ),
      ⌜args = [pTab, pS, pR, σ, hp, S.graph.m, R.cells.length, R.encode.length] ∧
        ret = partStart ps 5⌝ *
      Assn.list pTab (pt.desc M'.F) *
      Assn.list pt.pT0 (mapT0Table M'.toMap) *
      Assn.list pt.pT1 (mapT1Table M'.toMap) *
      Assn.list pt.pT2 (mapT2Table M'.toMap) *
      Assn.list pt.pLabC (List.ofFn fun z => labCode (M'.lab z)) *
      Assn.list pS S.encode *
      Assn.list pR R.encode *
      Assn.list hp (l131EncHdrPref ps 5) *
      Assn.list (hp + (ps.length + 2)) (ps.take 5).flatten *
      Assn.free (hp + partStart ps 5) (L - partStart ps 5)

/-- Step bound for `l131EmitParts0to4`. -/
def l131EmitParts0to4Cost (S : Society) (R : Rendition) : ℕ :=
  l131EmitCopyCost (2 + 2 * S.graph.m) +
  l131EmitCopyCost S.sites.length +
  l131EmitCopyCost R.encode.length +
  l131EmitNodeMapCodesCost (l131PinMap R).F + 220

/-- Write parts 5–8 of `ps`, returning `partStart ps 9`. -/
wram_def l131EmitParts5to8 (shrunkP : ℕ) (pTab, nC, outer, ctr, ctrFace, hp, pos) {
  mem[hp + 6] := pos
  mem[hp + pos] := outer
  mem[hp + pos + 1] := ctrFace
  pos := pos + 2
  mem[hp + 7] := pos
  pos := shrunkP(pTab, nC, ctr, 0, hp, pos)
  mem[hp + 8] := pos
  pos := shrunkP(pTab, nC, ctr, 1, hp, pos)
  mem[hp + 9] := pos
  pos := pos + nC
  return pos
}

/-- Specification of `l131EmitParts5to8` (parameterized by an abstract `ps : List (List ℕ)`). -/
def l131EmitParts5to8Spec (w : ℕ) :
    Spec (Society × Rendition × L131CylTabPtrs × List (List ℕ)) where
  pre := fun (S, R, pt, ps) args =>
    let M' := l131PinMap R
    let nC := R.cells.length
    let fP := fun k => (R.cells.getD k emptyCell).ports
    let L := (encParts ps).length
    ⨆ (pTab : ℕ) (hp : ℕ),
      ⌜args = [pTab, nC, R.outer, R.center, (R.cells.getD R.center emptyCell).face,
          hp, partStart ps 5] ∧
        R.IsRendition S ∧ R.IsCylindrical ∧
        9 ≤ ps.length ∧
        ps.getD 5 [] = [R.outer, (R.cells.getD R.center emptyCell).face] ∧
        ps.getD 6 [] = List.ofFn (fun i : Fin nC => l131PinShrunk R false i) ∧
        ps.getD 7 [] = List.ofFn (fun i : Fin nC => l131PinShrunk R true i) ∧
        ps.getD 8 [] = List.replicate nC 0 ∧
        pt.Fits R S w ∧
        pTab + 12 < 2 ^ w ∧
        R.center < 2 ^ w ∧
        hp + L < 2 ^ w ∧
        12 < 2 ^ w⌝ *
      Assn.list pTab (pt.desc M'.F) *
      Assn.list pt.pPO (offsets nC fP) *
      Assn.list pt.pFace (R.cells.map Cell.face) *
      Assn.list pt.pBase ((List.range nC).map (l131PinBase R)) *
      Assn.list hp (l131EncHdrPref ps 5) *
      Assn.list (hp + (ps.length + 2)) (ps.take 5).flatten *
      Assn.free (hp + partStart ps 5) (L - partStart ps 5)
  post := fun (_, R, pt, ps) args ret =>
    let M' := l131PinMap R
    let nC := R.cells.length
    let fP := fun k => (R.cells.getD k emptyCell).ports
    let L := (encParts ps).length
    ⨆ (pTab : ℕ) (hp : ℕ),
      ⌜args = [pTab, nC, R.outer, R.center, (R.cells.getD R.center emptyCell).face,
          hp, partStart ps 5] ∧
        ret = partStart ps 9⌝ *
      Assn.list pTab (pt.desc M'.F) *
      Assn.list pt.pPO (offsets nC fP) *
      Assn.list pt.pFace (R.cells.map Cell.face) *
      Assn.list pt.pBase ((List.range nC).map (l131PinBase R)) *
      Assn.list hp (l131EncHdrPref ps 9) *
      Assn.list (hp + (ps.length + 2)) (ps.take 9).flatten *
      Assn.free (hp + partStart ps 9) (L - partStart ps 9)

/-- Step bound for `l131EmitParts5to8`. -/
def l131EmitParts5to8Cost (nC : ℕ) : ℕ := 2 * l131EmitShrunkCost nC + 140

end

/-! ## 3. Proofs -/

private def l131FixedMapTabs (R : Rendition) (pt : L131CylTabPtrs) : Assn :=
  let M' := l131PinMap R
  Assn.list pt.pT0 (mapT0Table M'.toMap) *
  Assn.list pt.pT1 (mapT1Table M'.toMap) *
  Assn.list pt.pT2 (mapT2Table M'.toMap) *
  Assn.list pt.pLabC (List.ofFn fun z => labCode (M'.lab z))

attribute [local irreducible] l131FixedMapTabs

/-- `l131EmitParts0to4` meets `l131EmitParts0to4Spec`. -/
public theorem l131EmitParts0to4_meets {w : ℕ} {p : Program} {f copyP emitMapP : ℕ}
    (hp : p.procs[f]? = some (l131EmitParts0to4 copyP emitMapP))
    (hCopy : Meets w p copyP ((l131EmitCopySpec w).withCost fun x _ => l131EmitCopyCost x.2.2.1))
    (hEmitMap : Meets w p emitMapP ((l131EmitNodeMapCodesSpec w).withCost fun x _ => l131EmitNodeMapCodesCost x.1.F)) :
    Meets w p f ((l131EmitParts0to4Spec w).withCost fun x _ => l131EmitParts0to4Cost x.1 x.2.1) := by
  sep_enter ⟨S, R, σ, pt, ps⟩ with hps_len hp0d hp1d hp2d hp3d hp4d hptFits hpTab hpS hpR hhp hw23
  dsimp only [l131EmitParts0to4Cost]
  let M' := l131PinMap R
  let nC := R.cells.length
  let L := (encParts ps).length
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hps_leL : ps.length + 2 ≤ L := by dsimp only [L]; rw [encParts_length]; wr_omega
  have hp0 : ps[0]'(by wr_omega) = [σ, σ, nC] := by rw [← List.getD_eq_getElem _ [] (by wr_omega)]; exact hp0d
  have hp1 : ps[1]'(by wr_omega) = S.graph.encode := by rw [← List.getD_eq_getElem _ [] (by wr_omega)]; exact hp1d
  have hp2 : ps[2]'(by wr_omega) = S.sites := by rw [← List.getD_eq_getElem _ [] (by wr_omega)]; exact hp2d
  have hp3 : ps[3]'(by wr_omega) = R.encode := by rw [← List.getD_eq_getElem _ [] (by wr_omega)]; exact hp3d
  have hp4 : ps[4]'(by wr_omega) = M'.encode := by rw [← List.getD_eq_getElem _ [] (by wr_omega)]; exact hp4d
  clear hp0d hp1d hp2d hp3d hp4d
  have hFoldMap :
      Assn.list pt.pT0 (mapT0Table M'.toMap) * Assn.list pt.pT1 (mapT1Table M'.toMap) *
      Assn.list pt.pT2 (mapT2Table M'.toMap) *
      Assn.list pt.pLabC (List.ofFn fun z => labCode (M'.lab z)) = l131FixedMapTabs R pt := by
    unfold l131FixedMapTabs; rfl
  sep_apply hFoldMap
  have hdesc_l : (pt.desc (l131PinMap R).F).length = 12 := rfl
  have hdesc0 : (pt.desc (l131PinMap R).F)[0]'(by wr_omega) = pt.pT0 := rfl
  have hdesc1 : (pt.desc (l131PinMap R).F)[1]'(by wr_omega) = pt.pT1 := rfl
  have hdesc2 : (pt.desc (l131PinMap R).F)[2]'(by wr_omega) = pt.pT2 := rfl
  have hdesc4 : (pt.desc (l131PinMap R).F)[4]'(by wr_omega) = pt.pLabC := rfl
  have hdesc5 : (pt.desc (l131PinMap R).F)[5]'(by wr_omega) = M'.F := rfl
  sep_step; subst pT0; rw [hdesc0]
  sep_step; subst pT1; rw [hdesc1]
  sep_step; subst pT2; rw [hdesc2]
  sep_step; subst pLabC; rw [hdesc4]
  sep_step; subst fFin; rw [hdesc5]
  clear hdesc_l hdesc0 hdesc1 hdesc2 hdesc4 hdesc5
  -- Header slot 0 and pos := partStart ps 0
  have hnumP_fit : 9 + 5 * σ + R.cells.length < 2 ^ w := by dsimp only [L] at *; wr_omega
  sep_step; subst numP
  rw [show 9 + 5 * σ + R.cells.length = ps.length from hps_len.symm]
  have hset0 : (List.replicate (ps.length + 2) 0).set 0 ps.length = l131EncHdrPref ps 0 :=
    l131EncHdrPref_set_zero ps
  sep_step; rw [hset0]
  clear hset0 hnumP_fit
  have hpos0_fit : ps.length + 2 < 2 ^ w := by dsimp only [L] at *; wr_omega
  sep_step; (try subst pos)
  rw [show ps.length + 2 = partStart ps 0 from (partStart_zero ps).symm]
  clear hpos0_fit
  have hbody0 : Assn.list hp_1 (l131EncHdrPref ps 0) =
      Assn.list hp_1 (l131EncHdrPref ps 0) * Assn.list (hp_1 + (ps.length + 2)) (ps.take 0).flatten := by
    simp
  sep_apply hbody0; clear hbody0
  -- Part 0: [σ, σ, nC]
  have hhdr0 : (l131EncHdrPref ps 0).length = ps.length + 2 := l131EncHdrPref_length ps (by wr_omega)
  have h0_hdr : (l131EncHdrPref ps 0).set 1 (partStart ps 0) = l131EncHdrPref ps 1 :=
    l131EncHdrPref_set_step ps (by wr_omega)
  have h0_succ : partStart ps 1 = partStart ps 0 + 3 := by
    rw [partStart_succ ps (by wr_omega), hp0]; rfl
  have h0_le : partStart ps 1 ≤ L := partStart_le_encParts ps 1
  have h0_sp : Assn.free (hp_1 + partStart ps 0) (L - partStart ps 0) =
      (hp_1 + partStart ps 0 ↦ 0) * (hp_1 + partStart ps 0 + 1 ↦ 0) *
      (hp_1 + partStart ps 0 + 2 ↦ 0) * Assn.free (hp_1 + partStart ps 1) (L - partStart ps 1) := by
    have h := assn_encParts_step hp_1 ps (j := 0) (by wr_omega)
    rw [hp0] at h
    simpa [Assn.free_succ, Assn.free_zero, mul_assoc, Nat.add_assoc] using h
  sep_apply h0_sp
  sep_step; rw [h0_hdr]
  sep_step
  sep_step
  sep_step
  have h0_join : Assn.list (hp_1 + (ps.length + 2)) (ps.take 0).flatten *
      ((hp_1 + partStart ps 0 ↦ σ) * (hp_1 + partStart ps 0 + 1 ↦ σ) *
        (hp_1 + partStart ps 0 + 2 ↦ nC)) =
      Assn.list (hp_1 + (ps.length + 2)) (ps.take 1).flatten := by
    have h := assn_encParts_append_part hp_1 ps (j := 0) (by wr_omega)
    rw [hp0] at h
    simpa [Assn.list_cons, Assn.list_nil, mul_assoc, Nat.add_assoc] using h
  sep_apply h0_join
  sep_step; (try subst pos); rw [← h0_succ]
  clear hhdr0 h0_hdr h0_succ h0_le h0_sp h0_join hp0
  -- Part 1: S.graph.encode
  have hS_len := society_encode_length S
  obtain ⟨hS_sl0, hS_slLen, hS_sl1⟩ := society_encode_slices S
  have hgLen_eq : S.graph.encode.length = 2 + 2 * S.graph.m := society_encode_graph_len S
  have hhdr1 : (l131EncHdrPref ps 1).length = ps.length + 2 := l131EncHdrPref_length ps (by wr_omega)
  have h1_hdr : (l131EncHdrPref ps 1).set 2 (partStart ps 1) = l131EncHdrPref ps 2 :=
    l131EncHdrPref_set_step ps (by wr_omega)
  have h1_succ : partStart ps 2 = partStart ps 1 + (2 + 2 * S.graph.m) := by
    rw [partStart_succ ps (by wr_omega), hp1, hgLen_eq]
  have h1_le : partStart ps 2 ≤ L := partStart_le_encParts ps 2
  have h1_sp : Assn.free (hp_1 + partStart ps 1) (L - partStart ps 1) =
      Assn.free (hp_1 + partStart ps 1) (2 + 2 * S.graph.m) *
      Assn.free (hp_1 + partStart ps 2) (L - partStart ps 2) := by
    have h := assn_encParts_step hp_1 ps (j := 1) (by wr_omega)
    rwa [hp1, hgLen_eq] at h
  have h1_app := assn_encParts_append_part hp_1 ps (j := 1) (by wr_omega)
  sep_apply h1_sp
  sep_step; (try subst gLen)
  sep_step from (S.encode, 0, 2 + 2 * S.graph.m, l131EncHdrPref ps 1, 1, partStart ps 1)
  have hpS_eq1 : pS_1 = pS := by wr_omega
  subst pS_1; subst pos
  rw [h1_hdr, hS_sl0, ← h1_succ, ← hp1]
  sep_apply h1_app
  clear hhdr1 h1_hdr h1_succ h1_le h1_sp h1_app hp1 hS_sl0 hgLen_eq
  -- Part 2: S.sites
  have hhdr2 : (l131EncHdrPref ps 2).length = ps.length + 2 := l131EncHdrPref_length ps (by wr_omega)
  have h2_hdr : (l131EncHdrPref ps 2).set 3 (partStart ps 2) = l131EncHdrPref ps 3 :=
    l131EncHdrPref_set_step ps (by wr_omega)
  have h2_succ : partStart ps 3 = partStart ps 2 + S.sites.length := by
    rw [partStart_succ ps (by wr_omega), hp2]
  have h2_le : partStart ps 3 ≤ L := partStart_le_encParts ps 3
  have h2_sp : Assn.free (hp_1 + partStart ps 2) (L - partStart ps 2) =
      Assn.free (hp_1 + partStart ps 2) S.sites.length *
      Assn.free (hp_1 + partStart ps 3) (L - partStart ps 3) := by
    have h := assn_encParts_step hp_1 ps (j := 2) (by wr_omega)
    rwa [hp2] at h
  have h2_app := assn_encParts_append_part hp_1 ps (j := 2) (by wr_omega)
  sep_apply h2_sp
  sep_step; subst sLen; rw [hS_slLen]
  sep_step from (S.encode, (2 + 2 * S.graph.m) + 1, S.sites.length, l131EncHdrPref ps 2, 2, partStart ps 2)
  have hpS_eq2 : pS_1 = pS := by wr_omega
  subst pS_1; subst pos
  rw [h2_hdr, hS_sl1, ← h2_succ, ← hp2]
  sep_apply h2_app
  clear hhdr2 h2_hdr h2_succ h2_le h2_sp h2_app hp2 hS_slLen hS_sl1 hS_len
  -- Part 3: R.encode
  have hhdr3 : (l131EncHdrPref ps 3).length = ps.length + 2 := l131EncHdrPref_length ps (by wr_omega)
  have h3_hdr : (l131EncHdrPref ps 3).set 4 (partStart ps 3) = l131EncHdrPref ps 4 :=
    l131EncHdrPref_set_step ps (by wr_omega)
  have h3_succ : partStart ps 4 = partStart ps 3 + R.encode.length := by
    rw [partStart_succ ps (by wr_omega), hp3]
  have h3_le : partStart ps 4 ≤ L := partStart_le_encParts ps 4
  have h3_sp : Assn.free (hp_1 + partStart ps 3) (L - partStart ps 3) =
      Assn.free (hp_1 + partStart ps 3) R.encode.length *
      Assn.free (hp_1 + partStart ps 4) (L - partStart ps 4) := by
    have h := assn_encParts_step hp_1 ps (j := 3) (by wr_omega)
    rwa [hp3] at h
  have h3_app : Assn.list (hp_1 + (ps.length + 2)) (ps.take 3).flatten *
      Assn.list (hp_1 + partStart ps 3) R.encode =
      Assn.list (hp_1 + (ps.length + 2)) (ps.take 4).flatten := by
    rw [← hp3]; exact assn_encParts_append_part hp_1 ps (j := 3) (by wr_omega)
  sep_apply h3_sp
  sep_step from (R.encode, 0, R.encode.length, l131EncHdrPref ps 3, 3, partStart ps 3)
  have hpR_eq3 : pS_1 = pR := by wr_omega
  subst pS_1; subst pos
  have hR_sl : (R.encode.drop 0).take R.encode.length = R.encode := by simp
  rw [h3_hdr, hR_sl, ← h3_succ]
  sep_apply h3_app
  clear hhdr3 h3_hdr h3_succ h3_le h3_sp h3_app hp3 hR_sl
  -- Part 4: (l131PinMap R).encode
  have hhdr4 : (l131EncHdrPref ps 4).length = ps.length + 2 := l131EncHdrPref_length ps (by wr_omega)
  have hM'_len : M'.encode.length = 1 + 4 * M'.F := nodeMap_encode_length M'
  have h4_hdr : (l131EncHdrPref ps 4).set 5 (partStart ps 4) = l131EncHdrPref ps 5 :=
    l131EncHdrPref_set_step ps (by wr_omega)
  have h4_succ : partStart ps 5 = partStart ps 4 + 1 + 4 * M'.F := by
    rw [partStart_succ ps (by wr_omega), hp4, hM'_len]; wr_omega
  have h4_le : partStart ps 5 ≤ L := partStart_le_encParts ps 5
  have h4_sp : Assn.free (hp_1 + partStart ps 4) (L - partStart ps 4) =
      Assn.free (hp_1 + partStart ps 4) (1 + 4 * M'.F) *
      Assn.free (hp_1 + partStart ps 5) (L - partStart ps 5) := by
    have h := assn_encParts_step hp_1 ps (j := 4) (by wr_omega)
    rwa [hp4, hM'_len] at h
  have h4_app := assn_encParts_append_part hp_1 ps (j := 4) (by wr_omega)
  have hUnfoldMap : l131FixedMapTabs R pt =
      Assn.list pt.pT0 (mapT0Table M'.toMap) * Assn.list pt.pT1 (mapT1Table M'.toMap) *
      Assn.list pt.pT2 (mapT2Table M'.toMap) * Assn.list pt.pLabC (nodeMapLabCodeTable M') := by
    unfold l131FixedMapTabs nodeMapLabCodeTable; rfl
  have hpT0_w : pt.pT0 + M'.F < 2 ^ w := hptFits.1
  have hpT1_w : pt.pT1 + M'.F < 2 ^ w := hptFits.2.1
  have hpT2_w : pt.pT2 + M'.F < 2 ^ w := hptFits.2.2.1
  have hpLabC_w : pt.pLabC + M'.F < 2 ^ w := hptFits.2.2.2.2.1
  sep_apply h4_sp; sep_apply hUnfoldMap
  sep_step; rw [h4_hdr]
  sep_step from (M', partStart ps 4)
  subst pos; rw [← h4_succ, ← hp4]
  sep_apply h4_app
  sep_step
  · dsimp only [M']; wr_omega

/-- `l131EmitParts5to8` meets `l131EmitParts5to8Spec`. -/
public theorem l131EmitParts5to8_meets {w : ℕ} {p : Program} {f shrunkP : ℕ}
    (hp : p.procs[f]? = some (l131EmitParts5to8 shrunkP))
    (hShrunk : Meets w p shrunkP ((l131EmitShrunkSpec w).withCost fun x _ => l131EmitShrunkCost x.2.1.cells.length)) :
    Meets w p f ((l131EmitParts5to8Spec w).withCost fun x _ => l131EmitParts5to8Cost x.2.1.cells.length) := by
  sep_enter ⟨S, R, pt, ps⟩ with hR hCyl hps_ge9 hp5d hp6d hp7d hp8d hptFits hpTab hctrW hhp hw12
  dsimp only [l131EmitParts5to8Cost]
  let nC := R.cells.length
  let L := (encParts ps).length
  have hp5 : ps[5]'(by wr_omega) = [R.outer, (R.cells.getD R.center emptyCell).face] := by
    rw [← List.getD_eq_getElem _ [] (by wr_omega)]; exact hp5d
  have hp6 : ps[6]'(by wr_omega) = List.ofFn (fun i : Fin nC => l131PinShrunk R false i) := by
    rw [← List.getD_eq_getElem _ [] (by wr_omega)]; exact hp6d
  have hp7 : ps[7]'(by wr_omega) = List.ofFn (fun i : Fin nC => l131PinShrunk R true i) := by
    rw [← List.getD_eq_getElem _ [] (by wr_omega)]; exact hp7d
  have hp8 : ps[8]'(by wr_omega) = List.replicate nC 0 := by
    rw [← List.getD_eq_getElem _ [] (by wr_omega)]; exact hp8d
  clear hp5d hp6d hp7d hp8d
  -- Part 5: [R.outer, ctrFace]
  have hhdr5 : (l131EncHdrPref ps 5).length = ps.length + 2 := l131EncHdrPref_length ps (by wr_omega)
  have h5_hdr : (l131EncHdrPref ps 5).set 6 (partStart ps 5) = l131EncHdrPref ps 6 :=
    l131EncHdrPref_set_step ps (by wr_omega)
  have h5_succ : partStart ps 6 = partStart ps 5 + 2 := by
    rw [partStart_succ ps (by wr_omega), hp5]; rfl
  have h5_le : partStart ps 6 ≤ L := partStart_le_encParts ps 6
  have h5_sp : Assn.free (hp_1 + partStart ps 5) (L - partStart ps 5) =
      (hp_1 + partStart ps 5 ↦ 0) * (hp_1 + partStart ps 5 + 1 ↦ 0) *
      Assn.free (hp_1 + partStart ps 6) (L - partStart ps 6) := by
    have h := assn_encParts_step hp_1 ps (j := 5) (by wr_omega)
    rw [hp5] at h
    simpa [Assn.free_succ, Assn.free_zero, mul_assoc, Nat.add_assoc] using h
  sep_apply h5_sp
  sep_step; rw [h5_hdr]
  sep_step
  sep_step
  have h5_join : Assn.list (hp_1 + (ps.length + 2)) (ps.take 5).flatten *
      ((hp_1 + partStart ps 5 ↦ R.outer) *
        (hp_1 + partStart ps 5 + 1 ↦ (R.cells.getD R.center emptyCell).face)) =
      Assn.list (hp_1 + (ps.length + 2)) (ps.take 6).flatten := by
    have h := assn_encParts_append_part hp_1 ps (j := 5) (by wr_omega)
    rw [hp5] at h
    simpa [Assn.list_cons, Assn.list_nil, mul_assoc, Nat.add_assoc] using h
  sep_apply h5_join
  sep_step; (try subst pos); rw [← h5_succ]
  clear hhdr5 h5_hdr h5_succ h5_le h5_sp h5_join hp5
  -- Part 6: shrunk (false)
  have hhdr6 : (l131EncHdrPref ps 6).length = ps.length + 2 := l131EncHdrPref_length ps (by wr_omega)
  have h6_hdr : (l131EncHdrPref ps 6).set 7 (partStart ps 6) = l131EncHdrPref ps 7 :=
    l131EncHdrPref_set_step ps (by wr_omega)
  have h6_len : (List.ofFn fun i : Fin nC => l131PinShrunk R false i).length = nC := List.length_ofFn
  have h6_succ : partStart ps 7 = partStart ps 6 + nC := by
    rw [partStart_succ ps (by wr_omega), hp6, h6_len]
  have h6_le : partStart ps 7 ≤ L := partStart_le_encParts ps 7
  have h6_sp : Assn.free (hp_1 + partStart ps 6) (L - partStart ps 6) =
      Assn.free (hp_1 + partStart ps 6) nC * Assn.free (hp_1 + partStart ps 7) (L - partStart ps 7) := by
    have h := assn_encParts_step hp_1 ps (j := 6) (by wr_omega)
    rwa [hp6, h6_len] at h
  have h6_app := assn_encParts_append_part hp_1 ps (j := 6) (by wr_omega)
  sep_apply h6_sp
  sep_step; rw [h6_hdr]
  sep_step from (S, R, pt, false, partStart ps 6)
  subst pos; rw [← h6_succ, ← hp6]
  sep_apply h6_app
  clear hhdr6 h6_hdr h6_len h6_succ h6_le h6_sp h6_app hp6
  -- Part 7: shrunk (true)
  have hhdr7 : (l131EncHdrPref ps 7).length = ps.length + 2 := l131EncHdrPref_length ps (by wr_omega)
  have h7_hdr : (l131EncHdrPref ps 7).set 8 (partStart ps 7) = l131EncHdrPref ps 8 :=
    l131EncHdrPref_set_step ps (by wr_omega)
  have h7_len : (List.ofFn fun i : Fin nC => l131PinShrunk R true i).length = nC := List.length_ofFn
  have h7_succ : partStart ps 8 = partStart ps 7 + nC := by
    rw [partStart_succ ps (by wr_omega), hp7, h7_len]
  have h7_le : partStart ps 8 ≤ L := partStart_le_encParts ps 8
  have h7_sp : Assn.free (hp_1 + partStart ps 7) (L - partStart ps 7) =
      Assn.free (hp_1 + partStart ps 7) nC * Assn.free (hp_1 + partStart ps 8) (L - partStart ps 8) := by
    have h := assn_encParts_step hp_1 ps (j := 7) (by wr_omega)
    rwa [hp7, h7_len] at h
  have h7_app := assn_encParts_append_part hp_1 ps (j := 7) (by wr_omega)
  sep_apply h7_sp
  sep_step; rw [h7_hdr]
  sep_step from (S, R, pt, true, partStart ps 7)
  subst pos; rw [← h7_succ, ← hp7]
  sep_apply h7_app
  clear hhdr7 h7_hdr h7_len h7_succ h7_le h7_sp h7_app hp7
  -- Part 8: List.replicate nC 0 (already zeros in Assn.free!)
  have hhdr8 : (l131EncHdrPref ps 8).length = ps.length + 2 := l131EncHdrPref_length ps (by wr_omega)
  have h8_hdr : (l131EncHdrPref ps 8).set 9 (partStart ps 8) = l131EncHdrPref ps 9 :=
    l131EncHdrPref_set_step ps (by wr_omega)
  have h8_succ : partStart ps 9 = partStart ps 8 + nC := by
    rw [partStart_succ ps (by wr_omega), hp8, List.length_replicate]
  have h8_le : partStart ps 9 ≤ L := partStart_le_encParts ps 9
  have h8_sp : Assn.free (hp_1 + partStart ps 8) (L - partStart ps 8) =
      Assn.list (hp_1 + partStart ps 8) (ps[8]'(by wr_omega)) *
      Assn.free (hp_1 + partStart ps 9) (L - partStart ps 9) := by
    have h := assn_encParts_step hp_1 ps (j := 8) (by wr_omega)
    rw [hp8, List.length_replicate] at h
    rw [hp8]; exact h
  have h8_app := assn_encParts_append_part hp_1 ps (j := 8) (by wr_omega)
  sep_apply h8_sp
  sep_apply h8_app
  sep_step; rw [h8_hdr]
  sep_step; (try subst pos); rw [← h8_succ]
  sep_step

end MinorDecomp.Wall
