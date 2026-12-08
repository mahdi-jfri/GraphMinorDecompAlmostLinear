/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunCropHdr
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (a) Assembly Part 1: Header, Map Unpack, and Cell Unpack (`BandAlgoLetterHandleRunCropS1`)

Implements and verifies `lhRunCropStage1` (split into `lhRunCropStage1A` for header + map unpack
and `lhRunCropStage1B` for cell/chord/shrunk unpack), the first sub-stage of Stage (a)
(`lhRunCrop`):

1. `lhRunCropStage1A`: reserves `pDesc := hp` (52), `pHdr := hp + 52` (19), `pS1 := hp + 71` (15),
   calls `lhRunCropReadHdr` and `lhRunCropUnpackMap`, writes `pS1[0..5]`, returns `p1`.
2. `lhRunCropStage1B`: calls `lhRunCropUnpackCells` from `p1`, writes `pS1[6..14]`, returns `hp1`.
3. `lhRunCropStage1`: composes `Stage1A` and `Stage1B`, leaving `pDesc`, `pHdr`, `pS1`, and
   `lhRunCropS1Tabs idx s1` plus opaque `junk1` bounded by `Assn.block hp (hp1 - hp)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Cylinder Dimension Bounds -/

public section

/-- Bundled upper bounds on all cylinder dimensions in terms of `idx.cylEnc.length`. -/
theorem lhRunCrop_cyl_dims (idx : Lemma107Idx) (hf : LhRunCropFacts idx) :
    let cylLen := idx.cylEnc.length
    let ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
    let g := idx.c + Wall.lemma106L idx.p + 1
    let r0 := idx.c + 1
    idx.R.encode.length ≤ cylLen ∧
    idx.S.graph.n ≤ cylLen ∧
    2 + 2 * idx.S.graph.m ≤ cylLen ∧
    1 + 4 * idx.T.map.F ≤ cylLen ∧
    idx.R.cells.length ≤ cylLen ∧
    1 + 4 * idx.R.map.F + 2 ≤ idx.R.encode.length ∧
    (idx.C ⟨g, hf.hg_lt⟩).verts.length ≤ cylLen ∧
    (idx.C ⟨r0, hf.hr0_lt⟩).verts.length ≤ cylLen ∧
    ls.length ≤ cylLen ∧
    4 * idx.r ≤ cylLen ∧
    9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length = ls.length := by
  intro cylLen ls g r0
  have hcyl_eq : idx.cylEnc = encParts ls := rfl
  have hlsLen : ls.length = 9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length :=
    cylParts_length idx.T idx.hR idx.arcChoice idx.hN idx.P
  have hEL := encParts_length ls
  have hR_le : idx.R.encode.length ≤ cylLen := by
    have h := lhRun_part_len_le_encParts ls (i := 3) (by wr_omega)
    rwa [cylParts_getD_rendition, ← hcyl_eq] at h
  have hn_le : idx.S.graph.n ≤ cylLen := le_trans (lhRun_n_le_rend idx.hR) hR_le
  have hm_le : 2 + 2 * idx.S.graph.m ≤ cylLen := by
    have h := lhRun_part_len_le_encParts ls (i := 1) (by wr_omega)
    rw [cylParts_getD_graph, ← hcyl_eq] at h
    have hfm : ∀ ps : List (ℕ × ℕ), (ps.flatMap fun p => [p.1, p.2]).length = 2 * ps.length := by
      intro ps; induction ps with | nil => simp | cons _ _ ih => simp [ih]; wr_omega
    have hG : idx.S.graph.encode.length = 2 + 2 * idx.S.graph.m := by
      unfold Graph.encode encPairs Graph.m; simp only [List.length_cons, hfm]; wr_omega
    wr_omega
  have hFT_le : 1 + 4 * idx.T.map.F ≤ cylLen := by
    have h := lhRun_part_len_le_encParts ls (i := 4) (by wr_omega)
    rw [cylParts_getD_map, glueNodeMap_encode_length, ← hcyl_eq] at h; exact h
  obtain ⟨_, _, _, _, hnc_le, hRenc_eq⟩ := lhRun_cells_flat_le_rend idx.R
  have hg_lt := hf.hg_lt
  have hr0_lt := hf.hr0_lt
  have hCg_le : (idx.C ⟨g, hf.hg_lt⟩).verts.length ≤ cylLen := by
    have h := lhRun_part_len_le_encParts ls (i := 9 + g) (by wr_omega)
    rwa [cylParts_getD_ringVerts idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨g, hf.hg_lt⟩, ← hcyl_eq] at h
  have hCr0_le : (idx.C ⟨r0, hf.hr0_lt⟩).verts.length ≤ cylLen := by
    have h := lhRun_part_len_le_encParts ls (i := 9 + r0) (by wr_omega)
    rwa [cylParts_getD_ringVerts idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨r0, hf.hr0_lt⟩, ← hcyl_eq] at h
  have hls_le : ls.length ≤ cylLen := by dsimp only [cylLen]; rw [hcyl_eq]; wr_omega
  have h4r_le : 4 * idx.r ≤ cylLen := by have := hf.h4r_le_K; wr_omega
  exact ⟨hR_le, hn_le, hm_le, hFT_le, le_trans hnc_le hR_le, by wr_omega, hCg_le, hCr0_le,
    hls_le, h4r_le, hlsLen.symm⟩

end

/-! ## 2. Live Pointer Record and Table Assertions for Stage 1 -/

@[expose] public section

/-- Live map pointers produced by `lhRunCropStage1A`. -/
structure LhRunCropS1APtrs where
  pLbt : ℕ
  pT0 : ℕ
  pT1 : ℕ
  pT2 : ℕ
  pLabT : ℕ
  pIsNode : ℕ

/-- The 6-word map pointer list written to `pS1[0..5]`. -/
def LhRunCropS1APtrs.toList (a : LhRunCropS1APtrs) : List ℕ :=
  [a.pLbt, a.pT0, a.pT1, a.pT2, a.pLabT, a.pIsNode]

/-- Fit condition for `LhRunCropS1APtrs`. -/
def LhRunCropS1APtrs.Fits (a : LhRunCropS1APtrs) (idx : Lemma107Idx) (w : ℕ) : Prop :=
  let FT := idx.T.map.F
  let n := idx.S.graph.n
  a.pLbt + FT < 2 ^ w ∧ a.pT0 + FT < 2 ^ w ∧ a.pT1 + FT < 2 ^ w ∧
  a.pT2 + FT < 2 ^ w ∧ a.pLabT + FT < 2 ^ w ∧ a.pIsNode + n < 2 ^ w

/-- Owned live map tables produced by `lhRunCropStage1A`. -/
noncomputable def lhRunCropS1ATabs (idx : Lemma107Idx) (a : LhRunCropS1APtrs) : Assn :=
  let FT := idx.T.map.F
  let n := idx.S.graph.n
  Assn.list a.pLbt (tab FT idx.T.map.labN) *
  Assn.list a.pT0 (mapT0Table idx.T.map.toMap) *
  Assn.list a.pT1 (mapT1Table idx.T.map.toMap) *
  Assn.list a.pT2 (mapT2Table idx.T.map.toMap) *
  Assn.list a.pLabT (nodeMapLabTable idx.T.map) *
  Assn.list a.pIsNode (lcNodeMaskDet idx.T.map n)

/-- Live cell pointers produced by `lhRunCropStage1B`. -/
structure LhRunCropS1BPtrs where
  pPF : ℕ
  pPO : ℕ
  pVF : ℕ
  pVO : ℕ
  pEF : ℕ
  pEO : ℕ
  pEdgeCell : ℕ
  pChordTab : ℕ
  pShrunk : ℕ

/-- The 9-word cell pointer list written to `pS1[6..14]`. -/
def LhRunCropS1BPtrs.toList (b : LhRunCropS1BPtrs) : List ℕ :=
  [b.pPF, b.pPO, b.pVF, b.pVO, b.pEF, b.pEO, b.pEdgeCell, b.pChordTab, b.pShrunk]

/-- Fit condition for `LhRunCropS1BPtrs`. -/
def LhRunCropS1BPtrs.Fits (b : LhRunCropS1BPtrs) (idx : Lemma107Idx) (w : ℕ) : Prop :=
  let m := idx.S.graph.m
  let nc := idx.R.cells.length
  let rLen := idx.R.encode.length
  b.pPF + rLen < 2 ^ w ∧ b.pPO + nc + 1 < 2 ^ w ∧
  b.pVF + rLen < 2 ^ w ∧ b.pVO + nc + 1 < 2 ^ w ∧
  b.pEF + rLen < 2 ^ w ∧ b.pEO + nc + 1 < 2 ^ w ∧
  b.pEdgeCell + m < 2 ^ w ∧ b.pChordTab + 10 * nc < 2 ^ w ∧ b.pShrunk + nc < 2 ^ w

/-- Owned live cell tables produced by `lhRunCropStage1B`. -/
noncomputable def lhRunCropS1BTabs (idx : Lemma107Idx) (b : LhRunCropS1BPtrs) : Assn :=
  let ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P
  let m := idx.S.graph.m
  let nc := idx.R.cells.length
  let rLen := idx.R.encode.length
  let ps := idx.R.cells.map Cell.ports
  let vs := idx.R.cells.map Cell.verts
  let es := idx.R.cells.map Cell.edges
  let cTab := lcChordTabDet idx.R.cells fun k => ls.getD (9 + 3 * idx.s + 2 * idx.K + k) []
  let shrunk := List.ofFn fun i : Fin nc => (idx.T.shrunkFace idx.arcChoice i).1
  Assn.list b.pPF ps.flatten * Assn.free (b.pPF + ps.flatten.length) (rLen - ps.flatten.length) *
  Assn.list b.pPO (csrListOffs ps) *
  Assn.list b.pVF vs.flatten * Assn.free (b.pVF + vs.flatten.length) (rLen - vs.flatten.length) *
  Assn.list b.pVO (csrListOffs vs) *
  Assn.list b.pEF es.flatten * Assn.free (b.pEF + es.flatten.length) (rLen - es.flatten.length) *
  Assn.list b.pEO (csrListOffs es) *
  Assn.list b.pEdgeCell (lcEdgeCellTabDet idx.R.cells m) *
  Assn.list b.pChordTab cTab *
  Assn.list b.pShrunk shrunk

/-- Combined live pointers produced by `lhRunCropStage1` and handed off to `Stage2`/`Stage3A`. -/
structure LhRunCropS1Ptrs where
  pLbt : ℕ
  pT0 : ℕ
  pT1 : ℕ
  pT2 : ℕ
  pLabT : ℕ
  pIsNode : ℕ
  pPF : ℕ
  pPO : ℕ
  pVF : ℕ
  pVO : ℕ
  pEF : ℕ
  pEO : ℕ
  pEdgeCell : ℕ
  pChordTab : ℕ
  pShrunk : ℕ

/-- The 15-word handoff list written at `hp + 71`. -/
def LhRunCropS1Ptrs.toList (s1 : LhRunCropS1Ptrs) : List ℕ :=
  [s1.pLbt, s1.pT0, s1.pT1, s1.pT2, s1.pLabT, s1.pIsNode,
   s1.pPF, s1.pPO, s1.pVF, s1.pVO, s1.pEF, s1.pEO,
   s1.pEdgeCell, s1.pChordTab, s1.pShrunk]

/-- Fit condition for all pointers of `LhRunCropS1Ptrs`. -/
def LhRunCropS1Ptrs.Fits (s1 : LhRunCropS1Ptrs) (idx : Lemma107Idx) (w : ℕ) : Prop :=
  let FT := idx.T.map.F
  let n := idx.S.graph.n
  let m := idx.S.graph.m
  let nc := idx.R.cells.length
  let rLen := idx.R.encode.length
  s1.pLbt + FT < 2 ^ w ∧ s1.pT0 + FT < 2 ^ w ∧ s1.pT1 + FT < 2 ^ w ∧
  s1.pT2 + FT < 2 ^ w ∧ s1.pLabT + FT < 2 ^ w ∧ s1.pIsNode + n < 2 ^ w ∧
  s1.pPF + rLen < 2 ^ w ∧ s1.pPO + nc + 1 < 2 ^ w ∧
  s1.pVF + rLen < 2 ^ w ∧ s1.pVO + nc + 1 < 2 ^ w ∧
  s1.pEF + rLen < 2 ^ w ∧ s1.pEO + nc + 1 < 2 ^ w ∧
  s1.pEdgeCell + m < 2 ^ w ∧ s1.pChordTab + 10 * nc < 2 ^ w ∧ s1.pShrunk + nc < 2 ^ w

/-- Owned live tables left in memory by `lhRunCropStage1` (excluding `pDesc`, `pHdr`, `pS1`). -/
noncomputable def lhRunCropS1Tabs (idx : Lemma107Idx) (s1 : LhRunCropS1Ptrs) : Assn :=
  lhRunCropS1ATabs idx ⟨s1.pLbt, s1.pT0, s1.pT1, s1.pT2, s1.pLabT, s1.pIsNode⟩ *
  lhRunCropS1BTabs idx ⟨s1.pPF, s1.pPO, s1.pVF, s1.pVO, s1.pEF, s1.pEO,
    s1.pEdgeCell, s1.pChordTab, s1.pShrunk⟩

/-! ## 3. `lhRunCropStage1A`: Header + Map Unpack -/

/-- Read cylinder header into `hp + 52`, unpack map tables starting at `hp + 86`, write the 6 map
pointers to `hp + 71`, and return `p1 := hp + 86 + 8 * FT + n`. -/
wram_def lhRunCropStage1A (readHdr unpackMap : ℕ) (p, c, pCyl, hp) {
  pHdr := hp + 52
  pS1 := hp + 71
  r0 := readHdr(p, c, pCyl, pHdr)
  n := mem[pHdr + 3]
  pTM := mem[pHdr + 9]
  FT := mem[pHdr + 10]
  p0 := hp + 86
  pT0t := p0
  pT1t := p0 + FT
  pT2t := p0 + 2 * FT
  pLbt := p0 + 3 * FT
  pT0 := p0 + 4 * FT
  pT1 := p0 + 5 * FT
  pT2 := p0 + 6 * FT
  pLabT := p0 + 7 * FT
  pIsNode := p0 + 8 * FT
  p1 := p0 + 8 * FT + n
  r1 := unpackMap(pTM, FT, n, pT0t, pT1t, pT2t, pLbt, pT0, pT1, pT2, pLabT, pIsNode)
  mem[pS1 + 0] := pLbt
  mem[pS1 + 1] := pT0
  mem[pS1 + 2] := pT1
  mem[pS1 + 3] := pT2
  mem[pS1 + 4] := pLabT
  mem[pS1 + 5] := pIsNode
  return p1
}

/-- Space budget (in words) for `lhRunCropStage1A`. -/
def lhRunCropS1ASpace (cylLen : ℕ) : ℕ := 5 * cylLen + 90

/-- Time cost for `lhRunCropStage1A`. -/
def lhRunCropS1ACost (cylLen : ℕ) : ℕ := 1000 * cylLen + 1100

/-- Specification of `lhRunCropStage1A`. -/
noncomputable def lhRunCropStage1ASpec (w : ℕ) : Spec (LhRunCropTraceGIn × ℕ) where
  pre := fun ⟨x, rem⟩ args =>
    let idx := x.idx
    let cylLen := idx.cylEnc.length
    ⨆ (pCyl : ℕ) (hp : ℕ),
      ⌜args = [idx.p, idx.c, pCyl, hp] ∧
        pCyl + cylLen < 2 ^ w ∧
        hp + lhRunCropS1ASpace cylLen + rem < 2 ^ w ∧
        2 * cylLen + 100 < 2 ^ w⌝ *
      Assn.list pCyl idx.cylEnc * Assn.free hp (lhRunCropS1ASpace cylLen + rem)
  post := fun ⟨x, rem⟩ args ret =>
    let idx := x.idx
    let hf := x.facts
    let cylLen := idx.cylEnc.length
    ⨆ (pCyl : ℕ) (hp : ℕ) (a : LhRunCropS1APtrs) (junkA : Assn),
      ⌜args = [idx.p, idx.c, pCyl, hp] ∧
        hp + 86 ≤ ret ∧ ret ≤ hp + lhRunCropS1ASpace cylLen ∧
        a.Fits idx w ∧
        (Assn.list (hp + 52) (lhRunCropHdrList idx hf pCyl) *
          Assn.list (hp + 71) a.toList * Assn.block (hp + 77) 9 *
          lhRunCropS1ATabs idx a * junkA ≤ Assn.block (hp + 52) (ret - (hp + 52)))⌝ *
      Assn.list pCyl idx.cylEnc *
      Assn.free hp 52 * Assn.list (hp + 52) (lhRunCropHdrList idx hf pCyl) *
      Assn.list (hp + 71) a.toList * Assn.free (hp + 77) 9 *
      lhRunCropS1ATabs idx a * junkA *
      Assn.free ret (hp + lhRunCropS1ASpace cylLen + rem - ret)

end

private lemma lhRun_free_chunk6 (p : ℕ) :
    Assn.free p 6 = Assn.list p [0, 0, 0, 0, 0, 0] := rfl

private lemma lhRun_s1a_reassoc (H M J : Assn) :
    H * M * J = H * (J * M) := by ac_rfl

set_option maxHeartbeats 800000 in
public theorem lhRunCropStage1A_meets {w : ℕ} {p : Program}
    {fn readHdr unpackMap : ℕ}
    (hproc : p.procs[fn]? = some (lhRunCropStage1A readHdr unpackMap))
    (hRH : Meets w p readHdr ((lhRunCropReadHdrSpec w).withCost fun _ _ => lhRunCropReadHdrCost))
    (hUM : Meets w p unpackMap ((lhRunCropUnpackMapSpec w).withCost fun x _ => lhRunCropUnpackMapCost x.1.F)) :
    Meets w p fn ((lhRunCropStage1ASpec w).withCost fun x _ =>
      lhRunCropS1ACost x.1.idx.cylEnc.length) := by
  sep_enter x with hpCyl hSpFit h2cyl
  rcases x with ⟨⟨idx, hf⟩, rem⟩
  dsimp only [lhRunCropStage1ASpec, Spec.withCost, lhRunCropS1ASpace, lhRunCropS1ACost] at *
  obtain ⟨_, hn_le, _, hFT_le, _, _, _, _, _, _, hls_eq⟩ := lhRunCrop_cyl_dims idx hf
  wr_set ls := cylParts idx.T idx.hR idx.arcChoice idx.hN idx.P with hls_def
  have hcyl_eq : idx.cylEnc = encParts ls := rfl
  have hpart4 : ls.getD 4 [] = idx.T.map.encode := cylParts_getD_map ..
  have hst4_le : partStart ls 4 + idx.T.map.encode.length ≤ idx.cylEnc.length := by
    have := partStart_add_le ls (i := 4) (by wr_omega); rw [hpart4, ← hcyl_eq] at this; exact this
  have hsp4 := lhRun_encParts_split1 pCyl ls (i := 4) (by wr_omega)
  dsimp only at hsp4; rw [hpart4, ← hcyl_eq] at hsp4
  have hHdrL : (lhRunCropHdrList idx hf pCyl).length = 19 := by simp [lhRunCropHdrList]
  have hH3 : (lhRunCropHdrList idx hf pCyl)[3]'(by rw [hHdrL]; wr_omega) = idx.S.graph.n := rfl
  have hH9 : (lhRunCropHdrList idx hf pCyl)[9]'(by rw [hHdrL]; wr_omega) = pCyl + partStart ls 4 := rfl
  have hH10 : (lhRunCropHdrList idx hf pCyl)[10]'(by rw [hHdrL]; wr_omega) = idx.T.map.F := rfl
  generalize hcylLen : idx.cylEnc.length = cylLen at *
  generalize hst4 : partStart ls 4 = st4 at *
  generalize hTMlen : idx.T.map.encode.length = tmLen at *
  let FT := idx.T.map.F
  let n := idx.S.graph.n
  let p0 := hp + 86
  let usedA := 86 + (8 * FT + n)
  have husedA_le : usedA ≤ 5 * cylLen + 90 := by dsimp only [usedA, FT, n]; wr_omega
  sep_apply (lhRun_free_split hp usedA (5 * cylLen + 90 + rem) (by wr_omega))
  have hsp0 : Assn.free hp usedA =
      Assn.free hp 52 * Assn.free (hp + 52) 19 * Assn.free (hp + 71) 6 * Assn.free (hp + 77) 9 *
      Assn.free p0 FT * Assn.free (p0 + FT) FT * Assn.free (p0 + 2 * FT) FT *
      Assn.free (p0 + 3 * FT) FT * Assn.free (p0 + 4 * FT) FT * Assn.free (p0 + 5 * FT) FT *
      Assn.free (p0 + 6 * FT) FT * Assn.free (p0 + 7 * FT) FT * Assn.free (p0 + 8 * FT) n := by
    rw [show usedA = 52 + (19 + (6 + (9 + (FT + (FT + (FT + (FT + (FT + (FT + (FT + (FT + n))))))))))) by
      dsimp only [usedA]; wr_omega]
    simp only [lhRun_free_split_add]
    have e0 : hp + 52 + 19 = hp + 71 := by wr_omega
    have e1 : hp + 71 + 6 = hp + 77 := by wr_omega
    have e2 : hp + 77 + 9 = p0 := rfl
    have e3 : p0 + FT + FT = p0 + 2 * FT := by wr_omega
    have e4 : p0 + 2 * FT + FT = p0 + 3 * FT := by wr_omega
    have e5 : p0 + 3 * FT + FT = p0 + 4 * FT := by wr_omega
    have e6 : p0 + 4 * FT + FT = p0 + 5 * FT := by wr_omega
    have e7 : p0 + 5 * FT + FT = p0 + 6 * FT := by wr_omega
    have e8 : p0 + 6 * FT + FT = p0 + 7 * FT := by wr_omega
    have e9 : p0 + 7 * FT + FT = p0 + 8 * FT := by wr_omega
    simp only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, mul_assoc]
  sep_apply hsp0; clear hsp0
  -- Call 1: readHdr
  sep_step; sep_step
  have hpCyl_orig : pCyl + idx.cylEnc.length < 2 ^ w := by rw [hcylLen]; exact hpCyl
  have hpHdr_fit : hp + 52 + 19 < 2 ^ w := by wr_omega
  have hw20 : 20 < 2 ^ w := by wr_omega
  sep_step from (⟨idx, hf⟩ : LhRunCropTraceGIn)
  clear hpCyl_orig hpHdr_fit
  -- Read n, pTM, FT
  sep_step; subst n_1; rw [hH3]
  sep_step; subst pTM; rw [hH9]
  sep_step; subst FT_1; rw [hH10]
  clear hH3 hH9 hH10
  generalize hHdrList_def : lhRunCropHdrList idx hf pCyl = hdrList at *
  -- Compute map buffer pointers and call unpackMap
  iterate 11 sep_step
  subst pT1t pT2t pLbt pT0 pT1 pT2 pLabT pIsNode p1
  sep_apply hsp4
  have hpTM_fit : pCyl + st4 + idx.T.map.encode.length < 2 ^ w := by rw [hTMlen]; wr_omega
  have hw3 : 3 < 2 ^ w := by wr_omega
  sep_step from ((idx.T.map, n) : NodeMap × ℕ)
  sep_apply hsp4.symm
  clear hsp4 hpTM_fit
  -- Package a and junkA before writing pS1[0..5]
  let a : LhRunCropS1APtrs :=
    { pLbt := p0 + 3 * FT, pT0 := p0 + 4 * FT, pT1 := p0 + 5 * FT, pT2 := p0 + 6 * FT,
      pLabT := p0 + 7 * FT, pIsNode := p0 + 8 * FT }
  sep_apply (Assn.list_le_block (show (tab FT idx.T.map.t0N).length = FT by simp))
  sep_apply (Assn.list_le_block (show (tab FT idx.T.map.t1N).length = FT by simp))
  sep_apply (Assn.list_le_block (show (tab FT idx.T.map.t2N).length = FT by simp))
  let junkA : Assn := Assn.block p0 FT * Assn.block (p0 + FT) FT * Assn.block (p0 + 2 * FT) FT
  have hpackA : Assn.list (p0 + 3 * FT) (tab FT idx.T.map.labN) *
      Assn.list (p0 + 4 * FT) (mapT0Table idx.T.map.toMap) *
      Assn.list (p0 + 5 * FT) (mapT1Table idx.T.map.toMap) *
      Assn.list (p0 + 6 * FT) (mapT2Table idx.T.map.toMap) *
      Assn.list (p0 + 7 * FT) (nodeMapLabTable idx.T.map) *
      Assn.list (p0 + 8 * FT) (lcNodeMaskDet idx.T.map n) = lhRunCropS1ATabs idx a := rfl
  sep_apply hpackA; clear hpackA
  -- Write 6 map pointers to hp + 71
  sep_apply (lhRun_free_chunk6 (hp + 71))
  iterate 6 sep_step
  dsimp only [List.set]
  -- Prove block bound
  have hret_eq : p0 + 8 * FT + n = hp + usedA := by dsimp only [p0, usedA]; wr_omega
  have hjunkA_le : Assn.list (hp + 52) hdrList *
      Assn.list (hp + 71) a.toList * Assn.block (hp + 77) 9 *
      lhRunCropS1ATabs idx a * junkA ≤ Assn.block (hp + 52) (hp + usedA - (hp + 52)) := by
    have hblA : Assn.block (hp + 52) (usedA - 52) =
        (Assn.block (hp + 52) 19 * Assn.block (hp + 71) 6 * Assn.block (hp + 77) 9) *
        ((Assn.block p0 FT * Assn.block (p0 + FT) FT * Assn.block (p0 + 2 * FT) FT) *
         (Assn.block (p0 + 3 * FT) FT * Assn.block (p0 + 4 * FT) FT * Assn.block (p0 + 5 * FT) FT *
          Assn.block (p0 + 6 * FT) FT * Assn.block (p0 + 7 * FT) FT * Assn.block (p0 + 8 * FT) n)) := by
      rw [show usedA - 52 = 19 + (6 + (9 + (FT + (FT + (FT + (FT + (FT + (FT + (FT + (FT + n)))))))))) by
        dsimp only [usedA]; wr_omega]
      simp only [Assn.block_add]
      have e0 : hp + 52 + 19 = hp + 71 := by wr_omega
      have e1 : hp + 71 + 6 = hp + 77 := by wr_omega
      have e2 : hp + 77 + 9 = p0 := rfl
      have e3 : p0 + FT + FT = p0 + 2 * FT := by wr_omega
      have e4 : p0 + 2 * FT + FT = p0 + 3 * FT := by wr_omega
      have e5 : p0 + 3 * FT + FT = p0 + 4 * FT := by wr_omega
      have e6 : p0 + 4 * FT + FT = p0 + 5 * FT := by wr_omega
      have e7 : p0 + 5 * FT + FT = p0 + 6 * FT := by wr_omega
      have e8 : p0 + 6 * FT + FT = p0 + 7 * FT := by wr_omega
      have e9 : p0 + 7 * FT + FT = p0 + 8 * FT := by wr_omega
      simp only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; ac_rfl
    rw [show hp + usedA - (hp + 52) = usedA - 52 by wr_omega, hblA]
    dsimp only [lhRunCropS1ATabs, junkA, a]
    have hH : Assn.list (hp + 52) hdrList *
        Assn.list (hp + 71) a.toList * Assn.block (hp + 77) 9 ≤
        Assn.block (hp + 52) 19 * Assn.block (hp + 71) 6 * Assn.block (hp + 77) 9 :=
      mul_le_mul' (mul_le_mul' (Assn.list_le_block hHdrL) (Assn.list_le_block rfl)) (le_refl _)
    have hM : Assn.list (p0 + 3 * FT) (tab FT idx.T.map.labN) *
        Assn.list (p0 + 4 * FT) (mapT0Table idx.T.map.toMap) *
        Assn.list (p0 + 5 * FT) (mapT1Table idx.T.map.toMap) *
        Assn.list (p0 + 6 * FT) (mapT2Table idx.T.map.toMap) *
        Assn.list (p0 + 7 * FT) (nodeMapLabTable idx.T.map) *
        Assn.list (p0 + 8 * FT) (lcNodeMaskDet idx.T.map n) ≤
        Assn.block (p0 + 3 * FT) FT * Assn.block (p0 + 4 * FT) FT * Assn.block (p0 + 5 * FT) FT *
        Assn.block (p0 + 6 * FT) FT * Assn.block (p0 + 7 * FT) FT * Assn.block (p0 + 8 * FT) n :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul'
        (Assn.list_le_block (by simp)) (Assn.list_le_block (by simp [mapT0Table, FT])))
        (Assn.list_le_block (by simp [mapT1Table, FT])))
        (Assn.list_le_block (by simp [mapT2Table, FT])))
        (Assn.list_le_block (by simp [nodeMapLabTable, FT])))
        (Assn.list_le_block (lhRun_nodeMask_length ..))
    exact le_trans (le_of_eq (lhRun_s1a_reassoc _ _ _)) (mul_le_mul' hH (mul_le_mul' (le_refl _) hM))
  have hCostRH : lhRunCropReadHdrCost ≤ 500 := by dsimp only [lhRunCropReadHdrCost]; wr_omega
  have hCostUM : lhRunCropUnpackMapCost idx.T.map.F ≤ 500 * cylLen + 400 := by
    dsimp only [lhRunCropUnpackMapCost, lcUnpackMapCost, rectUnpackPeelTablesCost, lcNodeMaskCost]
    wr_omega
  have haFits : a.Fits idx w := by dsimp only [LhRunCropS1APtrs.Fits, a, p0, FT, n]; wr_omega
  rw [hret_eq] at *
  have hrem_eq : 5 * cylLen + 90 + rem - usedA = hp + (5 * cylLen + 90) + rem - (hp + usedA) := by wr_omega
  rw [hrem_eq]
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  dsimp only [argRegs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  sep_exists pCyl, hp, a, junkA
  dsimp only [junkA, p0, FT, Expr.size]
  sep_entail


end MinorDecomp
