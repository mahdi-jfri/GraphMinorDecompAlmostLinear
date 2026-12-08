module

public import MinorDecomp.Wall.L131CollapseCells
public import MinorDecomp.Wall.Lemma131PeelAlgo
public import WordRAM.Module
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-Time Word-RAM Program for the Working-Disk Collapse

Implements and verifies the working-disk collapse of Lemma 13.1 as a deterministic linear-time
Word-RAM module `l131CollapseMod : Module String` with entry `"l131Collapse"`.

* **Inputs:** `R_sph.encode`, `Γ_work_sph` (flag indices), `f_e`, `f_ext`, `vs_work`, `edges_work`
  (edge indices), and bump-allocator heap pointer `hp`.
* **Outputs:** a 6-word header `[outRPtr, R_coll.encode.length, outCycPtr, f_e'.1, f_ext'.1, i₀.1]`
  at `hp .. hp + 5`, `Γ_coll.map Fin.val` at `outCycPtr`, and `R_coll.encode` at `outRPtr`,
  returning `v = outRPtr + R_coll.encode.length ≤ hp + l131CollapseSpace idx` with
  `Assn.free v idx.rem` preserved and `L131CollapsePost idx R_coll Γ_coll f_e' f_ext' i₀` holding.
* **Complexity:** time `l131CollapseCost idx = 600 * l131CollapseInLen idx + 2000` and space
  `l131CollapseSpace idx = 6 * l131CollapseInLen idx + 20`, both linear in
  `l131CollapseInLen idx = R_sph.encode.length + Γ_work_sph.length + vs_work.length + edges_work.length + 1`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Separation-Logic Helpers -/

private lemma c1c_free_eq_tank_debt (h n : ℕ) :
    Assn.free h n = Assn.tank h n * $ (-(n : ℤ)) := by
  rw [Assn.tank, mul_assoc, ← Assn.credits_add]
  simp

private lemma c1c_free_le_gc (h n : ℕ) : Assn.free h n ≤ Assn.gc :=
  le_trans (Assn.free_le_block h n) (Assn.noDebt_block h n)

private lemma c1c_free_split_hdr6 (hp n : ℕ) (hn : 6 ≤ n) :
    Assn.free hp n =
      (hp ↦ 0) * (hp + 1 ↦ 0) * (hp + 2 ↦ 0) * (hp + 3 ↦ 0) * (hp + 4 ↦ 0) * (hp + 5 ↦ 0) *
      Assn.free (hp + 6) (n - 6) := by
  have h0 := Assn.free_add' hp 6 (n - 6)
  rw [show 6 + (n - 6) = n by wr_omega] at h0
  rw [h0]
  have h6 : Assn.free hp 6 =
      (hp ↦ 0) * (hp + 1 ↦ 0) * (hp + 2 ↦ 0) * (hp + 3 ↦ 0) * (hp + 4 ↦ 0) * (hp + 5 ↦ 0) := by
    simp only [Assn.free, List.replicate_succ, List.replicate_zero, Assn.list_cons, Assn.list_nil,
      mul_one, Nat.add_assoc, mul_assoc]
  rw [h6]

private lemma c1c_free_split_peel13 (pScr F cLen : ℕ) :
    Assn.free pScr (13 * F + cLen) =
      Assn.free pScr F * Assn.free (pScr + F) F * Assn.free (pScr + F + F) F *
      Assn.free (pScr + F + F + F) F * Assn.free (pScr + F + F + F + F) F *
      Assn.free (pScr + F + F + F + F + F) (F + F) *
      Assn.free (pScr + F + F + F + F + F + F + F) cLen *
      Assn.free (pScr + F + F + F + F + F + F + F + cLen) F *
      Assn.free (pScr + F + F + F + F + F + F + F + cLen + F) F *
      Assn.free (pScr + F + F + F + F + F + F + F + cLen + F + F) F *
      Assn.free (pScr + F + F + F + F + F + F + F + cLen + F + F + F) F *
      Assn.free (pScr + F + F + F + F + F + F + F + cLen + F + F + F + F) F *
      Assn.free (pScr + F + F + F + F + F + F + F + cLen + F + F + F + F + F) F := by
  have h1 : 13 * F + cLen = F + (F + (F + (F + (F + ((F + F) + (cLen + (F + (F + (F + (F + (F + F))))))))))) := by
    wr_omega
  rw [h1]
  simp only [Assn.free_add', Nat.add_assoc, mul_assoc]

private lemma c1c_cells_len_le_flatMap (cells : List Cell) :
    4 * cells.length ≤ (cells.flatMap Cell.encode).length := by
  induction cells with
  | nil => simp
  | cons c cs ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append, cell_encode_length]
    wr_omega

/-! ## Section 2: `l131CollapsePeelStep` (Unpack + Peel) -/

@[expose] public section

/-- Phase 1 of the working-disk collapse: unpack `R_sph.map` from `R_sph.encode` into flat tables
and call `peelMapSide` toward `f_ext`. Returns `F' = kept.length`. -/
wram_def l131CollapsePeelStep (unpackP peelSideP : ℕ) (pR, pCyc, cLen, fExt, pScr) {
  F := mem[pR + 0]
  pT1 := pScr + F
  pT2 := pT1 + F
  pLab := pT2 + F
  tmp := unpackP(pR, pScr, pT1, pT2, pLab)
  pOnC := pLab + F
  pTank := pOnC + F
  pCycA := pTank + F
  pCycA := pCycA + F
  pKept := pCycA + cLen
  pOTN := pKept + F
  pNT0 := pOTN + F
  pNT1 := pNT0 + F
  pNT2 := pNT1 + F
  pNLab := pNT2 + F
  F' := peelSideP(pScr, pT1, pT2, pLab, F, pCyc, cLen, fExt,
    pOnC, pTank, pCycA, pKept, pOTN, pNT0, pNT1, pNT2, pNLab)
  return F'
}

structure L131PeelStepInput where
  R : SurfaceRendition
  C : List (Fin R.map.F)
  f_ext : Fin R.map.F

def l131CollapsePeelStepSpec (w : ℕ) : Spec L131PeelStepInput where
  pre := fun s args =>
    let F := s.R.map.F
    ⨆ (pR : ℕ) (pCyc : ℕ) (pScr : ℕ),
      ⌜args = [pR, pCyc, s.C.length, s.f_ext.1, pScr] ∧
        s.R.map.IsValid ∧ s.R.map.eulerChar = 2 ∧ s.R.map.toMap.IsCycle s.C ∧
        pR + s.R.encode.length < 2 ^ w ∧
        pCyc + s.C.length < 2 ^ w ∧
        pScr + (13 * F + s.C.length) < 2 ^ w⌝ *
      Assn.list pR s.R.encode *
      Assn.list pCyc (s.C.map Fin.val) *
      Assn.free pScr (13 * F + s.C.length)
  post := fun s args ret =>
    let M := s.R.map
    let F := M.F
    let C' := M.toMap.alignCycleToSide s.C s.f_ext
    ⨆ (pR : ℕ) (pCyc : ℕ) (pScr : ℕ) (side : List ℕ),
      let kept := keptFlagsBySide M.toMap side
      let M' := concretePeelMap M C' kept
      ⌜args = [pR, pCyc, s.C.length, s.f_ext.1, pScr] ∧
        ret = M'.F ∧ M'.F ≤ F ∧ side.length = F ∧
        (∀ z : Fin F, side.getD z.1 0 = 1 ↔ M.toMap.SameFaceSide s.C s.f_ext z) ∧
        (∀ z < F, side.getD z 0 = 0 ∨ side.getD z 0 = 1)⌝ *
      Assn.list pR s.R.encode *
      Assn.list pCyc (s.C.map Fin.val) *
      Assn.block pScr (2 * F) *
      Assn.list (pScr + 2 * F) (mapT2Table M.toMap) *
      Assn.list (pScr + 3 * F) (nodeMapLabTable M) *
      Assn.block (pScr + 4 * F) F *
      Assn.list (pScr + 5 * F) side *
      Assn.block (pScr + 6 * F) F *
      Assn.list (pScr + 7 * F) (C'.map Fin.val) *
      Assn.list (pScr + 7 * F + s.C.length) (kept.map Fin.val) *
      Assn.block (pScr + 7 * F + s.C.length + M'.F) (F - M'.F) *
      Assn.list (pScr + 8 * F + s.C.length) (oldToNewTable M.toMap side) *
      Assn.list (pScr + 9 * F + s.C.length) (mapT0Table M'.toMap) *
      Assn.block (pScr + 9 * F + s.C.length + M'.F) (F - M'.F) *
      Assn.list (pScr + 10 * F + s.C.length) (mapT1Table M'.toMap) *
      Assn.block (pScr + 10 * F + s.C.length + M'.F) (F - M'.F) *
      Assn.list (pScr + 11 * F + s.C.length) (mapT2Table M'.toMap) *
      Assn.block (pScr + 11 * F + s.C.length + M'.F) (F - M'.F) *
      Assn.block (pScr + 12 * F + s.C.length) F

def l131CollapsePeelStepCost (F cLen : ℕ) : ℕ :=
  unpackSurfMapCost F + peelMapSideCost F cLen + 2 * F + 150

end

set_option maxHeartbeats 600000 in
public theorem l131CollapsePeelStep_meets {w : ℕ} {p : Program} {f unpackP peelSideP : ℕ}
    (hp : p.procs[f]? = some (l131CollapsePeelStep unpackP peelSideP))
    (hUnpack : Meets w p unpackP ((unpackSurfMapSpec w).withCost fun R _ => unpackSurfMapCost R.map.F))
    (hPeel : Meets w p peelSideP ((peelMapSideSpec w).withCost fun s _ => peelMapSideCost s.M.F s.C.length)) :
    Meets w p f ((l131CollapsePeelStepSpec w).withCost fun s _ => l131CollapsePeelStepCost s.R.map.F s.C.length) := by
  sep_enter s with hMv hχ hC hpR hpCyc hpScr
  rcases s with ⟨R, C, f_ext⟩
  dsimp only [l131CollapsePeelStepCost] at *
  let M := R.map
  let F := M.F
  obtain ⟨hRlen, hF_get, _, _⟩ := surfRend_encode_map_getElem R
  sep_apply c1c_free_split_peel13 pScr F C.length
  sep_step; (try subst F_1); rw [hF_get]
  sep_step; try subst pT1
  sep_step; try subst pT2
  sep_step; try subst pLab
  sep_step from R -- unpackP
  sep_step; try subst pOnC
  sep_step; try subst pTank
  sep_step; try subst pCycA
  sep_step; try subst pCycA
  sep_step; try subst pKept
  sep_step; try subst pOTN
  sep_step; try subst pNT0
  sep_step; try subst pNT1
  sep_step; try subst pNT2
  sep_step; try subst pNLab
  sep_apply (show Assn.free (pScr + F + F + F + F + F) (F + F) =
      Assn.tank (pScr + F + F + F + F + F) (F + F + 0) * $ (-((F + F : ℕ) : ℤ)) by
    rw [Nat.add_zero]; exact c1c_free_eq_tank_debt _ _)
  have hMF_eq : M.F = R.map.F := rfl
  sep_step from (⟨R.map, C, f_ext, 0⟩ : PeelMapInput) -- peelSideP
  try subst F'
  let kept := keptFlagsBySide M.toMap side
  let C' := M.toMap.alignCycleToSide C f_ext
  let M' := concretePeelMap M C' kept
  have hkept_le : M'.F ≤ F := by
    change kept.length ≤ F
    simpa [kept, keptFlagsBySide] using List.length_filter_le _ (List.finRange F)
  -- Collapse unused scratch regions (`pT0..pT1`, `pOnC`, `pNLab`, and `F - F'` tails) into blocks.
  sep_apply (show Assn.list pScr (mapT0Table M.toMap) * Assn.list (pScr + F) (mapT1Table M.toMap) ≤
      Assn.block pScr (2 * F) by
    have h1 := Assn.list_le_block (a := pScr) (mapT0Table_length M.toMap)
    have h2 := Assn.list_le_block (a := pScr + F) (mapT1Table_length M.toMap)
    have h3 : Assn.block pScr F * Assn.block (pScr + F) F = Assn.block pScr (2 * F) := by
      rw [← Assn.block_add, show F + F = 2 * F by wr_omega]
    exact le_trans (Assn.mul_le_mul_of_le h1 h2) (le_of_eq h3))
  sep_apply (Assn.list_le_block (a := pScr + F + F + F + F) (cycleMarkArray_spec hMv.1 C).1)
  sep_apply (show Assn.tank (pScr + F + F + F + F + F + (F + F)) 0 = 1 by simp [Assn.tank])
  sep_apply (Assn.free_le_block (pScr + F + F + F + F + F + F + F + C.length + M'.F) (F - M'.F))
  sep_apply (Assn.free_le_block (pScr + F + F + F + F + F + F + F + C.length + F + F + M'.F) (F - M'.F))
  sep_apply (Assn.free_le_block (pScr + F + F + F + F + F + F + F + C.length + F + F + F + M'.F) (F - M'.F))
  sep_apply (Assn.free_le_block (pScr + F + F + F + F + F + F + F + C.length + F + F + F + F + M'.F) (F - M'.F))
  sep_apply (show Assn.list (pScr + F + F + F + F + F + F + F + C.length + F + F + F + F + F) (nodeMapLabTable M') *
      Assn.free (pScr + F + F + F + F + F + F + F + C.length + F + F + F + F + F + M'.F) (F - M'.F) ≤
      Assn.block (pScr + 12 * F + C.length) F by
    have h1 := Assn.list_le_block (a := pScr + F + F + F + F + F + F + F + C.length + F + F + F + F + F)
      (nodeMapLabTable_length M')
    have h2 := Assn.free_le_block (pScr + F + F + F + F + F + F + F + C.length + F + F + F + F + F + M'.F) (F - M'.F)
    refine le_trans (Assn.mul_le_mul_of_le h1 h2) ?_
    rw [← Assn.block_add, show M'.F + (F - M'.F) = F by wr_omega,
        show pScr + F + F + F + F + F + F + F + C.length + F + F + F + F + F = pScr + 12 * F + C.length by wr_omega])
  have ha2 : pScr + F + F = pScr + 2 * F := by wr_omega
  have ha3 : pScr + F + F + F = pScr + 3 * F := by wr_omega
  have ha4 : pScr + F + F + F + F = pScr + 4 * F := by wr_omega
  have ha5 : pScr + F + F + F + F + F = pScr + 5 * F := by wr_omega
  have ha6 : pScr + F + F + F + F + F + F = pScr + 6 * F := by wr_omega
  have ha7 : pScr + F + F + F + F + F + F + F = pScr + 7 * F := by wr_omega
  have ha8 : pScr + F + F + F + F + F + F + F + C.length + F = pScr + 8 * F + C.length := by wr_omega
  have ha9 : pScr + F + F + F + F + F + F + F + C.length + F + F = pScr + 9 * F + C.length := by wr_omega
  have ha10 : pScr + F + F + F + F + F + F + F + C.length + F + F + F = pScr + 10 * F + C.length := by wr_omega
  have ha11 : pScr + F + F + F + F + F + F + F + C.length + F + F + F + F = pScr + 11 * F + C.length := by wr_omega
  rw [ha11, ha10, ha9, ha8, ha7, ha6, ha5, ha4, ha3, ha2]
  sep_step

/-! ## Section 3: `l131CollapseEmitStep` (Cycle, Map, Working Cell, Exterior Cells, Header) -/

@[expose] public section

/-- Phase 2 of the working-disk collapse: extract `Γ_coll` and `Ω_work`, compute `feNew` and
`fextNew`, serialize `R_coll.encode` (`M_coll.encode ++ [1 + extCells.length] ++ c_work.encode ++
extBytes`), write the 6-word header at `hp .. hp + 5`, and return `v = outRPtr + R_coll.encode.length`. -/
wram_def l131CollapseEmitStep (extCycP emitMapP emitCellP filtCellsP : ℕ)
    (pR, cLen, fExt, pVs, vsLen, pEs, esLen, pScr, F', hp) {
  F := mem[pR + 0]
  off4 := 1 + F
  off4 := off4 + F
  off4 := off4 + F
  off4 := off4 + F
  numCells := mem[pR + off4]
  pT2 := pScr + F
  pT2 := pT2 + F
  pLab := pT2 + F
  pSide := pLab + F
  pSide := pSide + F
  pCycA := pSide + F
  pCycA := pCycA + F
  pKept := pCycA + cLen
  pOTN := pKept + F
  pNT0 := pOTN + F
  pNT1 := pNT0 + F
  pNT2 := pNT1 + F
  pOm := pNT2 + F
  pOm := pOm + F
  outCycPtr := pOm + cLen
  outRPtr := outCycPtr + cLen
  tmp := extCycP(pCycA, cLen, pOTN, pLab, outCycPtr, pOm)
  c0 := mem[pCycA + 0]
  c02 := mem[pT2 + c0]
  feNew := mem[pOTN + c02]
  fextNew := mem[pOTN + fExt]
  mapLen := emitMapP(pR, F, pNT0, pNT1, pNT2, pKept, F', outRPtr)
  pCnt := outRPtr + mapLen
  pBody := pCnt + 1
  pos1 := emitCellP(pOm, 0, cLen, pVs, 0, vsLen, pEs, 0, esLen, feNew, pBody, 0)
  bodyLen := filtCellsP(pR, F, numCells, pSide, pOTN, pCnt, pBody, pos1)
  outRLen := mapLen + 1
  outRLen := outRLen + bodyLen
  v := outRPtr + outRLen
  mem[hp + 0] := outRPtr
  mem[hp + 1] := outRLen
  mem[hp + 2] := outCycPtr
  mem[hp + 3] := feNew
  mem[hp + 4] := fextNew
  mem[hp + 5] := 0
  return v
}

structure L131EmitStepInput where
  R : SurfaceRendition
  C : List (Fin R.map.F)
  f_ext : Fin R.map.F
  side : List ℕ
  mG : ℕ
  vs_work : List ℕ
  edges_work : List (Fin mG)
  remOut : ℕ

def l131CollapseEmitStepSpec (w : ℕ) : Spec L131EmitStepInput where
  pre := fun s args =>
    let M := s.R.map
    let F := M.F
    let C' := M.toMap.alignCycleToSide s.C s.f_ext
    let kept := keptFlagsBySide M.toMap s.side
    let M' := concretePeelMap M C' kept
    let cLen := s.C.length
    let vsLen := s.vs_work.length
    let esLen := s.edges_work.length
    ⨆ (pR : ℕ) (pVs : ℕ) (pEs : ℕ) (pScr : ℕ) (hp : ℕ),
      let pOm := pScr + 13 * F + cLen
      let outCycPtr := pOm + cLen
      let outRPtr := outCycPtr + cLen
      ⌜args = [pR, cLen, s.f_ext.1, pVs, vsLen, pEs, esLen, pScr, M'.F, hp] ∧
        M.IsValid ∧ 0 < cLen ∧
        (∀ c ∈ s.C, ∃ v, M.lab c = some v) ∧
        (∀ c ∈ s.R.cells, c.face < F) ∧
        s.side.length = F ∧
        1 + 4 * M'.F + 1 + (cLen + vsLen + esLen + 4) + (s.R.cells.flatMap Cell.encode).length ≤ s.remOut ∧
        pR + s.R.encode.length < 2 ^ w ∧
        pVs + vsLen < 2 ^ w ∧ pEs + esLen < 2 ^ w ∧
        hp + 6 < 2 ^ w ∧
        outRPtr + s.remOut < 2 ^ w⌝ *
      Assn.list pR s.R.encode *
      Assn.list pVs s.vs_work *
      Assn.list pEs (s.edges_work.map Fin.val) *
      (hp ↦ 0) * (hp + 1 ↦ 0) * (hp + 2 ↦ 0) * (hp + 3 ↦ 0) * (hp + 4 ↦ 0) * (hp + 5 ↦ 0) *
      Assn.list (pScr + 2 * F) (mapT2Table M.toMap) *
      Assn.list (pScr + 3 * F) (nodeMapLabTable M) *
      Assn.list (pScr + 5 * F) s.side *
      Assn.list (pScr + 7 * F) (C'.map Fin.val) *
      Assn.list (pScr + 7 * F + cLen) (kept.map Fin.val) *
      Assn.list (pScr + 8 * F + cLen) (oldToNewTable M.toMap s.side) *
      Assn.list (pScr + 9 * F + cLen) (mapT0Table M'.toMap) *
      Assn.list (pScr + 10 * F + cLen) (mapT1Table M'.toMap) *
      Assn.list (pScr + 11 * F + cLen) (mapT2Table M'.toMap) *
      Assn.free pOm cLen *
      Assn.free outCycPtr cLen *
      Assn.free outRPtr s.remOut
  post := fun s args ret =>
    let M := s.R.map
    let F := M.F
    let C' := M.toMap.alignCycleToSide s.C s.f_ext
    let kept := keptFlagsBySide M.toMap s.side
    let M' := concretePeelMap M C' kept
    let otn := oldToNewTable M.toMap s.side
    let cLen := s.C.length
    let vsLen := s.vs_work.length
    let esLen := s.edges_work.length
    ⨆ (pR : ℕ) (pVs : ℕ) (pEs : ℕ) (pScr : ℕ) (hp : ℕ) (feNew : ℕ),
      let pOm := pScr + 13 * F + cLen
      let outCycPtr := pOm + cLen
      let outRPtr := outCycPtr + cLen
      let fextNew := otn.getD s.f_ext.1 0
      let R_coll := l131CollRend s.R s.C s.f_ext s.side s.vs_work s.edges_work feNew
      ⌜args = [pR, cLen, s.f_ext.1, pVs, vsLen, pEs, esLen, pScr, M'.F, hp] ∧
        (∀ h0 : 0 < C'.length, feNew = otn.getD (M.t2 (C'[0]'h0)).1 0) ∧
        ret = outRPtr + R_coll.encode.length⌝ *
      Assn.list pR s.R.encode *
      Assn.list pVs s.vs_work *
      Assn.list pEs (s.edges_work.map Fin.val) *
      (hp ↦ outRPtr) * (hp + 1 ↦ R_coll.encode.length) * (hp + 2 ↦ outCycPtr) *
      (hp + 3 ↦ feNew) * (hp + 4 ↦ fextNew) * (hp + 5 ↦ 0) *
      Assn.list (pScr + 2 * F) (mapT2Table M.toMap) *
      Assn.list (pScr + 3 * F) (nodeMapLabTable M) *
      Assn.list (pScr + 5 * F) s.side *
      Assn.list (pScr + 7 * F) (C'.map Fin.val) *
      Assn.list (pScr + 7 * F + cLen) (kept.map Fin.val) *
      Assn.list (pScr + 8 * F + cLen) otn *
      Assn.list (pScr + 9 * F + cLen) (mapT0Table M'.toMap) *
      Assn.list (pScr + 10 * F + cLen) (mapT1Table M'.toMap) *
      Assn.list (pScr + 11 * F + cLen) (mapT2Table M'.toMap) *
      Assn.list pOm (s.C.filterMap M.lab) *
      Assn.list outCycPtr (l131CollCycleVals M.toMap s.C s.f_ext s.side) *
      Assn.list outRPtr R_coll.encode *
      Assn.free (outRPtr + R_coll.encode.length) (s.remOut - R_coll.encode.length)

def l131CollapseEmitStepCost (R : SurfaceRendition) (cLen vsLen esLen : ℕ) : ℕ :=
  extractCollCycleCost cLen + emitCollapsedMapCost R.map.F +
  emitCellCost cLen vsLen esLen + filterEmitExtCellsCost R + 250

end

private lemma filterMap_lab_length_algo {M : NodeMap} (l : List (Fin M.F))
    (hl : ∀ c ∈ l, ∃ v, M.lab c = some v) : (l.filterMap M.lab).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨v, hv⟩ := hl a List.mem_cons_self
    simp only [List.filterMap_cons, hv, List.length_cons]
    exact congrArg (· + 1) (ih fun c hc => hl c (List.mem_cons_of_mem _ hc))

set_option maxHeartbeats 800000 in
public theorem l131CollapseEmitStep_meets {w : ℕ} {p : Program}
    {f extCycP emitMapP emitCellP filtCellsP : ℕ}
    (hp_proc : p.procs[f]? = some (l131CollapseEmitStep extCycP emitMapP emitCellP filtCellsP))
    (hExt : Meets w p extCycP ((extractCollCycleSpec w).withCost fun s _ => extractCollCycleCost s.C.length))
    (hMap : Meets w p emitMapP ((emitCollapsedMapSpec w).withCost fun s _ => emitCollapsedMapCost s.kept.length))
    (hCell : Meets w p emitCellP ((emitCellSpec w).withCost fun s _ => emitCellCost s.pLen s.vLen s.eLen))
    (hFilt : Meets w p filtCellsP ((filterEmitExtCellsSpec w).withCost fun s _ => filterEmitExtCellsCost s.R)) :
    Meets w p f ((l131CollapseEmitStepSpec w).withCost fun s _ =>
      l131CollapseEmitStepCost s.R s.C.length s.vs_work.length s.edges_work.length) := by
  sep_enter s with hMv hcPos hlab hfaces hsideL hremOut hpR hpVs hpEs hhp6 houtFit
  rcases s with ⟨R, C, f_ext, side, mG, vs_work, edges_work, remOut⟩
  dsimp only [l131CollapseEmitStepCost] at *
  let M := R.map
  let F := M.F
  let C' := M.toMap.alignCycleToSide C f_ext
  let kept := keptFlagsBySide M.toMap side
  let M' := concretePeelMap M C' kept
  let otn := oldToNewTable M.toMap side
  let Ω := C.filterMap M.lab
  obtain ⟨hRlen, hF_get, _, hNC_get⟩ := surfRend_encode_map_getElem R
  have hRlen' : R.encode.length = 1 + 4 * F + 1 + (R.cells.flatMap Cell.encode).length := hRlen
  have hC'_len : C'.length = C.length := Map.alignCycleToSide_length M.toMap C f_ext
  have hC'_pos : 0 < C'.length := by wr_omega
  have hotnL : otn.length = F := oldToNewPrefix_length M.toMap side F
  have hotnL' : (oldToNewTable M.toMap side).length = F := hotnL
  have hT2L : (mapT2Table R.map.toMap).length = R.map.F := mapT2Table_length R.map.toMap
  have hΩL : Ω.length = C.length := filterMap_lab_length_algo C hlab
  have hkept_le : kept.length ≤ F := by
    simpa [kept, keptFlagsBySide] using List.length_filter_le _ (List.finRange F)
  have hF'_eq : M'.F = kept.length := rfl
  have hremOut_kept : 1 + 4 * kept.length + 1 +
      (C.length + vs_work.length + edges_work.length + 4) +
      (R.cells.flatMap Cell.encode).length ≤ remOut := hremOut
  let c0f := C'[0]'hC'_pos
  let c02f := M.t2 c0f
  let feNew := otn.getD c02f.1 0
  let fextNew := otn.getD f_ext.1 0
  have hNC_get' : R.encode[1 + F + F + F + F]'(by wr_omega) = R.cells.length := by
    have : 1 + F + F + F + F = 1 + 4 * F := by wr_omega
    simpa only [this] using hNC_get
  have hc0_g : (C'.map Fin.val)[0]'(by simp [hC'_pos]) = c0f.1 := by simp [c0f]
  have hc02_g : (mapT2Table R.map.toMap)[c0f.1]'(by rw [hT2L]; exact c0f.2) = c02f.1 := by
    simp [mapT2Table, c02f, M]
  have hfeNew_g : otn[c02f.1]'(by rw [hotnL]; exact c02f.2) = feNew :=
    (List.getD_eq_getElem _ _ (by rw [hotnL]; exact c02f.2)).symm
  have hfextNew_g : otn[f_ext.1]'(by rw [hotnL]; exact f_ext.2) = fextNew :=
    (List.getD_eq_getElem _ _ (by rw [hotnL]; exact f_ext.2)).symm
  have hc0_lt : c0f.1 < R.map.F := c0f.2
  have hc02_lt : c02f.1 < F := c02f.2
  have hfext_lt : f_ext.1 < F := f_ext.2
  -- Compute pointers and read `F`, `numCells`.
  sep_step; (try subst F_1); rw [hF_get]
  sep_step; try subst off4
  sep_step; try subst off4
  sep_step; try subst off4
  sep_step; try subst off4
  sep_step; (try subst numCells); rw [hNC_get']
  sep_step; try subst pT2
  sep_step; try subst pT2
  sep_step; try subst pLab
  sep_step; try subst pSide
  sep_step; try subst pSide
  sep_step; try subst pCycA
  sep_step; try subst pCycA
  sep_step; try subst pKept
  sep_step; try subst pOTN
  sep_step; try subst pNT0
  sep_step; try subst pNT1
  sep_step; try subst pNT2
  sep_step; try subst pOm
  sep_step; try subst pOm
  sep_step; try subst outCycPtr
  sep_step; try subst outRPtr
  -- Normalize all computed addresses to `pScr + k * F (+ cLen)`.
  have ha2 : pScr + F + F = pScr + 2 * F := by wr_omega
  have ha3 : pScr + F + F + F = pScr + 3 * F := by wr_omega
  have ha5 : pScr + F + F + F + F + F = pScr + 5 * F := by wr_omega
  have ha7 : pScr + F + F + F + F + F + F + F = pScr + 7 * F := by wr_omega
  have ha8 : pScr + F + F + F + F + F + F + F + C.length + F = pScr + 8 * F + C.length := by wr_omega
  have ha9 : pScr + F + F + F + F + F + F + F + C.length + F + F = pScr + 9 * F + C.length := by wr_omega
  have ha10 : pScr + F + F + F + F + F + F + F + C.length + F + F + F = pScr + 10 * F + C.length := by wr_omega
  have ha11 : pScr + F + F + F + F + F + F + F + C.length + F + F + F + F = pScr + 11 * F + C.length := by wr_omega
  have ha13 : pScr + F + F + F + F + F + F + F + C.length + F + F + F + F + F + F =
      pScr + 13 * F + C.length := by wr_omega
  rw [ha13, ha11, ha10, ha9, ha8, ha7, ha5, ha3, ha2]
  -- Step 1: extract `Γ_coll.map Fin.val` and `Ω_work`.
  sep_step from (⟨M, C, f_ext, side⟩ : ExtractCycleInput)
  -- aligned cycle is nonempty
  have halign_pos : 0 < (List.map Fin.val (M.alignCycleToSide C f_ext)).length := by
    rw [List.length_map]; exact hC'_pos
  -- Step 2: read `feNew` and `fextNew`.
  sep_step; (try subst c0); rw [hc0_g]
  sep_step; (try subst c02); rw [hc02_g]
  sep_step; (try subst feNew_1); rw [hfeNew_g]
  sep_step; (try subst fextNew_1); rw [hfextNew_g]
  -- Step 3: emit `M'.encode`.
  sep_step from (⟨R, C', kept, remOut⟩ : EmitCollMapInput)
  try subst mapLen
  -- Split off `(pCnt ↦ 0)` and `Assn.list pBody []` from the remaining free tail.
  let outRPtr0 := pScr + 13 * F + C.length + C.length + C.length
  have hspCnt : Assn.free (outRPtr0 + (1 + 4 * kept.length)) (remOut - (1 + 4 * kept.length)) =
      (outRPtr0 + (1 + 4 * kept.length) ↦ 0) *
      Assn.list (outRPtr0 + (1 + 4 * kept.length) + 1) [] *
      Assn.free (outRPtr0 + (1 + 4 * kept.length) + 1 + ([] : List ℕ).length)
        (remOut - (1 + 4 * kept.length) - 1) := by
    have h1 := Assn.free_add' (outRPtr0 + (1 + 4 * kept.length)) 1 (remOut - (1 + 4 * kept.length) - 1)
    rw [show 1 + (remOut - (1 + 4 * kept.length) - 1) = remOut - (1 + 4 * kept.length) by wr_omega,
        Assn.free_succ, Assn.free_zero, mul_one] at h1
    simpa [Assn.list_nil] using h1
  sep_apply hspCnt
  sep_step; try subst pCnt
  sep_step; try subst pBody
  -- Step 4: emit working-disk cell `c_work`.
  have hcWork_eq : ({
      pArr := Ω, pOff := 0, pLen := C.length,
      vArr := vs_work, vOff := 0, vLen := vs_work.length,
      eArr := edges_work.map Fin.val, eOff := 0, eLen := edges_work.length,
      face := feNew, pref := [], rem := remOut - (1 + 4 * kept.length) - 1 } : EmitCellInput).toCell =
      l131CollWorkCell Ω vs_work edges_work feNew := by
    simp [EmitCellInput.toCell, l131CollWorkCell, hΩL]
  have hcWork_len : (l131CollWorkCell Ω vs_work edges_work feNew).encode.length =
      C.length + vs_work.length + edges_work.length + 4 := by
    simp [cell_encode_length, l131CollWorkCell, hΩL]
  sep_step from (⟨Ω, 0, C.length, vs_work, 0, vs_work.length, edges_work.map Fin.val, 0,
    edges_work.length, feNew, [], remOut - (1 + 4 * kept.length) - 1⟩ : EmitCellInput)
  rw [hcWork_eq]
  -- Step 5: filter & emit exterior cells and write cell count `1 + extCells.length` to `pCnt`.
  have hpos1_eq : ([] : List ℕ).length + (C.length + vs_work.length + edges_work.length + 4) =
      (l131CollWorkCell Ω vs_work edges_work feNew).encode.length := by
    simp [hcWork_len]
  rw [hpos1_eq]
  sep_step from (⟨R, side, (l131CollWorkCell Ω vs_work edges_work feNew).encode,
    remOut - (1 + 4 * kept.length) - 1 - (C.length + vs_work.length + edges_work.length + 4)⟩ :
    FilterEmitCellsInput)
  try subst bodyLen
  -- Join `M'.encode`, `(pCnt ↦ 1 + extCells.length)`, and cell bytes into `R_coll.encode`!
  let R_coll := l131CollRend R C f_ext side vs_work edges_work feNew
  have hM'_len : M'.encode.length = 1 + 4 * kept.length := nodeMap_encode_length M'
  have hR_coll_enc : R_coll.encode =
      M'.encode ++ [1 + (l131CollExtCells R side).length] ++
        ((l131CollWorkCell Ω vs_work edges_work feNew).encode ++
          (l131CollExtCells R side).flatMap Cell.encode) := by
    simp only [R_coll, SurfaceRendition.encode, M', l131CollMap, Ω, List.append_assoc,
      List.length_cons, List.flatMap_cons, List.cons_append, List.nil_append, Nat.add_comm]
    rfl
  have hR_coll_len : R_coll.encode.length =
      1 + 4 * kept.length + 1 +
        ((l131CollWorkCell Ω vs_work edges_work feNew).encode.length +
          ((l131CollExtCells R side).flatMap Cell.encode).length) := by
    rw [hR_coll_enc]
    simp only [List.length_append, List.length_cons, List.length_nil, hM'_len]
  have hjoinR : Assn.list outRPtr0 M'.encode *
      (outRPtr0 + (1 + 4 * kept.length) ↦ 1 + (l131CollExtCells R side).length) *
      Assn.list (outRPtr0 + (1 + 4 * kept.length) + 1)
        ((l131CollWorkCell Ω vs_work edges_work feNew).encode ++
          (l131CollExtCells R side).flatMap Cell.encode) =
      Assn.list outRPtr0 R_coll.encode := by
    conv_rhs => rw [hR_coll_enc, Assn.list_append, Assn.list_append, Assn.list_cons, Assn.list_nil, mul_one]
    simp only [hM'_len, List.length_append, List.length_cons, List.length_nil, Nat.add_assoc]
  have htail_eq : Assn.free (outRPtr0 + (1 + 4 * kept.length) + 1 +
        ((l131CollWorkCell Ω vs_work edges_work feNew).encode.length +
          ((l131CollExtCells R side).flatMap Cell.encode).length))
        (remOut - (1 + 4 * kept.length) - 1 - (C.length + vs_work.length + edges_work.length + 4) -
          ((l131CollExtCells R side).flatMap Cell.encode).length) =
      Assn.free (outRPtr0 + R_coll.encode.length) (remOut - R_coll.encode.length) := by
    congr 1 <;> wr_omega
  sep_apply hjoinR
  sep_apply htail_eq
  -- Step 6: compute `outRLen`, `v`, write the 6-word header at `hp .. hp + 5`, and return `v`.
  have hextBytes_le : ((l131CollExtCells R side).flatMap Cell.encode).length ≤
      (R.cells.flatMap Cell.encode).length :=
    flatMap_cell_encode_filter_le R.cells _ _
  have hR_coll_le_rem : R_coll.encode.length ≤ remOut := by wr_omega
  sep_step; try subst outRLen
  sep_step; try subst outRLen
  rw [← hR_coll_len]
  sep_step; try subst v
  sep_step -- hp + 0 := outRPtr
  sep_step -- hp + 1 := outRLen
  sep_step -- hp + 2 := outCycPtr
  sep_step -- hp + 3 := feNew
  sep_step -- hp + 4 := fextNew
  sep_step -- hp + 5 := 0
  dsimp only [emitCollapsedMapCost] at *
  sep_step -- return v
  intro _; rfl

/-! ## Section 4: Top-Level Program `l131CollapseMain` and Specification `l131CollapseSpec` -/

@[expose] public section

/-- Total input length parameter for the working-disk collapse program. -/
def l131CollapseInLen (idx : L131CollapseIdx) : ℕ :=
  idx.R_sph.encode.length + idx.Γ_work_sph.length + idx.vs_work.length + idx.edges_work.length + 1

/-- Linear heap-space budget (words) of the working-disk collapse program. -/
def l131CollapseSpace (idx : L131CollapseIdx) : ℕ :=
  6 * l131CollapseInLen idx + 20

/-- Linear time-step budget (credits) of the working-disk collapse program. -/
def l131CollapseCost (idx : L131CollapseIdx) : ℕ :=
  600 * l131CollapseInLen idx + 2000

/-- Top-level working-disk collapse procedure: runs `l131CollapsePeelStep` followed by
`l131CollapseEmitStep` using a linear scratch area at `hp + 6`. -/
wram_def l131CollapseMain (peelStepP emitStepP : ℕ)
    (pR, rLen, pCyc, cLen, fE, fExt, pVs, vsLen, pEs, esLen, hp) {
  pScr := hp + 6
  F' := peelStepP(pR, pCyc, cLen, fExt, pScr)
  v := emitStepP(pR, cLen, fExt, pVs, vsLen, pEs, esLen, pScr, F', hp)
  return v
}

/-- `outR, outCyc, feNew, fextNew, i0Val` are the encoded outputs of a valid working-disk collapse
for `idx`: there exist `(R_coll, Γ_coll, f_e', f_ext', i₀)` matching `(outR, outCyc, feNew,
fextNew, i0Val)` with `i₀.1 = 0` and satisfying the exact conclusion `L131CollapsePost` of the
working-disk collapse. -/
def IsL131CollapseAnswer (idx : L131CollapseIdx)
    (outR outCyc : List ℕ) (feNew fextNew i0Val : ℕ) : Prop :=
  ∃ (R_coll : SurfaceRendition) (Γ_coll : List (Fin R_coll.map.F))
    (f_e' f_ext' : Fin R_coll.map.F) (i₀ : Fin R_coll.cells.length),
    outR = R_coll.encode ∧
    outCyc = Γ_coll.map Fin.val ∧
    feNew = f_e'.1 ∧
    fextNew = f_ext'.1 ∧
    i0Val = i₀.1 ∧
    i₀.1 = 0 ∧
    L131CollapsePost idx R_coll Γ_coll f_e' f_ext' i₀

/-- **Word-RAM specification of the working-disk collapse program**:

* **Arguments:** `[pR, R_sph.encode.length, pCyc, Γ_work_sph.length, f_e.1, f_ext.1,
  pVs, vs_work.length, pEs, edges_work.length, hp]`.
* **Precondition:** `L131CollapsePre idx`, all input arrays and the heap budget
  `hp + l131CollapseSpace idx + idx.rem` fit in `2 ^ w`, owning the four input arrays,
  `Assn.free hp (l131CollapseSpace idx + idx.rem)`, and `$ (l131CollapseCost idx : ℤ)`.
* **Postcondition:** preserves the four input arrays, writes the 6-word header
  `[outRPtr, outR.length, outCycPtr, feNew, fextNew, i0Val]` at `hp .. hp + 5`,
  writes `outCyc` at `outCycPtr` and `outR` at `outRPtr`, returns
  `v = outRPtr + outR.length ≤ hp + l131CollapseSpace idx` with `Assn.free v idx.rem`
  intact, and asserts `IsL131CollapseAnswer idx outR outCyc feNew fextNew i0Val`
  (giving `(R_coll, Γ_coll, f_e', f_ext', i₀)` satisfying `L131CollapsePost`). -/
def l131CollapseSpec (w : ℕ) : Spec L131CollapseIdx where
  pre := fun idx args =>
    ⨆ (pR : ℕ) (pCyc : ℕ) (pVs : ℕ) (pEs : ℕ) (hp : ℕ),
      ⌜args = [pR, idx.R_sph.encode.length, pCyc, idx.Γ_work_sph.length,
               idx.f_e.1, idx.f_ext.1, pVs, idx.vs_work.length,
               pEs, idx.edges_work.length, hp] ∧
        L131CollapsePre idx ∧
        pR + idx.R_sph.encode.length < 2 ^ w ∧
        pCyc + idx.Γ_work_sph.length < 2 ^ w ∧
        pVs + idx.vs_work.length < 2 ^ w ∧
        pEs + idx.edges_work.length < 2 ^ w ∧
        hp + l131CollapseSpace idx + idx.rem < 2 ^ w⌝ *
      Assn.list pR idx.R_sph.encode *
      Assn.list pCyc (idx.Γ_work_sph.map Fin.val) *
      Assn.list pVs idx.vs_work *
      Assn.list pEs (idx.edges_work.map Fin.val) *
      Assn.free hp (l131CollapseSpace idx + idx.rem) *
      $ (l131CollapseCost idx : ℤ)
  post := fun idx args v =>
    ⨆ (pR : ℕ) (pCyc : ℕ) (pVs : ℕ) (pEs : ℕ) (hp : ℕ)
      (outRPtr : ℕ) (outCycPtr : ℕ) (feNew : ℕ) (fextNew : ℕ) (i0Val : ℕ)
      (outR : List ℕ) (outCyc : List ℕ),
      ⌜args = [pR, idx.R_sph.encode.length, pCyc, idx.Γ_work_sph.length,
               idx.f_e.1, idx.f_ext.1, pVs, idx.vs_work.length,
               pEs, idx.edges_work.length, hp] ∧
        hp + 6 ≤ outCycPtr ∧
        outCycPtr + outCyc.length = outRPtr ∧
        outRPtr + outR.length = v ∧
        v ≤ hp + l131CollapseSpace idx ∧
        outCyc.length = idx.Γ_work_sph.length ∧
        IsL131CollapseAnswer idx outR outCyc feNew fextNew i0Val⌝ *
      Assn.list pR idx.R_sph.encode *
      Assn.list pCyc (idx.Γ_work_sph.map Fin.val) *
      Assn.list pVs idx.vs_work *
      Assn.list pEs (idx.edges_work.map Fin.val) *
      (hp ↦ outRPtr) *
      (hp + 1 ↦ outR.length) *
      (hp + 2 ↦ outCycPtr) *
      (hp + 3 ↦ feNew) *
      (hp + 4 ↦ fextNew) *
      (hp + 5 ↦ i0Val) *
      Assn.block (hp + 6) (outCycPtr - (hp + 6)) *
      Assn.list outCycPtr outCyc *
      Assn.list outRPtr outR *
      Assn.free v idx.rem

end

private lemma c1c_merge_scratch_blocks (pScr F cLen F' : ℕ) (hF' : F' ≤ F)
    (lT2 lLab lSide lCycA lKept lOTN lNT0 lNT1 lNT2 lOm : List ℕ)
    (hT2 : lT2.length = F) (hLab : lLab.length = F) (hSide : lSide.length = F)
    (hCycA : lCycA.length = cLen) (hKept : lKept.length = F') (hOTN : lOTN.length = F)
    (hNT0 : lNT0.length = F') (hNT1 : lNT1.length = F') (hNT2 : lNT2.length = F')
    (hOm : lOm.length = cLen) :
    Assn.block pScr (2 * F) *
    Assn.list (pScr + 2 * F) lT2 *
    Assn.list (pScr + 3 * F) lLab *
    Assn.block (pScr + 4 * F) F *
    Assn.list (pScr + 5 * F) lSide *
    Assn.block (pScr + 6 * F) F *
    Assn.list (pScr + 7 * F) lCycA *
    Assn.list (pScr + 7 * F + cLen) lKept *
    Assn.block (pScr + 7 * F + cLen + F') (F - F') *
    Assn.list (pScr + 8 * F + cLen) lOTN *
    Assn.list (pScr + 9 * F + cLen) lNT0 *
    Assn.block (pScr + 9 * F + cLen + F') (F - F') *
    Assn.list (pScr + 10 * F + cLen) lNT1 *
    Assn.block (pScr + 10 * F + cLen + F') (F - F') *
    Assn.list (pScr + 11 * F + cLen) lNT2 *
    Assn.block (pScr + 11 * F + cLen + F') (F - F') *
    Assn.block (pScr + 12 * F + cLen) F *
    Assn.list (pScr + 13 * F + cLen) lOm ≤
    Assn.block pScr (13 * F + 2 * cLen) := by
  have bT2 := Assn.list_le_block (a := pScr + 2 * F) hT2
  have bLab := Assn.list_le_block (a := pScr + 3 * F) hLab
  have bSide := Assn.list_le_block (a := pScr + 5 * F) hSide
  have bCycA := Assn.list_le_block (a := pScr + 7 * F) hCycA
  have bKept : Assn.list (pScr + 7 * F + cLen) lKept * Assn.block (pScr + 7 * F + cLen + F') (F - F') ≤
      Assn.block (pScr + 7 * F + cLen) F := by
    refine le_trans (Assn.mul_le_mul_of_le (Assn.list_le_block hKept) le_rfl) ?_
    rw [← Assn.block_add, show F' + (F - F') = F by wr_omega]
  have bOTN := Assn.list_le_block (a := pScr + 8 * F + cLen) hOTN
  have bNT0 : Assn.list (pScr + 9 * F + cLen) lNT0 * Assn.block (pScr + 9 * F + cLen + F') (F - F') ≤
      Assn.block (pScr + 9 * F + cLen) F := by
    refine le_trans (Assn.mul_le_mul_of_le (Assn.list_le_block hNT0) le_rfl) ?_
    rw [← Assn.block_add, show F' + (F - F') = F by wr_omega]
  have bNT1 : Assn.list (pScr + 10 * F + cLen) lNT1 * Assn.block (pScr + 10 * F + cLen + F') (F - F') ≤
      Assn.block (pScr + 10 * F + cLen) F := by
    refine le_trans (Assn.mul_le_mul_of_le (Assn.list_le_block hNT1) le_rfl) ?_
    rw [← Assn.block_add, show F' + (F - F') = F by wr_omega]
  have bNT2 : Assn.list (pScr + 11 * F + cLen) lNT2 * Assn.block (pScr + 11 * F + cLen + F') (F - F') ≤
      Assn.block (pScr + 11 * F + cLen) F := by
    refine le_trans (Assn.mul_le_mul_of_le (Assn.list_le_block hNT2) le_rfl) ?_
    rw [← Assn.block_add, show F' + (F - F') = F by wr_omega]
  have bOm := Assn.list_le_block (a := pScr + 13 * F + cLen) hOm
  have hstep : Assn.block pScr (2 * F) *
      Assn.block (pScr + 2 * F) F *
      Assn.block (pScr + 3 * F) F *
      Assn.block (pScr + 4 * F) F *
      Assn.block (pScr + 5 * F) F *
      Assn.block (pScr + 6 * F) F *
      Assn.block (pScr + 7 * F) cLen *
      Assn.block (pScr + 7 * F + cLen) F *
      Assn.block (pScr + 8 * F + cLen) F *
      Assn.block (pScr + 9 * F + cLen) F *
      Assn.block (pScr + 10 * F + cLen) F *
      Assn.block (pScr + 11 * F + cLen) F *
      Assn.block (pScr + 12 * F + cLen) F *
      Assn.block (pScr + 13 * F + cLen) cLen =
      Assn.block pScr (13 * F + 2 * cLen) := by
    rw [← Assn.block_add, show 2 * F + F = 3 * F by wr_omega,
        ← Assn.block_add, show 3 * F + F = 4 * F by wr_omega,
        ← Assn.block_add, show 4 * F + F = 5 * F by wr_omega,
        ← Assn.block_add, show 5 * F + F = 6 * F by wr_omega,
        ← Assn.block_add, show 6 * F + F = 7 * F by wr_omega,
        ← Assn.block_add, show pScr + 7 * F + cLen = pScr + (7 * F + cLen) by wr_omega,
        ← Assn.block_add, show pScr + 8 * F + cLen = pScr + (7 * F + cLen + F) by wr_omega,
        ← Assn.block_add, show pScr + 9 * F + cLen = pScr + (7 * F + cLen + F + F) by wr_omega,
        ← Assn.block_add, show pScr + 10 * F + cLen = pScr + (7 * F + cLen + F + F + F) by wr_omega,
        ← Assn.block_add, show pScr + 11 * F + cLen = pScr + (7 * F + cLen + F + F + F + F) by wr_omega,
        ← Assn.block_add, show pScr + 12 * F + cLen = pScr + (7 * F + cLen + F + F + F + F + F) by wr_omega,
        ← Assn.block_add, show pScr + 13 * F + cLen = pScr + (7 * F + cLen + F + F + F + F + F + F) by wr_omega,
        ← Assn.block_add]
    congr 1; wr_omega
  calc _
      ≤ Assn.block pScr (2 * F) *
        Assn.block (pScr + 2 * F) F *
        Assn.block (pScr + 3 * F) F *
        Assn.block (pScr + 4 * F) F *
        Assn.block (pScr + 5 * F) F *
        Assn.block (pScr + 6 * F) F *
        Assn.block (pScr + 7 * F) cLen *
        (Assn.list (pScr + 7 * F + cLen) lKept * Assn.block (pScr + 7 * F + cLen + F') (F - F')) *
        Assn.block (pScr + 8 * F + cLen) F *
        (Assn.list (pScr + 9 * F + cLen) lNT0 * Assn.block (pScr + 9 * F + cLen + F') (F - F')) *
        (Assn.list (pScr + 10 * F + cLen) lNT1 * Assn.block (pScr + 10 * F + cLen + F') (F - F')) *
        (Assn.list (pScr + 11 * F + cLen) lNT2 * Assn.block (pScr + 11 * F + cLen + F') (F - F')) *
        Assn.block (pScr + 12 * F + cLen) F *
        Assn.block (pScr + 13 * F + cLen) cLen := by
          simp only [mul_assoc]
          exact Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le bT2 (Assn.mul_le_mul_of_le bLab
            (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le bSide (Assn.mul_le_mul_of_le le_rfl
              (Assn.mul_le_mul_of_le bCycA (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl
                (Assn.mul_le_mul_of_le bOTN (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl
                  (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl
                    (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl bOm))))))))))))))))
    _ ≤ Assn.block pScr (2 * F) *
        Assn.block (pScr + 2 * F) F *
        Assn.block (pScr + 3 * F) F *
        Assn.block (pScr + 4 * F) F *
        Assn.block (pScr + 5 * F) F *
        Assn.block (pScr + 6 * F) F *
        Assn.block (pScr + 7 * F) cLen *
        Assn.block (pScr + 7 * F + cLen) F *
        Assn.block (pScr + 8 * F + cLen) F *
        Assn.block (pScr + 9 * F + cLen) F *
        Assn.block (pScr + 10 * F + cLen) F *
        Assn.block (pScr + 11 * F + cLen) F *
        Assn.block (pScr + 12 * F + cLen) F *
        Assn.block (pScr + 13 * F + cLen) cLen := by
          simp only [mul_assoc]
          refine Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl
            (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl
              (Assn.mul_le_mul_of_le le_rfl ?_))))))
          rw [← mul_assoc (Assn.list (pScr + 7 * F + cLen) lKept)]
          refine Assn.mul_le_mul_of_le bKept (Assn.mul_le_mul_of_le le_rfl ?_)
          rw [← mul_assoc (Assn.list (pScr + 9 * F + cLen) lNT0)]
          refine Assn.mul_le_mul_of_le bNT0 ?_
          rw [← mul_assoc (Assn.list (pScr + 10 * F + cLen) lNT1)]
          refine Assn.mul_le_mul_of_le bNT1 ?_
          rw [← mul_assoc (Assn.list (pScr + 11 * F + cLen) lNT2)]
          exact Assn.mul_le_mul_of_le bNT2 le_rfl
    _ = Assn.block pScr (13 * F + 2 * cLen) := hstep

set_option maxHeartbeats 800000 in
public theorem l131CollapseMain_meets {w : ℕ} {p : Program} {f peelStepP emitStepP : ℕ}
    (hp_proc : p.procs[f]? = some (l131CollapseMain peelStepP emitStepP))
    (hPeel : 2 < 2 ^ w → Meets w p peelStepP
      ((l131CollapsePeelStepSpec w).withCost fun s _ => l131CollapsePeelStepCost s.R.map.F s.C.length))
    (hEmit : 2 < 2 ^ w → Meets w p emitStepP
      ((l131CollapseEmitStepSpec w).withCost fun s _ =>
        l131CollapseEmitStepCost s.R s.C.length s.vs_work.length s.edges_work.length)) :
    Meets w p f (l131CollapseSpec w) := by
  sep_enter idx with hPre hpR hpCyc hpVs hpEs hhpFit
  let M := idx.R_sph.map
  let F := M.F
  let cLen := idx.Γ_work_sph.length
  let vsLen := idx.vs_work.length
  let esLen := idx.edges_work.length
  let rLen := idx.R_sph.encode.length
  let sp := l131CollapseSpace idx
  have hsp_ge20 : 20 ≤ sp := by dsimp only [sp, l131CollapseSpace, l131CollapseInLen]; wr_omega
  have hw2 : 2 < 2 ^ w := by wr_omega
  have hPeel' := hPeel hw2
  have hEmit' := hEmit hw2
  have hRlen : rLen = 1 + 4 * F + 1 + (idx.R_sph.cells.flatMap Cell.encode).length :=
    surfaceRendition_encode_length idx.R_sph
  have hcells_le : 4 * idx.R_sph.cells.length ≤ (idx.R_sph.cells.flatMap Cell.encode).length :=
    c1c_cells_len_le_flatMap idx.R_sph.cells
  have hMv : M.IsValid := hPre.1.1
  have hχ : M.eulerChar = 2 := hPre.2.1
  have hC : M.toMap.IsCycle idx.Γ_work_sph := hPre.2.2.1
  have hlab : ∀ c ∈ idx.Γ_work_sph, ∃ v, M.lab c = some v := hPre.2.2.2.1
  have hfaces : ∀ c ∈ idx.R_sph.cells, c.face < F := fun c hc => (hPre.1.2.2.1 c hc).2.2.2.choose
  have hcPos : 0 < cLen := hC.1
  -- Space accounting for splitting `Assn.free hp (sp + idx.rem)`.
  have hscr_le : 6 + 13 * F + 3 * cLen ≤ sp := by
    dsimp only [sp, l131CollapseSpace, l131CollapseInLen]; wr_omega
  let remOut := sp - (6 + 13 * F + 3 * cLen)
  have hremOut_ge : 1 + 4 * F + 1 + (cLen + vsLen + esLen + 4) +
      (idx.R_sph.cells.flatMap Cell.encode).length ≤ remOut := by
    dsimp only [remOut, sp, l131CollapseSpace, l131CollapseInLen]; wr_omega
  -- Split `Assn.free hp (sp + idx.rem)` into header(6), peelScratch(13*F+cLen), pOm(cLen), outCyc(cLen), outR(remOut+idx.rem).
  sep_apply c1c_free_split_hdr6 hp (sp + idx.rem) (by wr_omega)
  have hsp_rest : Assn.free (hp + 6) (sp + idx.rem - 6) =
      Assn.free (hp + 6) (13 * F + cLen) *
      Assn.free (hp + 6 + 13 * F + cLen) cLen *
      Assn.free (hp + 6 + 13 * F + cLen + cLen) cLen *
      Assn.free (hp + 6 + 13 * F + cLen + cLen + cLen) (remOut + idx.rem) := by
    have h1 : sp + idx.rem - 6 = (13 * F + cLen) + (cLen + (cLen + (remOut + idx.rem))) := by
      dsimp only [remOut]; wr_omega
    rw [h1]
    simp only [Assn.free_add', Nat.add_assoc, mul_assoc]
  sep_apply hsp_rest
  -- Step 1: `pScr := hp + 6` and call `peelStepP`.
  have hpScr_lt : hp + 6 + (13 * idx.R_sph.map.F + idx.Γ_work_sph.length) < 2 ^ w := by
    dsimp only [M, F, cLen, sp] at hscr_le; wr_omega
  have houtR_lt : hp + 6 + 13 * idx.R_sph.map.F + idx.Γ_work_sph.length + idx.Γ_work_sph.length +
      idx.Γ_work_sph.length + (remOut + idx.rem) < 2 ^ w := by
    dsimp only [remOut, M, F, cLen, sp] at hscr_le ⊢; wr_omega
  sep_step -- pScr := hp + 6
  sep_step from (⟨idx.R_sph, idx.Γ_work_sph, idx.f_ext⟩ : L131PeelStepInput)
  try subst F'
  let C' := M.toMap.alignCycleToSide idx.Γ_work_sph idx.f_ext
  let kept := keptFlagsBySide M.toMap side
  let M' := concretePeelMap M C' kept
  -- Step 2: call `emitStepP`.
  have hremOut_emit : 1 + 4 * M'.F + 1 +
      (idx.Γ_work_sph.length + idx.vs_work.length + idx.edges_work.length + 4) +
      (idx.R_sph.cells.flatMap Cell.encode).length ≤ remOut + idx.rem := by
    have hF'_le0 : M'.F ≤ F := by assumption
    dsimp only [cLen, vsLen, esLen] at hremOut_ge
    wr_omega
  sep_step from (⟨idx.R_sph, idx.Γ_work_sph, idx.f_ext, side, idx.G.m, idx.vs_work, idx.edges_work,
    remOut + idx.rem⟩ : L131EmitStepInput)
  try subst v
  -- Step 3: apply `l131CollapseConcrete_correct` to witness `(Γ_coll, f_e', f_ext', i₀)`.
  have hF'_le : M'.F ≤ F := by assumption
  have hside_l : side.length = F := by assumption
  have hside_iff : ∀ z : Fin F, side.getD z.1 0 = 1 ↔ M.toMap.SameFaceSide idx.Γ_work_sph idx.f_ext z := by
    assumption
  have hC'_pos : 0 < C'.length := by rw [Map.alignCycleToSide_length]; exact hcPos
  have hfeNew_eq : feNew = (oldToNewTable M.toMap side).getD (M.t2 (C'[0]'hC'_pos)).1 0 := by
    have hfe_all : ∀ h0 : 0 < C'.length, feNew = (oldToNewTable M.toMap side).getD (M.t2 (C'[0]'h0)).1 0 := by
      assumption
    exact hfe_all hC'_pos
  subst hfeNew_eq
  obtain ⟨Γ_coll, f_e', f_ext', i₀, hi₀_val, hfe'_val, hfext'_val, hΓc_vals, hPost⟩ :=
    l131CollapseConcrete_correct idx hPre side hside_iff
  let R_coll := l131CollRend idx.R_sph idx.Γ_work_sph idx.f_ext side idx.vs_work idx.edges_work
    ((oldToNewTable M.toMap side).getD (M.t2 (C'[0]'hC'_pos)).1 0)
  have hΓc_len : Γ_coll.length = cLen := by
    have h1 := congrArg List.length hΓc_vals
    simp only [List.length_map, l131CollCycleVals, Map.alignCycleToSide_length] at h1
    exact h1
  have hR_coll_len_le : R_coll.encode.length ≤ remOut := by
    have h1 := l131CollRend_encode_length_le idx.R_sph idx.Γ_work_sph idx.f_ext side
      idx.vs_work idx.edges_work ((oldToNewTable M.toMap side).getD (M.t2 (C'[0]'hC'_pos)).1 0)
    dsimp only [R_coll, remOut, sp, l131CollapseSpace, l131CollapseInLen] at h1 ⊢
    wr_omega
  -- Merge all scratch arrays and blocks into `Assn.block (hp + 6) (13 * F + 2 * cLen)`.
  sep_apply (c1c_merge_scratch_blocks (hp + 6) F cLen M'.F hF'_le
    (mapT2Table M.toMap) (nodeMapLabTable M) side (C'.map Fin.val) (kept.map Fin.val)
    (oldToNewTable M.toMap side) (mapT0Table M'.toMap) (mapT1Table M'.toMap) (mapT2Table M'.toMap)
    (idx.Γ_work_sph.filterMap M.lab)
    (mapT2Table_length _) (nodeMapLabTable_length _) hside_l
    (by simp [C', Map.alignCycleToSide_length, cLen])
    (List.length_map _) (oldToNewPrefix_length _ _ _)
    (mapT0Table_length _) (mapT1Table_length _) (mapT2Table_length _)
    (filterMap_lab_length_algo idx.Γ_work_sph hlab))
  -- Split remaining free tail into `Assn.free v idx.rem` and drop unused free words.
  let outCycPtr0 := hp + 6 + 13 * F + cLen + cLen
  let outRPtr0 := outCycPtr0 + cLen
  sep_apply (show Assn.free (outRPtr0 + R_coll.encode.length) (remOut + idx.rem - R_coll.encode.length) =
      Assn.free (outRPtr0 + R_coll.encode.length) idx.rem *
      Assn.free (outRPtr0 + R_coll.encode.length + idx.rem) (remOut - R_coll.encode.length) by
    rw [show remOut + idx.rem - R_coll.encode.length = idx.rem + (remOut - R_coll.encode.length) by wr_omega,
        Assn.free_add'])
  sep_apply c1c_free_le_gc (outRPtr0 + R_coll.encode.length + idx.rem) (remOut - R_coll.encode.length)
  have hblk_eq : Assn.block (hp + 6) (13 * F + 2 * cLen) =
      Assn.block (hp + 6) (outCycPtr0 - (hp + 6)) := by
    congr 1; dsimp only [outCycPtr0]; wr_omega
  sep_apply hblk_eq
  have hans : IsL131CollapseAnswer idx R_coll.encode
      (l131CollCycleVals M.toMap idx.Γ_work_sph idx.f_ext side)
      ((oldToNewTable M.toMap side).getD (M.t2 (C'[0]'hC'_pos)).1 0)
      ((oldToNewTable M.toMap side).getD idx.f_ext.1 0) 0 :=
    ⟨R_coll, Γ_coll, f_e', f_ext', i₀, rfl, hΓc_vals.symm, hfe'_val.symm, hfext'_val.symm,
      hi₀_val.symm, hi₀_val, hPost⟩
  have hcyc_len : (l131CollCycleVals M.toMap idx.Γ_work_sph idx.f_ext side).length = cLen := by
    rw [← hΓc_vals, List.length_map, hΓc_len]
  -- Discharge time credits:
  -- `l131CollapsePeelStepCost + l131CollapseEmitStepCost + 100 ≤ l131CollapseCost idx`.
  have hcost_le : l131CollapsePeelStepCost F cLen + l131CollapseEmitStepCost idx.R_sph cLen vsLen esLen + 100 ≤
      l131CollapseCost idx := by
    dsimp only [l131CollapsePeelStepCost, l131CollapseEmitStepCost, l131CollapseCost, l131CollapseInLen,
      unpackSurfMapCost, peelMapSideCost, peelMapScanCost, peelMapBuildCost,
      markCycleFlagsCost, traceSideScanCost, alignCycleBySideCost,
      collectKeptFlagsCost, copyPeeledTablesCost, rewirePeelT1Cost,
      extractCollCycleCost, emitCollapsedMapCost, emitCellCost, emitSliceCost,
      filterEmitExtCellsCost]
    wr_omega
  sep_step -- return v
  all_goals (dsimp only [M, F, cLen, vsLen, esLen, rLen, sp, remOut, R_coll] at *; wr_omega)

/-! ## Section 5: Self-Contained Deterministic Module `l131CollapseMod` -/

@[expose] public section

/-- Self-contained deterministic Word-RAM module for the working-disk collapse, with namespaced
internal procedures `"c1c.*"` and entry `"l131Collapse"`. Reuses `Nest.traceRelaxFlag`,
`Nest.traceSideScan`, `Wall.peelMapScan`, `Wall.peelMapBuild`, `Wall.peelMapSide`,
`Wall.emitSlice`, and `Wall.emitCell`. -/
def l131CollapseMod : Module String :=
  ⟨[("c1c.traceRelaxFlag", fun _ => traceRelaxFlag),
    ("c1c.traceSideScan", fun idx => traceSideScan (idx "c1c.traceRelaxFlag")),
    ("c1c.markCycleFlags", fun _ => markCycleFlags),
    ("c1c.alignCycleBySide", fun _ => alignCycleBySideAlgo),
    ("c1c.collectKeptFlags", fun _ => collectKeptFlags),
    ("c1c.copyPeeledTables", fun _ => copyPeeledTables),
    ("c1c.rewirePeelT1", fun _ => rewirePeelT1),
    ("c1c.peelMapScan", fun idx => peelMapScan
      (idx "c1c.markCycleFlags") (idx "c1c.traceSideScan") (idx "c1c.alignCycleBySide")),
    ("c1c.peelMapBuild", fun idx => peelMapBuild
      (idx "c1c.collectKeptFlags") (idx "c1c.copyPeeledTables") (idx "c1c.rewirePeelT1")),
    ("c1c.peelMapSide", fun idx => peelMapSide (idx "c1c.peelMapScan") (idx "c1c.peelMapBuild")),
    ("c1c.emitSlice", fun _ => emitSlice),
    ("c1c.emitCell", fun idx => emitCell (idx "c1c.emitSlice")),
    ("c1c.unpackSurfMap", fun _ => unpackSurfMap),
    ("c1c.extractCollCycle", fun _ => extractCollCycle),
    ("c1c.emitCollapsedMap", fun _ => emitCollapsedMap),
    ("c1c.copyRawToFree", fun _ => copyRawToFree),
    ("c1c.filterEmitExtCells", fun idx => filterEmitExtCells (idx "c1c.copyRawToFree")),
    ("c1c.peelStep", fun idx => l131CollapsePeelStep
      (idx "c1c.unpackSurfMap") (idx "c1c.peelMapSide")),
    ("c1c.emitStep", fun idx => l131CollapseEmitStep
      (idx "c1c.extractCollCycle") (idx "c1c.emitCollapsedMap")
      (idx "c1c.emitCell") (idx "c1c.filterEmitExtCells")),
    ("l131Collapse", fun idx => l131CollapseMain (idx "c1c.peelStep") (idx "c1c.emitStep"))]⟩

end

public theorem l131CollapseMod_noRand : l131CollapseMod.NoRand :=
  Module.noRand_of_check fun _ => rfl

public theorem l131CollapseMod_names_nodup : l131CollapseMod.names.Nodup := by
  fast_names_nodup

/-- **Main module correctness theorem:** whenever `l131CollapseMod` is placed in a program `p`,
entry `"l131Collapse"` meets `l131CollapseSpec w` for every word size `w : ℕ`. -/
public theorem l131CollapseMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : l131CollapseMod.Placed p idx) :
    Meets w p (idx "l131Collapse") (l131CollapseSpec w) := by
  refine l131CollapseMain_meets (hpl.get (n := "l131Collapse") (by simp [l131CollapseMod]; rfl)) ?_ ?_
  · intro hw2
    have hw1 : 1 < 2 ^ w := by wr_omega
    refine l131CollapsePeelStep_meets (hpl.get (n := "c1c.peelStep") (by simp [l131CollapseMod]; rfl))
      (unpackSurfMap_meets hw1 (hpl.get (n := "c1c.unpackSurfMap") (by simp [l131CollapseMod]; rfl))) ?_
    refine peelMapSide_meets (hpl.get (n := "c1c.peelMapSide") (by simp [l131CollapseMod]; rfl)) ?_ ?_
    · refine peelMapScan_meets (hpl.get (n := "c1c.peelMapScan") (by simp [l131CollapseMod]; rfl))
        (markCycleFlags_meets hw2 (hpl.get (n := "c1c.markCycleFlags") (by simp [l131CollapseMod]; rfl)))
        (traceSideScan_meets hw1 (hpl.get (n := "c1c.traceSideScan") (by simp [l131CollapseMod]; rfl))
          (traceRelaxFlag_meets hw1 (hpl.get (n := "c1c.traceRelaxFlag") (by simp [l131CollapseMod]; rfl))))
        (alignCycleBySide_meets hw2 (hpl.get (n := "c1c.alignCycleBySide") (by simp [l131CollapseMod]; rfl)))
    · refine peelMapBuild_meets hw2 (hpl.get (n := "c1c.peelMapBuild") (by simp [l131CollapseMod]; rfl))
        (collectKeptFlags_meets hw2 (hpl.get (n := "c1c.collectKeptFlags") (by simp [l131CollapseMod]; rfl)))
        (copyPeeledTables_meets hw1 (hpl.get (n := "c1c.copyPeeledTables") (by simp [l131CollapseMod]; rfl)))
        (rewirePeelT1_meets hw1 (hpl.get (n := "c1c.rewirePeelT1") (by simp [l131CollapseMod]; rfl)))
  · intro hw2
    have hw1 : 1 < 2 ^ w := by wr_omega
    refine l131CollapseEmitStep_meets (hpl.get (n := "c1c.emitStep") (by simp [l131CollapseMod]; rfl))
      (extractCollCycle_meets hw1 (hpl.get (n := "c1c.extractCollCycle") (by simp [l131CollapseMod]; rfl)))
      (emitCollapsedMap_meets hw1 (hpl.get (n := "c1c.emitCollapsedMap") (by simp [l131CollapseMod]; rfl)))
      (emitCell_meets hw1 (hpl.get (n := "c1c.emitCell") (by simp [l131CollapseMod]; rfl))
        (emitSlice_meets hw1 (hpl.get (n := "c1c.emitSlice") (by simp [l131CollapseMod]; rfl))))
      (filterEmitExtCells_meets hw1 (hpl.get (n := "c1c.filterEmitExtCells") (by simp [l131CollapseMod]; rfl))
        (copyRawToFree_meets hw1 (hpl.get (n := "c1c.copyRawToFree") (by simp [l131CollapseMod]; rfl))))

end MinorDecomp.Wall
