module

public import MinorDecomp.Nest.L107ChildPeelAlgo
import MinorDecomp.Nest.L107ChildPeelStep1
import WordRAM.Sep.Tactic
import WordRAM.Sep.Bridge
import MinorDecomp.Wram.FastArithHook

/-!
# Two-Cut Sphere Peeling Phases (`L107ChildPeelAlgoTwo`)

Implements and verifies Phases 1 and 2 (`l107PeelTwoP1`, `l107PeelTwoP2`) of the 2-cut sphere peel
for `m > 0`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wall

/-! ### 2b. Two-cut peeling split into Phase 1 + Phase 2 for fast verification -/

@[expose] public section

/-- Phase 1 of 2-cut peeling: peel `B.M` along `Γ_{m-1}` toward `B.fOut`, compute `fm` (stored
in `res[0]`), and lift `Γ_top` through `otn1` into `liftTop`. Returns `M₁.F`. -/
wram_def l107PeelTwoP1 (peelP liftP : ℕ)
    (t0, t1, t2, lb, F, topCyc, topLen, fOut, mCyc, mLen,
     side1, otn1, t01, t11, t21, lab1, liftTop, res, scr1) {
  onC1 := scr1
  cycA1 := onC1 + F
  kept1 := cycA1 + mLen
  F1 := peelP(t0, t1, t2, lb, F, mCyc, mLen, fOut,
    onC1, side1, cycA1, kept1, otn1, t01, t11, t21, lab1)
  c1 := mem[cycA1]
  c12 := mem[t2 + c1]
  fm := mem[otn1 + c12]
  mem[res] := fm
  tmp := liftP(topCyc, topLen, otn1, liftTop)
  return F1
}

def l107PeelTwoP1Cost (F topLen mLen : ℕ) : ℕ :=
  peelMapSideCost F mLen + l107LiftCycleCost topLen + 2 * F + 100

def l107PeelTwoP1Spec (w : ℕ) : Spec L107PeelInput where
  pre := fun s args =>
    let F := s.B.M.F
    let topCyc := s.B.Γ (BandSphere.top s.n)
    let mW := s.mCycWords
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pTop : ℕ) (pMCyc : ℕ)
      (pSide1 : ℕ) (pOtn1 : ℕ) (pT01 : ℕ) (pT11 : ℕ) (pT21 : ℕ) (pLab1 : ℕ)
      (pLift : ℕ) (pRes : ℕ) (pScr1 : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, F, pTop, topCyc.length, s.B.fOut.1, pMCyc, mW.length,
               pSide1, pOtn1, pT01, pT11, pT21, pLab1, pLift, pRes, pScr1] ∧
        s.m ≠ 0 ∧ 2 < 2 ^ w ∧
        pT0 + F < 2 ^ w ∧ pT1 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧ pLab + F < 2 ^ w ∧
        pTop + topCyc.length < 2 ^ w ∧ pMCyc + mW.length < 2 ^ w ∧
        pSide1 + (F + F) < 2 ^ w ∧ pOtn1 + F < 2 ^ w ∧
        pT01 + F < 2 ^ w ∧ pT11 + F < 2 ^ w ∧ pT21 + F < 2 ^ w ∧ pLab1 + F < 2 ^ w ∧
        pLift + topCyc.length < 2 ^ w ∧ pRes + 3 < 2 ^ w ∧
        pScr1 + (2 * F + mW.length) < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table s.B.M.toMap) * Assn.list pT1 (mapT1Table s.B.M.toMap) *
      Assn.list pT2 (mapT2Table s.B.M.toMap) * Assn.list pLab (nodeMapLabEnc s.B.M) *
      Assn.list pTop (topCyc.map Fin.val) * Assn.list pMCyc mW *
      Assn.free pSide1 (F + F) * Assn.free pOtn1 F *
      Assn.free pT01 F * Assn.free pT11 F * Assn.free pT21 F * Assn.free pLab1 F *
      Assn.free pLift topCyc.length * Assn.free pRes 3 * Assn.free pScr1 (2 * F + mW.length)
  post := fun s args ret =>
    let F := s.B.M.F
    let topCyc := s.B.Γ (BandSphere.top s.n)
    let mW := s.mCycWords
    let hm1 := s.hm1
    let M1 := s.B.l107Peel1Map s.m hm1
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pTop : ℕ) (pMCyc : ℕ)
      (pSide1 : ℕ) (pOtn1 : ℕ) (pT01 : ℕ) (pT11 : ℕ) (pT21 : ℕ) (pLab1 : ℕ)
      (pLift : ℕ) (pRes : ℕ) (pScr1 : ℕ) (side1 : List ℕ) (otn1 : List ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, F, pTop, topCyc.length, s.B.fOut.1, pMCyc, mW.length,
               pSide1, pOtn1, pT01, pT11, pT21, pLab1, pLift, pRes, pScr1] ∧
        ret = M1.F ∧ side1.length = F ∧
        (∀ z : Fin F, side1.getD z.1 0 = 1 ↔ s.B.outM s.m z) ∧
        (∀ z < F, side1.getD z 0 = 0 ∨ side1.getD z 0 = 1) ∧
        otn1.length = F ∧
        (∀ u ∈ otn1, u < M1.F) ∧
        (∀ z : Fin F, z ∈ s.B.l107Peel1Kept s.m hm1 →
          otn1.getD z.1 0 = (BandSphere.l107IdxFin (s.B.l107Peel1Kept s.m hm1) z
            (s.B.l107Peel1Kept_pos s.m hm1)).1)⌝ *
      Assn.list pT0 (mapT0Table s.B.M.toMap) * Assn.list pT1 (mapT1Table s.B.M.toMap) *
      Assn.list pT2 (mapT2Table s.B.M.toMap) * Assn.list pLab (nodeMapLabEnc s.B.M) *
      Assn.list pTop (topCyc.map Fin.val) * Assn.list pMCyc mW *
      Assn.list pSide1 side1 * Assn.block (pSide1 + F) F * Assn.list pOtn1 otn1 *
      Assn.list pT01 (mapT0Table M1.toMap) * Assn.free (pT01 + M1.F) (F - M1.F) *
      Assn.list pT11 (mapT1Table M1.toMap) * Assn.free (pT11 + M1.F) (F - M1.F) *
      Assn.list pT21 (mapT2Table M1.toMap) * Assn.free (pT21 + M1.F) (F - M1.F) *
      Assn.list pLab1 (nodeMapLabEnc M1) * Assn.free (pLab1 + M1.F) (F - M1.F) *
      Assn.list pLift ((s.B.l107Peel1Top s.m hm1).map Fin.val) *
      Assn.list pRes [(s.B.l107Peel1Bdry s.m hm1).1, 0, 0] *
      Assn.block pScr1 (2 * F + mW.length)

end

private lemma l107_free_split_p1 (p F mLen : ℕ) :
    Assn.free p (2 * F + mLen) =
      Assn.free p F * Assn.free (p + F) mLen * Assn.free (p + F + mLen) F := by
  have h1 : 2 * F + mLen = F + (mLen + F) := by wr_omega
  rw [h1, l107_free_split p F, l107_free_split (p + F) mLen]
  simp only [mul_assoc]

private lemma l107Peel1Top_map_val {G : Graph} {n : ℕ} (B : BandSphere G n) (m : ℕ)
    (hm1 : m - 1 < 3 * n + 2) :
    (B.l107Peel1Top m hm1).map Fin.val =
      (B.Γ (BandSphere.top n)).map fun c =>
        (BandSphere.l107IdxFin (B.l107Peel1Kept m hm1) c (B.l107Peel1Kept_pos m hm1)).1 := by
  let f : Fin B.M.F → Fin (B.l107Peel1Kept m hm1).length :=
    fun c => BandSphere.l107IdxFin (B.l107Peel1Kept m hm1) c (B.l107Peel1Kept_pos m hm1)
  change ((B.Γ (BandSphere.top n)).map f).map Fin.val = (B.Γ (BandSphere.top n)).map (Fin.val ∘ f)
  exact List.map_map

public theorem l107PeelTwoP1_meets {w : ℕ} {p : Program} {f peelP liftP : ℕ}
    (hp : p.procs[f]? = some (l107PeelTwoP1 peelP liftP))
    (hPeel : Meets w p peelP ((peelMapSideLabNSpec w).withCost fun s _ => peelMapSideCost s.M.F s.C.length))
    (hLift : Meets w p liftP ((l107LiftCycleSpec w).withCost fun x _ => l107LiftCycleCost x.1.length)) :
    Meets w p f ((l107PeelTwoP1Spec w).withCost fun s _ =>
      l107PeelTwoP1Cost s.B.M.F (s.B.Γ (BandSphere.top s.n)).length s.mCycWords.length) := by
  sep_enter s with hm0 hw2 hpT0 hpT1 hpT2 hpLab hpTop hpMCyc hpS1 hpO1 hpT01 hpT11 hpT21 hpLab1 hpLift hpRes hpScr1
  rcases s with ⟨G, n, B, m, hm⟩
  let hm1 : m - 1 < 3 * n + 2 := L107PeelInput.hm1 ⟨G, n, B, m, hm⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  let F := B.M.F
  let topCyc := B.Γ (BandSphere.top n)
  let mCyc := B.Γ ⟨m - 1, hm1⟩
  have hmW_eq : L107PeelInput.mCycWords ⟨G, n, B, m, hm⟩ = mCyc.map Fin.val := by
    simp [L107PeelInput.mCycWords, hm0, mCyc]
  have hmW_len' : (L107PeelInput.mCycWords ⟨G, n, B, m, hm⟩).length = mCyc.length := by
    rw [hmW_eq, List.length_map]
  rw [hmW_len'] at hpMCyc hpScr1
  rw [hmW_eq]
  have hmW_len : (mCyc.map Fin.val).length = mCyc.length := List.length_map _
  rw [hmW_len]
  dsimp only [l107PeelTwoP1Cost] at *
  sep_apply (l107_free_split_p1 pScr1 F mCyc.length)
  sep_step; sep_step; sep_step
  subst cycA1 kept1
  sep_apply (l107_free_to_tank pSide1 (F + F))
  have hM_v : B.M.IsValid := B.valid
  have hM_s : B.M.eulerChar = 2 := B.sphere
  have hm_c : B.M.toMap.IsCycle mCyc := B.Γ_cyc ⟨m - 1, hm1⟩
  sep_step from (⟨B.M, mCyc, B.fOut, 0⟩ : PeelMapInput)
  have hsideL : side.length = F := by assumption
  have hside_iff : ∀ z : Fin F, side.getD z.1 0 = 1 ↔ B.M.toMap.SameFaceSide mCyc B.fOut z := by assumption
  have hsideB : ∀ z < F, side.getD z 0 = 0 ∨ side.getD z 0 = 1 := by assumption
  try subst F1
  sep_apply (l107_tank_zero (pSide1 + (F + F)))
  have ht2_len : (mapT2Table B.M.toMap).length = F := mapT2Table_length B.M.toMap
  have hkept1_eq : keptFlagsBySide B.M.toMap side = B.l107Peel1Kept m hm1 := by
    unfold BandSphere.l107Peel1Kept BandSphere.l107Peel1Side
    exact keptFlagsBySide_congr B.M.toMap (fun z => (hside_iff z).trans (l107ChildSideMask_getD _ _ _ z).symm)
  have hM1_eq : concretePeelMap B.M (B.M.toMap.alignCycleToSide mCyc B.fOut) (keptFlagsBySide B.M.toMap side) =
      B.l107Peel1Map m hm1 := by
    simp only [BandSphere.l107Peel1Map, BandSphere.l107Peel1Align, hkept1_eq, mCyc]
  wr_set M1 := B.l107Peel1Map m hm1
  have hF1_le : M1.F ≤ F := keptFlagsBySide_length_le B.M.toMap (B.l107Peel1Side m hm1)
  rw [hM1_eq] at *
  let C1' := B.M.toMap.alignCycleToSide mCyc B.fOut
  have hC1'_pos : 0 < C1'.length := by
    dsimp only [C1']; rw [Map.alignCycleToSide_length]; exact hm_c.1
  let c1_0 := C1'[0]'hC1'_pos
  have hc1_g : (C1'.map Fin.val)[0]'(by simp [hC1'_pos]) = c1_0.1 := by simp [c1_0]
  have ht2_c1 : (mapT2Table B.M.toMap)[c1_0.1]'(by rw [mapT2Table_length]; exact c1_0.2) = (B.M.t2 c1_0).1 := by
    simp [mapT2Table]
  have hotn1L' : (oldToNewTable B.M.toMap side).length = F := oldToNewPrefix_length B.M.toMap side F
  let otn1 := oldToNewTable B.M.toMap side
  have hotn1L : otn1.length = F := hotn1L'
  have hotn1_eq := oldToNewTable_getD_eq B.M.toMap side
  have hc12_mem : B.M.t2 c1_0 ∈ keptFlagsBySide B.M.toMap side := by
    have hcs := B.M.toMap.alignCycleToSide_on_side B.valid.1 B.sphere hm_c B.fOut c1_0 (List.getElem_mem hC1'_pos)
    have hsf := (B.M.toMap.alignCycleToSide_sameFaceSide_iff mCyc B.fOut _ _).mp hcs
    exact ((keptFlagsBySide_spec mCyc B.fOut side hside_iff).2 _).mpr (Or.inr (by rw [B.valid.1.t2_t2]; exact hsf))
  have hfm_eq : otn1[(B.M.t2 c1_0).1]'(by rw [hotn1L]; exact (B.M.t2 c1_0).2) =
      (B.l107Peel1Bdry m hm1).1 := by
    rw [← List.getD_eq_getElem _ _ (by rw [hotn1L]; exact (B.M.t2 c1_0).2), hotn1_eq _ hc12_mem]
    simp only [BandSphere.l107Peel1Bdry, BandSphere.l107Peel1Align, hkept1_eq]
    exact (BandSphere.l107IdxFin_val_of_mem (B.l107Peel1Kept_pos m hm1) (hkept1_eq ▸ hc12_mem)).symm
  have hc1_val_lt : c1_0.1 < F := c1_0.2
  have hc12_val_lt : (B.M.t2 c1_0).1 < F := (B.M.t2 c1_0).2
  have hc1_len : 0 < (C1'.map Fin.val).length := by simp [hC1'_pos]
  sep_step; (try subst c1); rw [hc1_g]
  sep_step; (try subst c12); rw [ht2_c1]
  sep_step; (try subst fm); rw [hfm_eq]
  sep_step
  have hres3 : (List.replicate 3 0).set 0 (B.l107Peel1Bdry m hm1).1 =
      [(B.l107Peel1Bdry m hm1).1, 0, 0] := rfl
  rw [hres3]
  have htop_mem1 : ∀ c ∈ topCyc, c ∈ keptFlagsBySide B.M.toMap side := fun c hc => by
    have hout_c : B.M.SameFaceSide mCyc c B.fOut :=
      B.trace_out' (i := ⟨m - 1, hm1⟩) (j := BandSphere.top n) (by change m - 1 < 3 * n + 1; wr_omega) hc
    exact ((keptFlagsBySide_spec mCyc B.fOut side hside_iff).2 c).mpr (Or.inl hout_c.symm)
  have htop_lt : ∀ x ∈ topCyc.map Fin.val, x < otn1.length := by
    intro x hx; rcases List.mem_map.mp hx with ⟨c, _, rfl⟩; rw [hotn1L]; exact c.2
  have htop_len : (topCyc.map Fin.val).length = topCyc.length := List.length_map _
  have hpTop_m : pTop + (topCyc.map Fin.val).length < 2 ^ w := by rw [htop_len]; exact hpTop
  have hpLift_m : pLift + (topCyc.map Fin.val).length < 2 ^ w := by rw [htop_len]; exact hpLift
  rw [← htop_len]
  sep_step from (topCyc.map Fin.val, otn1)
  have hlift_eq : (topCyc.map Fin.val).map (fun x => otn1.getD x 0) = (B.l107Peel1Top m hm1).map Fin.val := by
    rw [l107Peel1Top_map_val, List.map_map]
    apply List.map_congr_left
    intro c hc
    simp only [Function.comp_apply]
    rw [hotn1_eq c (htop_mem1 c hc), hkept1_eq]
    exact (BandSphere.l107IdxFin_val_of_mem (B.l107Peel1Kept_pos m hm1) (hkept1_eq ▸ htop_mem1 c hc)).symm
  rw [hlift_eq, htop_len]
  have hblk_scr1 :
      Assn.list pScr1 (cycleMarkArray B.M.toMap mCyc) *
      Assn.list (pScr1 + F) (C1'.map Fin.val) *
      Assn.list (pScr1 + F + mCyc.length) ((keptFlagsBySide B.M.toMap side).map Fin.val) *
      Assn.free (pScr1 + F + mCyc.length + M1.F) (F - M1.F)
      ≤ Assn.block pScr1 (2 * F + mCyc.length) := by
    have hlen_k1 : ((keptFlagsBySide B.M.toMap side).map Fin.val).length = M1.F := by
      simp [M1, BandSphere.l107Peel1Map, concretePeelMap, hkept1_eq]
    calc _ ≤ Assn.block pScr1 F * Assn.block (pScr1 + F) mCyc.length *
          Assn.block (pScr1 + F + mCyc.length) M1.F *
          Assn.block (pScr1 + F + mCyc.length + M1.F) (F - M1.F) := by
          gcongr
          · exact Assn.list_le_block (cycleMarkArray_spec B.valid.1 mCyc).1
          · exact Assn.list_le_block (by simp [C1', Map.alignCycleToSide_length])
          · exact Assn.list_le_block hlen_k1
          · exact Assn.free_le_block _ _
      _ = Assn.block pScr1 (2 * F + mCyc.length) := by
          rw [mul_assoc (Assn.block pScr1 F * _), l107_block_merge, l107_block_merge,
              show M1.F + (F - M1.F) = F by wr_omega,
              show pScr1 + F + mCyc.length = pScr1 + (F + mCyc.length) by wr_omega,
              l107_block_merge]
          congr 1; wr_omega
  sep_apply hblk_scr1
  sep_run
  · intro z; rw [hside_iff z]
    exact ⟨fun h => B.outM_of hm_pos hm1 (Relation.EqvGen.symm _ _ h),
           fun h => Relation.EqvGen.symm _ _ (h hm1 hm_pos)⟩
  · intro u hu
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
    rw [← List.getD_eq_getElem _ 0 hidx]
    have hlt := oldToNewTable_lt (side := side) (hkept1_eq ▸ B.l107Peel1Kept_pos m hm1) idx
    rw [hkept1_eq] at hlt
    exact hlt
  · intro z hz
    rw [hotn1_eq z (hkept1_eq.symm ▸ hz), hkept1_eq]
    exact (BandSphere.l107IdxFin_val_of_mem (B.l107Peel1Kept_pos m hm1) hz).symm

@[expose] public section

/-- Phase 2 of 2-cut peeling: peel `M₁` along `liftTop` toward `fm` (`res[0]`), scan `inTop` on
`B.M`, copy `outM`/`inTop`, compose `otn`, and write `[M_c.F, outerF, centerF]` to `res`. -/
wram_def l107PeelTwoP2 (peelP markP scanP compP : ℕ)
    (t0, t1, t2, F, topCyc, topLen, fOpen,
     t01, t11, t21, lab1, F1, liftTop, side1, otn1,
     outM, inTop, otn, nt0, nt1, nt2, nlab, res, scr2) {
  fm := mem[res]
  onC2 := scr2
  side2 := onC2 + F
  cycA2 := side2 + F + F
  kept2 := cycA2 + topLen
  otn2 := kept2 + F
  onCT := otn2 + F
  sideT := onCT + F
  Fc := peelP(t01, t11, t21, lab1, F1, liftTop, topLen, fm,
    onC2, side2, cycA2, kept2, otn2, nt0, nt1, nt2, nlab)
  tmp := markP(t0, t2, topCyc, topLen, onCT)
  tmp := scanP(t0, t1, t2, onCT, F, fOpen, sideT)
  tmp := compP(F, side1, sideT, otn1, otn2, outM, inTop, otn)
  c2 := mem[cycA2]
  c22 := mem[t21 + c2]
  outF := mem[otn2 + c22]
  ctrF := mem[otn2 + fm]
  mem[res] := Fc
  mem[res + 1] := outF
  mem[res + 2] := ctrF
  return 0
}

def l107PeelTwoP2Cost (F topLen : ℕ) : ℕ :=
  peelMapSideCost F topLen + markCycleFlagsCost topLen + traceSideScanCost F +
  l107CopyComposeCost F + 4 * F + 160

structure L107PeelP2Input where
  base : L107PeelInput
  hm0 : base.m ≠ 0
  side1 : List ℕ
  otn1 : List ℕ

def l107PeelTwoP2Spec (w : ℕ) : Spec L107PeelP2Input where
  pre := fun x args =>
    let s := x.base
    let hm1 := s.hm1
    let F := s.B.M.F
    let topCyc := s.B.Γ (BandSphere.top s.n)
    let M1 := s.B.l107Peel1Map s.m hm1
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pTop : ℕ)
      (pT01 : ℕ) (pT11 : ℕ) (pT21 : ℕ) (pLab1 : ℕ) (pLift : ℕ) (pSide1 : ℕ) (pOtn1 : ℕ)
      (pOutM : ℕ) (pInTop : ℕ) (pOTN : ℕ)
      (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ) (pRes : ℕ) (pScr2 : ℕ),
      ⌜args = [pT0, pT1, pT2, F, pTop, topCyc.length, s.B.fOpen.1,
               pT01, pT11, pT21, pLab1, M1.F, pLift, pSide1, pOtn1,
               pOutM, pInTop, pOTN, pNT0, pNT1, pNT2, pNLab, pRes, pScr2] ∧
        2 < 2 ^ w ∧
        x.side1.length = F ∧
        (∀ z : Fin F, x.side1.getD z.1 0 = 1 ↔ s.B.outM s.m z) ∧
        (∀ z < F, x.side1.getD z 0 = 0 ∨ x.side1.getD z 0 = 1) ∧
        x.otn1.length = F ∧
        (∀ u ∈ x.otn1, u < M1.F) ∧
        (∀ z : Fin F, z ∈ s.B.l107Peel1Kept s.m hm1 →
          x.otn1.getD z.1 0 = (BandSphere.l107IdxFin (s.B.l107Peel1Kept s.m hm1) z
            (s.B.l107Peel1Kept_pos s.m hm1)).1) ∧
        pT0 + F < 2 ^ w ∧ pT1 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧ pTop + topCyc.length < 2 ^ w ∧
        pT01 + F < 2 ^ w ∧ pT11 + F < 2 ^ w ∧ pT21 + F < 2 ^ w ∧ pLab1 + F < 2 ^ w ∧
        pLift + topCyc.length < 2 ^ w ∧ pSide1 + F < 2 ^ w ∧ pOtn1 + F < 2 ^ w ∧
        pOutM + F < 2 ^ w ∧ pInTop + F < 2 ^ w ∧ pOTN + F < 2 ^ w ∧
        pNT0 + F < 2 ^ w ∧ pNT1 + F < 2 ^ w ∧ pNT2 + F < 2 ^ w ∧ pNLab + F < 2 ^ w ∧
        pRes + 3 < 2 ^ w ∧ pScr2 + (8 * F + topCyc.length) < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table s.B.M.toMap) * Assn.list pT1 (mapT1Table s.B.M.toMap) *
      Assn.list pT2 (mapT2Table s.B.M.toMap) * Assn.list pTop (topCyc.map Fin.val) *
      Assn.list pT01 (mapT0Table M1.toMap) * Assn.list pT11 (mapT1Table M1.toMap) *
      Assn.list pT21 (mapT2Table M1.toMap) * Assn.list pLab1 (nodeMapLabEnc M1) *
      Assn.list pLift ((s.B.l107Peel1Top s.m hm1).map Fin.val) *
      Assn.list pSide1 x.side1 * Assn.list pOtn1 x.otn1 *
      Assn.free pOutM F * Assn.free pInTop F * Assn.free pOTN F *
      Assn.free pNT0 F * Assn.free pNT1 F * Assn.free pNT2 F * Assn.free pNLab F *
      Assn.list pRes [(s.B.l107Peel1Bdry s.m hm1).1, 0, 0] *
      Assn.free pScr2 (8 * F + topCyc.length)
  post := fun x args ret =>
    let s := x.base
    let hm1 := s.hm1
    let F := s.B.M.F
    let topCyc := s.B.Γ (BandSphere.top s.n)
    let M1 := s.B.l107Peel1Map s.m hm1
    let M_c := s.B.l107PeelMap s.m s.hm
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pTop : ℕ)
      (pT01 : ℕ) (pT11 : ℕ) (pT21 : ℕ) (pLab1 : ℕ) (pLift : ℕ) (pSide1 : ℕ) (pOtn1 : ℕ)
      (pOutM : ℕ) (pInTop : ℕ) (pOTN : ℕ)
      (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ) (pRes : ℕ) (pScr2 : ℕ)
      (inTop : List ℕ) (otn : List ℕ),
      ⌜args = [pT0, pT1, pT2, F, pTop, topCyc.length, s.B.fOpen.1,
               pT01, pT11, pT21, pLab1, M1.F, pLift, pSide1, pOtn1,
               pOutM, pInTop, pOTN, pNT0, pNT1, pNT2, pNLab, pRes, pScr2] ∧
        ret = 0 ∧
        inTop.length = F ∧ (∀ z : Fin F, inTop.getD z.1 0 = 1 ↔ s.B.inTop z) ∧
        (∀ z < F, inTop.getD z 0 = 0 ∨ inTop.getD z 0 = 1) ∧
        L107PeelOtnValid s otn⌝ *
      Assn.list pT0 (mapT0Table s.B.M.toMap) * Assn.list pT1 (mapT1Table s.B.M.toMap) *
      Assn.list pT2 (mapT2Table s.B.M.toMap) * Assn.list pTop (topCyc.map Fin.val) *
      Assn.list pT01 (mapT0Table M1.toMap) * Assn.list pT11 (mapT1Table M1.toMap) *
      Assn.list pT21 (mapT2Table M1.toMap) * Assn.list pLab1 (nodeMapLabEnc M1) *
      Assn.list pLift ((s.B.l107Peel1Top s.m hm1).map Fin.val) *
      Assn.list pSide1 x.side1 * Assn.list pOtn1 x.otn1 *
      Assn.list pOutM x.side1 * Assn.list pInTop inTop * Assn.list pOTN otn *
      Assn.list pNT0 (mapT0Table M_c.toMap) * Assn.free (pNT0 + M_c.F) (F - M_c.F) *
      Assn.list pNT1 (mapT1Table M_c.toMap) * Assn.free (pNT1 + M_c.F) (F - M_c.F) *
      Assn.list pNT2 (mapT2Table M_c.toMap) * Assn.free (pNT2 + M_c.F) (F - M_c.F) *
      Assn.list pNLab (nodeMapLabEnc M_c) * Assn.free (pNLab + M_c.F) (F - M_c.F) *
      Assn.list pRes [M_c.F, (s.B.l107PeelOuterF s.m s.hm).1, (s.B.l107PeelCenterF s.m s.hm).1] *
      Assn.block pScr2 (8 * F + topCyc.length)

end

private lemma l107_free_split_p2 (p F topLen : ℕ) :
    Assn.free p (8 * F + topLen) =
      Assn.free p F * Assn.free (p + F) (F + F) * Assn.free (p + F + F + F) topLen *
      Assn.free (p + F + F + F + topLen) F * Assn.free (p + F + F + F + topLen + F) F *
      Assn.free (p + F + F + F + topLen + F + F) F *
      Assn.free (p + F + F + F + topLen + F + F + F) (F + F) := by
  have h1 : 8 * F + topLen = F + ((F + F) + (topLen + (F + (F + (F + (F + F)))))) := by wr_omega
  rw [h1, l107_free_split p F, l107_free_split (p + F) (F + F),
      l107_free_split (p + F + (F + F)) topLen,
      l107_free_split (p + F + (F + F) + topLen) F,
      l107_free_split (p + F + (F + F) + topLen + F) F,
      l107_free_split (p + F + (F + F) + topLen + F + F) F]
  simp only [← Nat.add_assoc, mul_assoc]

private lemma l107_p2_blk_F {F F1 : ℕ} (hF1 : F1 ≤ F) (a : ℕ) (L : List ℕ) (hL : L.length = F1) :
    Assn.list a L * Assn.free (a + F1) (F - F1) ≤ Assn.block a F := by
  calc _ ≤ Assn.block a F1 * Assn.block (a + F1) (F - F1) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block hL) (Assn.free_le_block _ _)
    _ = Assn.block a F := by rw [l107_block_merge, show F1 + (F - F1) = F by wr_omega]

private lemma l107_p2_blk_Mc {F F1 Fc : ℕ} (hF1 : F1 ≤ F) (hFc : Fc ≤ F1) (a : ℕ) (L : List ℕ)
    (hL : L.length = Fc) :
    Assn.list a L * Assn.free (a + Fc) (F1 - Fc) * Assn.free (a + F1) (F - F1) ≤
    Assn.block a F := by
  calc _ ≤ Assn.block a Fc * Assn.block (a + Fc) (F1 - Fc) * Assn.block (a + F1) (F - F1) := by
        gcongr
        · exact Assn.list_le_block hL
        · exact Assn.free_le_block _ _
        · exact Assn.free_le_block _ _
    _ = Assn.block a F := by
        rw [l107_block_merge, show Fc + (F1 - Fc) = F1 by wr_omega,
            l107_block_merge, show F1 + (F - F1) = F by wr_omega]

private lemma l107_p2_blk_2F {F F1 : ℕ} (hF1 : F1 ≤ F) (a : ℕ) (L : List ℕ) (hL : L.length = F1) :
    Assn.list a L * Assn.block (a + F1) F1 *
      Assn.free (a + (F1 + F1)) (F + F - (F1 + F1)) ≤ Assn.block a (F + F) := by
  calc _ ≤ Assn.block a F1 * Assn.block (a + F1) F1 *
        Assn.block (a + (F1 + F1)) (F + F - (F1 + F1)) := by
        gcongr
        · exact Assn.list_le_block hL
        · exact Assn.free_le_block _ _
    _ = Assn.block a (F + F) := by
        rw [l107_block_merge, l107_block_merge, show F1 + F1 + (F + F - (F1 + F1)) = F + F by wr_omega]

private lemma l107_p2_blk_merge_8 (pScr2 F topLen : ℕ) :
    Assn.block pScr2 F * Assn.block (pScr2 + F) (F + F) *
    Assn.block (pScr2 + F + F + F) topLen *
    Assn.block (pScr2 + F + F + F + topLen) F *
    Assn.block (pScr2 + F + F + F + topLen + F) F *
    Assn.block (pScr2 + F + F + F + topLen + F + F) F *
    Assn.block (pScr2 + F + F + F + topLen + F + F + F) F *
    Assn.block (pScr2 + F + F + F + topLen + F + F + F + F) F =
    Assn.block pScr2 (8 * F + topLen) := by
  rw [l107_block_merge,
      show pScr2 + F + F + F = pScr2 + (F + (F + F)) by wr_omega, l107_block_merge,
      show pScr2 + (F + (F + F)) + topLen = pScr2 + (F + (F + F) + topLen) by wr_omega, l107_block_merge,
      show pScr2 + (F + (F + F) + topLen) + F = pScr2 + (F + (F + F) + topLen + F) by wr_omega, l107_block_merge,
      show pScr2 + (F + (F + F) + topLen + F) + F = pScr2 + (F + (F + F) + topLen + F + F) by wr_omega, l107_block_merge,
      show pScr2 + (F + (F + F) + topLen + F + F) + F = pScr2 + (F + (F + F) + topLen + F + F + F) by wr_omega, l107_block_merge,
      show pScr2 + (F + (F + F) + topLen + F + F + F) + F = pScr2 + (F + (F + F) + topLen + F + F + F + F) by wr_omega, l107_block_merge]
  congr 1; wr_omega

private structure L107PeelP2CoreInput where
  M0 : NodeMap
  hM0_v : M0.IsValid
  M1 : NodeMap
  hM1_v : M1.IsValid
  hM1_s : M1.eulerChar = 2
  hF1 : M1.F ≤ M0.F
  topCyc : List (Fin M0.F)
  top1 : List (Fin M1.F)
  htop1_c : M1.toMap.IsCycle top1
  hlen : top1.length = topCyc.length
  fOpen : Fin M0.F
  fm : Fin M1.F
  side1 : List ℕ
  otn1 : List ℕ
  hs1L : side1.length = M0.F
  ho1L : otn1.length = M0.F
  ho1Lt : ∀ u ∈ otn1, u < M1.F
  pT0 : ℕ
  pT1 : ℕ
  pT2 : ℕ
  pTop : ℕ
  pT01 : ℕ
  pT11 : ℕ
  pT21 : ℕ
  pLab1 : ℕ
  pLift : ℕ
  pSide1 : ℕ
  pOtn1 : ℕ
  pOutM : ℕ
  pInTop : ℕ
  pOTN : ℕ
  pNT0 : ℕ
  pNT1 : ℕ
  pNT2 : ℕ
  pNLab : ℕ
  pRes : ℕ
  pScr2 : ℕ

private def l107PeelTwoP2CoreSpec (w : ℕ) : Spec L107PeelP2CoreInput where
  pre := fun y args =>
    let F := y.M0.F
    ⌜args = [y.pT0, y.pT1, y.pT2, F, y.pTop, y.topCyc.length, y.fOpen.1,
             y.pT01, y.pT11, y.pT21, y.pLab1, y.M1.F, y.pLift, y.pSide1, y.pOtn1,
             y.pOutM, y.pInTop, y.pOTN, y.pNT0, y.pNT1, y.pNT2, y.pNLab, y.pRes, y.pScr2] ∧
      2 < 2 ^ w ∧
      y.pT0 + F < 2 ^ w ∧ y.pT1 + F < 2 ^ w ∧ y.pT2 + F < 2 ^ w ∧
      y.pTop + y.topCyc.length < 2 ^ w ∧
      y.pT01 + F < 2 ^ w ∧ y.pT11 + F < 2 ^ w ∧ y.pT21 + F < 2 ^ w ∧ y.pLab1 + F < 2 ^ w ∧
      y.pLift + y.topCyc.length < 2 ^ w ∧ y.pSide1 + F < 2 ^ w ∧ y.pOtn1 + F < 2 ^ w ∧
      y.pOutM + F < 2 ^ w ∧ y.pInTop + F < 2 ^ w ∧ y.pOTN + F < 2 ^ w ∧
      y.pNT0 + F < 2 ^ w ∧ y.pNT1 + F < 2 ^ w ∧ y.pNT2 + F < 2 ^ w ∧ y.pNLab + F < 2 ^ w ∧
      y.pRes + 3 < 2 ^ w ∧ y.pScr2 + (8 * F + y.topCyc.length) < 2 ^ w⌝ *
    Assn.list y.pT0 (mapT0Table y.M0.toMap) * Assn.list y.pT1 (mapT1Table y.M0.toMap) *
    Assn.list y.pT2 (mapT2Table y.M0.toMap) * Assn.list y.pTop (y.topCyc.map Fin.val) *
    Assn.list y.pT01 (mapT0Table y.M1.toMap) * Assn.list y.pT11 (mapT1Table y.M1.toMap) *
    Assn.list y.pT21 (mapT2Table y.M1.toMap) * Assn.list y.pLab1 (nodeMapLabEnc y.M1) *
    Assn.list y.pLift (y.top1.map Fin.val) *
    Assn.list y.pSide1 y.side1 * Assn.list y.pOtn1 y.otn1 *
    Assn.free y.pOutM F * Assn.free y.pInTop F * Assn.free y.pOTN F *
    Assn.free y.pNT0 F * Assn.free y.pNT1 F * Assn.free y.pNT2 F * Assn.free y.pNLab F *
    Assn.list y.pRes [y.fm.1, 0, 0] *
    Assn.free y.pScr2 (8 * F + y.topCyc.length)
  post := fun y args ret =>
    let F := y.M0.F
    let C2' := y.M1.toMap.alignCycleToSide y.top1 y.fm
    ⨆ (Fc : ℕ) (outF : ℕ) (ctrF : ℕ) (t0c : List ℕ) (t1c : List ℕ) (t2c : List ℕ) (labc : List ℕ)
      (inTop : List ℕ) (otn : List ℕ),
      ⌜args = [y.pT0, y.pT1, y.pT2, F, y.pTop, y.topCyc.length, y.fOpen.1,
               y.pT01, y.pT11, y.pT21, y.pLab1, y.M1.F, y.pLift, y.pSide1, y.pOtn1,
               y.pOutM, y.pInTop, y.pOTN, y.pNT0, y.pNT1, y.pNT2, y.pNLab, y.pRes, y.pScr2] ∧
        ret = 0 ∧
        IsFaceSideArray F (mapT0Table y.M0.toMap) (mapT1Table y.M0.toMap) (mapT2Table y.M0.toMap)
          (cycleMarkArray y.M0.toMap y.topCyc) y.fOpen.1 inTop ∧
        ∃ side2 : List ℕ,
          let M_c := concretePeelMap y.M1 C2' (keptFlagsBySide y.M1.toMap side2)
          let otn2 := oldToNewTable y.M1.toMap side2
          let c2_0 := C2'[0]'(by dsimp only [C2']; rw [Map.alignCycleToSide_length]; exact y.htop1_c.1)
          side2.length = y.M1.F ∧
          (∀ z : Fin y.M1.F, side2.getD z.1 0 = 1 ↔ y.M1.toMap.SameFaceSide y.top1 y.fm z) ∧
          (∀ z < y.M1.F, side2.getD z 0 = 0 ∨ side2.getD z 0 = 1) ∧
          Fc = M_c.F ∧ outF = otn2.getD (y.M1.t2 c2_0).1 0 ∧ ctrF = otn2.getD y.fm.1 0 ∧
          t0c = mapT0Table M_c.toMap ∧ t1c = mapT1Table M_c.toMap ∧
          t2c = mapT2Table M_c.toMap ∧ labc = nodeMapLabEnc M_c ∧
          otn = y.otn1.map (fun u => otn2.getD u 0)⌝ *
      Assn.list y.pT0 (mapT0Table y.M0.toMap) * Assn.list y.pT1 (mapT1Table y.M0.toMap) *
      Assn.list y.pT2 (mapT2Table y.M0.toMap) * Assn.list y.pTop (y.topCyc.map Fin.val) *
      Assn.list y.pT01 (mapT0Table y.M1.toMap) * Assn.list y.pT11 (mapT1Table y.M1.toMap) *
      Assn.list y.pT21 (mapT2Table y.M1.toMap) * Assn.list y.pLab1 (nodeMapLabEnc y.M1) *
      Assn.list y.pLift (y.top1.map Fin.val) *
      Assn.list y.pSide1 y.side1 * Assn.list y.pOtn1 y.otn1 *
      Assn.list y.pOutM y.side1 * Assn.list y.pInTop inTop * Assn.list y.pOTN otn *
      Assn.list y.pNT0 t0c * Assn.free (y.pNT0 + Fc) (F - Fc) *
      Assn.list y.pNT1 t1c * Assn.free (y.pNT1 + Fc) (F - Fc) *
      Assn.list y.pNT2 t2c * Assn.free (y.pNT2 + Fc) (F - Fc) *
      Assn.list y.pNLab labc * Assn.free (y.pNLab + Fc) (F - Fc) *
      Assn.list y.pRes [Fc, outF, ctrF] *
      Assn.block y.pScr2 (8 * F + y.topCyc.length)

set_option maxHeartbeats 600000 in
private theorem l107PeelTwoP2Core_meets {w : ℕ} {p : Program} {f peelP markP scanP compP : ℕ}
    (hp : p.procs[f]? = some (l107PeelTwoP2 peelP markP scanP compP))
    (hPeel : Meets w p peelP ((peelMapSideLabNSpec w).withCost fun s _ => peelMapSideCost s.M.F s.C.length))
    (hMark : Meets w p markP ((markCycleFlagsSpec w).withCost fun x _ => markCycleFlagsCost x.2.length))
    (hScan : Meets w p scanP ((traceSideScanSpec w).withCost fun x _ => traceSideScanCost x.1))
    (hComp : Meets w p compP ((l107CopyComposeSpec w).withCost fun s _ => l107CopyComposeCost s.side1.length)) :
    Meets w p f ((l107PeelTwoP2CoreSpec w).withCost fun y _ =>
      l107PeelTwoP2Cost y.M0.F y.topCyc.length) := by
  sep_enter y with hw2 hpT0 hpT1 hpT2 hpTop hpT01 hpT11 hpT21 hpLab1 hpLift hpS1 hpO1 hpOutM hpInTop hpOTN hpNT0 hpNT1 hpNT2 hpNLab hpRes hpScr2
  rcases y with ⟨M0, hM0_v, M1, hM1_v, hM1_s, hF1, topCyc, top1, htop1_c, hlen, fOpen, fm,
    side1, otn1, hs1L, ho1L, ho1Lt, pT0, pT1, pT2, pTop, pT01, pT11, pT21, pLab1, pLift,
    pSide1, pOtn1, pOutM, pInTop, pOTN, pNT0, pNT1, pNT2, pNLab, pRes, pScr2⟩
  let F := M0.F
  dsimp only [l107PeelTwoP2Cost] at *
  sep_apply (l107_free_split_p2 pScr2 F topCyc.length)
  sep_step; (try subst fm_1)
  have hfm_r : [fm.1, 0, 0][0] = fm.1 := rfl
  rw [hfm_r]
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  subst side2 cycA2 kept2 otn2 onCT sideT
  have hspF : ∀ a, Assn.free a F = Assn.free a M1.F * Assn.free (a + M1.F) (F - M1.F) := fun a => by
    rw [← l107_free_split, show M1.F + (F - M1.F) = F by wr_omega]
  have hsp2F : ∀ a, Assn.free a (F + F) =
      Assn.free a (M1.F + M1.F) * Assn.free (a + (M1.F + M1.F)) (F + F - (M1.F + M1.F)) := fun a => by
    rw [← l107_free_split, show M1.F + M1.F + (F + F - (M1.F + M1.F)) = F + F by wr_omega]
  sep_apply (hspF pScr2); sep_apply (hsp2F (pScr2 + F))
  sep_apply (hspF (pScr2 + F + F + F + topCyc.length))
  sep_apply (hspF (pScr2 + F + F + F + topCyc.length + F))
  sep_apply (hspF pNT0); sep_apply (hspF pNT1); sep_apply (hspF pNT2); sep_apply (hspF pNLab)
  sep_apply (l107_free_to_tank (pScr2 + F) (M1.F + M1.F))
  have hcost2_le : peelMapSideCost M1.F top1.length ≤ peelMapSideCost F topCyc.length := by
    rw [hlen]; exact peelMapSideCost_mono hF1
  have hpLift1 : pLift + top1.length < 2 ^ w := by rw [hlen]; exact hpLift
  have hpScr21 : pScr2 + (8 * F + top1.length) < 2 ^ w := by rw [hlen]; exact hpScr2
  rw [← hlen]
  sep_step from (⟨M1, top1, fm, 0⟩ : PeelMapInput)
  have hsideL : side.length = M1.F := by assumption
  have hside_iff : ∀ z : Fin M1.F, side.getD z.1 0 = 1 ↔ M1.toMap.SameFaceSide top1 fm z := by assumption
  have hsideB : ∀ z < M1.F, side.getD z 0 = 0 ∨ side.getD z 0 = 1 := by assumption
  try subst Fc
  sep_apply (l107_tank_zero (pScr2 + F + (M1.F + M1.F)))
  rw [hlen]
  let C2' := M1.toMap.alignCycleToSide top1 fm
  let M_c := concretePeelMap M1 C2' (keptFlagsBySide M1.toMap side)
  have hMcF_le1 : M_c.F ≤ M1.F := keptFlagsBySide_length_le M1.toMap side
  have hmergeF : ∀ a, Assn.free (a + M_c.F) (M1.F - M_c.F) * Assn.free (a + M1.F) (F - M1.F) =
      Assn.free (a + M_c.F) (F - M_c.F) := fun a => by
    rw [show a + M1.F = a + M_c.F + (M1.F - M_c.F) by wr_omega, ← l107_free_split,
        show M1.F - M_c.F + (F - M1.F) = F - M_c.F by wr_omega]
  sep_apply (hmergeF pNT0); sep_apply (hmergeF pNT1); sep_apply (hmergeF pNT2); sep_apply (hmergeF pNLab)
  sep_step from (⟨M0.toMap, topCyc⟩ : Σ M : Map, List (Fin M.F))
  sep_apply (l107_free_to_tank (pScr2 + F + F + F + topCyc.length + F + F + F) (F + F))
  have ht0_l := mapT0Table_length M0.toMap
  have ht1_l := mapT1Table_length M0.toMap
  have ht2_l := mapT2Table_length M0.toMap
  have honC_spec := cycleMarkArray_spec hM0_v.1 topCyc
  have htab_lt : ∀ u < F, (mapT0Table M0.toMap).getD u 0 < F ∧
      (mapT1Table M0.toMap).getD u 0 < F ∧ (mapT2Table M0.toMap).getD u 0 < F := fun u hu => by
    rw [List.getD_eq_getElem _ _ (by rw [ht0_l]; exact hu),
        List.getD_eq_getElem _ _ (by rw [ht1_l]; exact hu),
        List.getD_eq_getElem _ _ (by rw [ht2_l]; exact hu)]
    simp only [mapT0Table, mapT1Table, mapT2Table, List.getElem_map, List.getElem_finRange]
    exact ⟨(M0.t0 ⟨u, hu⟩).2, (M0.t1 ⟨u, hu⟩).2, (M0.t2 ⟨u, hu⟩).2⟩
  sep_step from (F, mapT0Table M0.toMap, mapT1Table M0.toMap, mapT2Table M0.toMap,
    cycleMarkArray M0.toMap topCyc, fOpen.1, 0)
  sep_apply (l107_tank_zero (pScr2 + F + F + F + topCyc.length + F + F + F + (F + F)))
  have hscan : IsFaceSideArray F (mapT0Table M0.toMap) (mapT1Table M0.toMap) (mapT2Table M0.toMap)
      (cycleMarkArray M0.toMap topCyc) fOpen.1 side_1 := by assumption
  have hinTopL : side_1.length = F := hscan.1
  have hotn2L : (oldToNewTable M1.toMap side).length = M1.F := oldToNewPrefix_length M1.toMap side M1.F
  have ho1Lt' : ∀ u ∈ otn1, u < (oldToNewTable M1.toMap side).length := by rw [hotn2L]; exact ho1Lt
  have hcostComp : l107CopyComposeCost side1.length = l107CopyComposeCost F := by rw [hs1L]
  sep_step from (⟨side1, side_1, otn1, oldToNewTable M1.toMap side⟩ : L107CopyComposeInput)
  rw [hcostComp]
  have hC2'_pos : 0 < C2'.length := by
    dsimp only [C2']; rw [Map.alignCycleToSide_length]; exact htop1_c.1
  let c2_0 := C2'[0]'hC2'_pos
  have hc2_g : (C2'.map Fin.val)[0]'(by simp [hC2'_pos]) = c2_0.1 := by simp [c2_0]
  have ht2_c2 : (mapT2Table M1.toMap)[c2_0.1]'(by rw [mapT2Table_length]; exact c2_0.2) = (M1.t2 c2_0).1 := by
    simp [mapT2Table]
  have houtF_g : (oldToNewTable M1.toMap side)[(M1.t2 c2_0).1]'(by rw [hotn2L]; exact (M1.t2 c2_0).2) =
      (oldToNewTable M1.toMap side).getD (M1.t2 c2_0).1 0 :=
    (List.getD_eq_getElem _ 0 (by rw [hotn2L]; exact (M1.t2 c2_0).2)).symm
  have hctrF_g : (oldToNewTable M1.toMap side)[fm.1]'(by rw [hotn2L]; exact fm.2) =
      (oldToNewTable M1.toMap side).getD fm.1 0 :=
    (List.getD_eq_getElem _ 0 (by rw [hotn2L]; exact fm.2)).symm
  have ht21_len : (mapT2Table M1.toMap).length = M1.F := mapT2Table_length M1.toMap
  have hc2_len : 0 < (C2'.map Fin.val).length := by simp [hC2'_pos]
  have hc2_val_lt : c2_0.1 < M1.F := c2_0.2
  have hc22_val_lt : (M1.t2 c2_0).1 < M1.F := (M1.t2 c2_0).2
  have hfm_val_lt : fm.1 < M1.F := fm.2
  have hlen_k2 : ((keptFlagsBySide M1.toMap side).map Fin.val).length = M_c.F := by simp [M_c, concretePeelMap]
  have hlen_C2' : (C2'.map Fin.val).length = topCyc.length := by
    rw [List.length_map]; dsimp only [C2']; rw [Map.alignCycleToSide_length, hlen]
  have hlen_cm1 : (cycleMarkArray M1.toMap top1).length = M1.F := (cycleMarkArray_spec hM1_v.1 top1).1
  have hlen_cm0 : (cycleMarkArray M0.toMap topCyc).length = F := honC_spec.1
  clear hspF hsp2F hmergeF ht0_l ht1_l ht2_l honC_spec htab_lt
    ho1Lt' hfm_r hpLift1 hpScr21 hcostComp
  sep_step; (try subst c2); rw [hc2_g]
  sep_step; (try subst c22); rw [ht2_c2]
  sep_step; (try subst outF); rw [houtF_g]
  sep_step; (try subst ctrF); rw [hctrF_g]
  sep_step; sep_step; sep_step
  have hres3 :
      ((([fm.1, 0, 0].set 0 M_c.F).set 1 ((oldToNewTable M1.toMap side).getD (M1.t2 c2_0).1 0)).set 2
        ((oldToNewTable M1.toMap side).getD fm.1 0)) =
      [M_c.F, (oldToNewTable M1.toMap side).getD (M1.t2 c2_0).1 0,
       (oldToNewTable M1.toMap side).getD fm.1 0] := rfl
  rw [hres3]
  clear hc2_g ht2_c2 houtF_g hctrF_g ht21_len hc2_len hc2_val_lt hc22_val_lt hfm_val_lt hres3
  sep_apply (l107_p2_blk_F hF1 pScr2 (cycleMarkArray M1.toMap top1) hlen_cm1)
  sep_apply (l107_p2_blk_2F hF1 (pScr2 + F) side hsideL)
  sep_apply (Assn.list_le_block (a := pScr2 + F + F + F) hlen_C2')
  sep_apply (l107_p2_blk_Mc hF1 hMcF_le1 (pScr2 + F + F + F + topCyc.length) ((keptFlagsBySide M1.toMap side).map Fin.val) hlen_k2)
  sep_apply (l107_p2_blk_F hF1 (pScr2 + F + F + F + topCyc.length + F) (oldToNewTable M1.toMap side) hotn2L)
  sep_apply (Assn.list_le_block (a := pScr2 + F + F + F + topCyc.length + F + F) hlen_cm0)
  sep_apply (Assn.list_le_block (a := pScr2 + F + F + F + topCyc.length + F + F + F) hinTopL)
  have hcost2_le' : peelMapSideCost M1.F topCyc.length ≤ peelMapSideCost M0.F topCyc.length :=
    peelMapSideCost_mono hF1
  sep_apply (l107_p2_blk_merge_8 pScr2 F topCyc.length)
  sep_run
  · dsimp only [F]; wr_omega
  · exact ⟨side, hsideL, hside_iff, hsideB, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem l107PeelTwoP2_meets {w : ℕ} {p : Program} {f peelP markP scanP compP : ℕ}
    (hp : p.procs[f]? = some (l107PeelTwoP2 peelP markP scanP compP))
    (hPeel : Meets w p peelP ((peelMapSideLabNSpec w).withCost fun s _ => peelMapSideCost s.M.F s.C.length))
    (hMark : Meets w p markP ((markCycleFlagsSpec w).withCost fun x _ => markCycleFlagsCost x.2.length))
    (hScan : Meets w p scanP ((traceSideScanSpec w).withCost fun x _ => traceSideScanCost x.1))
    (hComp : Meets w p compP ((l107CopyComposeSpec w).withCost fun s _ => l107CopyComposeCost s.side1.length)) :
    Meets w p f ((l107PeelTwoP2Spec w).withCost fun x _ =>
      l107PeelTwoP2Cost x.base.B.M.F (x.base.B.Γ (BandSphere.top x.base.n)).length) := by
  refine Meets.weaken (l107PeelTwoP2Core_meets hp hPeel hMark hScan hComp) fun x args _ h c _ hpre => ?_
  rcases x with ⟨⟨G, n, B, m, hm⟩, hm0, side1, otn1⟩
  let s : L107PeelInput := ⟨G, n, B, m, hm⟩
  let hm1 : m - 1 < 3 * n + 2 := s.hm1
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  let F := B.M.F
  let topCyc := B.Γ (BandSphere.top n)
  let M1 := B.l107Peel1Map m hm1
  obtain ⟨p1⟩ := B.l107Peel1Build hm0 hm1
  have hF1 : M1.F ≤ F := keptFlagsBySide_length_le B.M.toMap (B.l107Peel1Side m hm1)
  have htop1_c : M1.toMap.IsCycle (B.l107Peel1Top m hm1) :=
    (p1.lift1 (BandSphere.top n) (by change m - 1 < 3 * n + 1; wr_omega)).1
  have hlen : (B.l107Peel1Top m hm1).length = topCyc.length := List.length_map _
  simp only [Spec.withCost, l107PeelTwoP2Spec, Assn.iSup_mul, Assn.iSup_apply, mul_assoc,
    Assn.pure_mul_apply] at hpre
  rcases hpre with ⟨pT0, pT1, pT2, pTop, pT01, pT11, pT21, pLab1, pLift, pSide1, pOtn1,
    pOutM, pInTop, pOTN, pNT0, pNT1, pNT2, pNLab, pRes, pScr2,
    ⟨hargs, hw2, hs1L, hs1Iff, hs1B, ho1L, ho1Lt, ho1Eq,
     hpT0, hpT1, hpT2, hpTop, hpT01, hpT11, hpT21, hpLab1, hpLift, hpS1, hpO1,
     hpOutM, hpInTop, hpOTN, hpNT0, hpNT1, hpNT2, hpNLab, hpRes, hpScr2⟩, hheap⟩
  let y : L107PeelP2CoreInput :=
    ⟨B.M, B.valid, M1, p1.hM₁_valid, p1.hM₁_sphere, hF1, topCyc, B.l107Peel1Top m hm1, htop1_c,
     hlen, B.fOpen, B.l107Peel1Bdry m hm1, side1, otn1, hs1L, ho1L, ho1Lt,
     pT0, pT1, pT2, pTop, pT01, pT11, pT21, pLab1, pLift, pSide1, pOtn1,
     pOutM, pInTop, pOTN, pNT0, pNT1, pNT2, pNLab, pRes, pScr2⟩
  refine ⟨y, ?_, fun v => ?_⟩
  · simp only [Spec.withCost, l107PeelTwoP2CoreSpec, mul_assoc, Assn.pure_mul_apply]
    exact ⟨⟨hargs, hw2, hpT0, hpT1, hpT2, hpTop, hpT01, hpT11, hpT21, hpLab1, hpLift, hpS1, hpO1,
      hpOutM, hpInTop, hpOTN, hpNT0, hpNT1, hpNT2, hpNLab, hpRes, hpScr2⟩, hheap⟩
  · simp only [Spec.withCost, l107PeelTwoP2CoreSpec]
    rw [Assn.iSup_le_iff']; intro Fc
    rw [Assn.iSup_le_iff']; intro outF
    rw [Assn.iSup_le_iff']; intro ctrF
    rw [Assn.iSup_le_iff']; intro t0c
    rw [Assn.iSup_le_iff']; intro t1c
    rw [Assn.iSup_le_iff']; intro t2c
    rw [Assn.iSup_le_iff']; intro labc
    rw [Assn.iSup_le_iff']; intro inTop
    rw [Assn.iSup_le_iff']; intro otn
    simp only [mul_assoc]
    rw [Assn.pure_mul_le]
    rintro ⟨hargs', hret, hscan, side2, hsideL, hside_iff, hsideB, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hkept2_eq : keptFlagsBySide M1.toMap side2 = B.l107Peel2Kept m hm1 := by
      unfold BandSphere.l107Peel2Kept BandSphere.l107Peel2Side
      exact keptFlagsBySide_congr M1.toMap (fun z => (hside_iff z).trans (l107ChildSideMask_getD _ _ _ z).symm)
    have hMc_eq : concretePeelMap M1 (M1.toMap.alignCycleToSide (B.l107Peel1Top m hm1) (B.l107Peel1Bdry m hm1))
        (keptFlagsBySide M1.toMap side2) = B.l107PeelMap m hm := by
      rw [BandSphere.l107PeelMap, dite_eq_right hm0]
      simp only [BandSphere.l107Peel2Map, BandSphere.l107Peel2Align, hkept2_eq, M1]
    have hMcF_eq : (B.l107Peel2Kept m hm1).length = (B.l107PeelMap m hm).F := by
      rw [BandSphere.l107PeelMap, dite_eq_right hm0]; rfl
    let C2' := M1.toMap.alignCycleToSide (B.l107Peel1Top m hm1) (B.l107Peel1Bdry m hm1)
    have hC2'_pos : 0 < C2'.length := by
      dsimp only [C2']; rw [Map.alignCycleToSide_length]; exact htop1_c.1
    let c2_0 := C2'[0]'hC2'_pos
    have hotn2_eq := oldToNewTable_getD_eq M1.toMap side2
    have hc22_mem : M1.t2 c2_0 ∈ keptFlagsBySide M1.toMap side2 := by
      have hcs := M1.toMap.alignCycleToSide_on_side p1.hM₁_valid.1 p1.hM₁_sphere htop1_c (B.l107Peel1Bdry m hm1)
        c2_0 (List.getElem_mem hC2'_pos)
      have hsf := (M1.toMap.alignCycleToSide_sameFaceSide_iff _ _ _ _).mp hcs
      exact ((keptFlagsBySide_spec _ _ side2 hside_iff).2 _).mpr (Or.inr (by rw [p1.hM₁_valid.1.t2_t2]; exact hsf))
    have hfm_mem : B.l107Peel1Bdry m hm1 ∈ keptFlagsBySide M1.toMap side2 :=
      ((keptFlagsBySide_spec _ _ side2 hside_iff).2 _).mpr (Or.inl (Relation.EqvGen.refl _))
    have houtF_eq : (oldToNewTable M1.toMap side2).getD (M1.t2 c2_0).1 0 = (B.l107PeelOuterF m hm).1 := by
      rw [hotn2_eq _ hc22_mem]
      simp only [BandSphere.l107PeelOuterF, hm0, ↓reduceDIte, BandSphere.l107Peel2Align, hkept2_eq]
      exact ((l107_eqRec_fin_val hMcF_eq _).trans
        (BandSphere.l107IdxFin_val_of_mem (B.l107Peel2Kept_pos m hm1) (hkept2_eq ▸ hc22_mem))).symm
    have hctrF_eq : (oldToNewTable M1.toMap side2).getD (B.l107Peel1Bdry m hm1).1 0 = (B.l107PeelCenterF m hm).1 := by
      rw [hotn2_eq _ hfm_mem]
      simp only [BandSphere.l107PeelCenterF, hm0, ↓reduceDIte, hkept2_eq]
      exact ((l107_eqRec_fin_val hMcF_eq _).trans
        (BandSphere.l107IdxFin_val_of_mem (B.l107Peel2Kept_pos m hm1) (hkept2_eq ▸ hfm_mem))).symm
    have ht0_l := mapT0Table_length B.M.toMap
    have ht1_l := mapT1Table_length B.M.toMap
    have ht2_l := mapT2Table_length B.M.toMap
    have honC_spec := cycleMarkArray_spec B.valid.1 topCyc
    have hinTop_iff : ∀ z : Fin F, inTop.getD z.1 0 = 1 ↔ B.inTop z := fun z =>
      (isFaceSideArray_iff_sameFaceSide B.valid.1 topCyc B.fOpen
        (fun z => by rw [List.getD_eq_getElem _ _ (by rw [ht0_l]; exact z.2)]; simp [mapT0Table])
        (fun z => by rw [List.getD_eq_getElem _ _ (by rw [ht1_l]; exact z.2)]; simp [mapT1Table])
        (fun z => by rw [List.getD_eq_getElem _ _ (by rw [ht2_l]; exact z.2)]; simp [mapT2Table])
        (fun z => (honC_spec.2 z).1) (by simpa only [y] using hscan) z).trans
        ⟨fun h => Relation.EqvGen.symm _ _ h, fun h => Relation.EqvGen.symm _ _ h⟩
    have hotnValid : L107PeelOtnValid s (otn1.map fun u => (oldToNewTable M1.toMap side2).getD u 0) := by
      refine ⟨by simp [ho1L, s], fun z hz => ?_, fun z houtz hz => ?_⟩
      · rw [List.getD_eq_getElem _ _ (by simp [ho1L]; exact hz), List.getElem_map]
        have hlt := oldToNewTable_lt (M := M1.toMap) (side := side2) (hkept2_eq ▸ B.l107Peel2Kept_pos m hm1)
          (otn1[z]'(by dsimp only [s] at hz; wr_omega))
        rwa [hkept2_eq, hMcF_eq] at hlt
      · rw [List.getD_eq_getElem _ _ (by simp [ho1L]; exact z.2), List.getElem_map,
            ← List.getD_eq_getElem _ _ (by rw [ho1L]; exact z.2)]
        have hz1 : z ∈ B.l107Peel1Kept m hm1 := by
          unfold BandSphere.l107Peel1Kept BandSphere.l107Peel1Side
          exact ((keptFlagsBySide_spec _ _ _ (l107ChildSideMask_getD _ _ _)).2 z).mpr
            (Or.inl (Relation.EqvGen.symm _ _ (houtz hm1 hm_pos)))
        have h1eq := ho1Eq z hz1
        let z1 : Fin M1.F := BandSphere.l107IdxFin (B.l107Peel1Kept m hm1) z (B.l107Peel1Kept_pos m hm1)
        have hz2 : z1 ∈ keptFlagsBySide M1.toMap side2 := by
          have hlift := p1.lift1 (BandSphere.top n) (by change m - 1 < 3 * n + 1; wr_omega)
          rcases hz with hin | hon
          · exact ((keptFlagsBySide_spec _ _ side2 hside_iff).2 z1).mpr
              (Or.inl ((hlift.2.2.2.2 z houtz).mpr (Relation.EqvGen.symm _ _ hin)))
          · exact ((keptFlagsBySide_spec _ _ side2 hside_iff).2 z1).mpr
              (onCycle_side_or_kept p1.hM₁_valid.1 p1.hM₁_sphere htop1_c (B.l107Peel1Bdry m hm1) z1
                ((hlift.2.2.1 z (Or.inl houtz)).mpr hon))
        rw [h1eq, hotn2_eq z1 hz2]
        change (keptFlagsBySide M1.toMap side2).idxOf z1 = (B.l107PeelOtn m hm z).1
        rw [hkept2_eq, BandSphere.l107PeelOtn, dite_eq_right hm0]
        exact ((l107_eqRec_fin_val hMcF_eq _).trans
          (BandSphere.l107IdxFin_val_of_mem (B.l107Peel2Kept_pos m hm1) (hkept2_eq ▸ hz2))).symm
    refine le_trans ?_ (Assn.le_mul_gc _)
    simp only [l107PeelTwoP2Spec]
    refine Assn.le_iSup_of pT0 (Assn.le_iSup_of pT1 (Assn.le_iSup_of pT2 (Assn.le_iSup_of pTop
      (Assn.le_iSup_of pT01 (Assn.le_iSup_of pT11 (Assn.le_iSup_of pT21 (Assn.le_iSup_of pLab1
      (Assn.le_iSup_of pLift (Assn.le_iSup_of pSide1 (Assn.le_iSup_of pOtn1
      (Assn.le_iSup_of pOutM (Assn.le_iSup_of pInTop (Assn.le_iSup_of pOTN
      (Assn.le_iSup_of pNT0 (Assn.le_iSup_of pNT1 (Assn.le_iSup_of pNT2 (Assn.le_iSup_of pNLab
      (Assn.le_iSup_of pRes (Assn.le_iSup_of pScr2 (Assn.le_iSup_of inTop
      (Assn.le_iSup_of (otn1.map fun u => (oldToNewTable M1.toMap side2).getD u 0) ?_)))))))))))))))))))))
    simp only [mul_assoc]
    refine Assn.le_pure_mul ⟨hargs', hret, hscan.1, hinTop_iff, hscan.2.1, hotnValid⟩ ?_
    dsimp only [y]
    rw [hMc_eq, houtF_eq, hctrF_eq]

end MinorDecomp
