module

public import MinorDecomp.Wall.L131CylMasksAux
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Single-Cycle Iteration Proof for `l131CylMasks` (`l131CylMasks_ring_step`)

Proves the separation-logic triple for one pass (`i < x.σ`) of the outer `for i in 0 .. σ` loop of
`l131CylMasks`: reads the cycle start offset and vertex/edge slices from `encodeCycles`, traces the
grounded cycle via `traceGndFromDesc`, marks its flags via `markCycleFlags`, scans the centre-flag
side via `traceSideScan`, writes the inner-edge mask row via `l131MaskRowP`, zeroes the per-cycle
scratch, and re-establishes the outer loop invariant at `i + 1`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- Register-name list for `l131CylMasks` (indices 0..34). -/
def cmRegNames : List String :=
  ["pTab", "pC", "σ", "m", "center", "pOut", "buf",
   "pT0", "pT1", "pT2", "pLab", "fN", "pPO", "pFace", "pBase", "pEC", "pIsN",
   "s", "encLen", "pTD", "pPos", "pTrOut", "pOnC", "pScan", "nZero", "nHdr",
   "i", "st", "len", "pCV", "pCE", "trLen", "tmp", "rowOut", "j"]

/-- Statement body of the outer `for i in 0 .. σ` loop inside `l131CylMasks`. -/
def cmRingBody (traceP markP scanP rowP : ℕ) : Stmt :=
  (Stmt.assign 27 (Expr.bin .add (Expr.reg 6) (Expr.reg 26)).load).seq
  ((Stmt.assign 28 (Expr.bin .add (Expr.reg 1) (Expr.reg 27)).load).seq
  ((Stmt.assign 29 (Expr.bin .add (Expr.bin .add (Expr.reg 1) (Expr.reg 27)) (Expr.const 1))).seq
  ((Stmt.assign 30 (Expr.bin .add (Expr.bin .add (Expr.reg 29) (Expr.reg 28)) (Expr.const 1))).seq
  ((Stmt.call 31 traceP [Expr.reg 29, Expr.reg 30, Expr.reg 28, Expr.reg 19, Expr.reg 20, Expr.reg 21]).seq
  ((Stmt.call 32 markP [Expr.reg 7, Expr.reg 9, Expr.reg 21, Expr.reg 31, Expr.reg 22]).seq
  ((Stmt.call 32 scanP [Expr.reg 7, Expr.reg 8, Expr.reg 9, Expr.reg 22, Expr.reg 11, Expr.reg 17, Expr.reg 23]).seq
  ((Stmt.assign 33 (Expr.bin .add (Expr.reg 5) (Expr.bin .mul (Expr.reg 26) (Expr.reg 3)))).seq
  ((Stmt.call 32 rowP [Expr.reg 0, Expr.reg 23, Expr.reg 3, Expr.reg 4, Expr.reg 33]).seq
  ((forRange 34 (Expr.const 0) (Expr.reg 31)
      ((Stmt.store (Expr.bin .add (Expr.reg 20) (Expr.reg 34)) (Expr.const 0)).seq
       (Stmt.store (Expr.bin .add (Expr.reg 21) (Expr.reg 34)) (Expr.const 0)))).seq
   (forRange 34 (Expr.const 0) (Expr.reg 24)
      (Stmt.store (Expr.bin .add (Expr.reg 22) (Expr.reg 34)) (Expr.const 0))))))))))))

end

set_option maxHeartbeats 1200000 in
/-- Single-iteration triple for pass `i < x.σ` of the cycle loop in `l131CylMasks`. -/
public theorem l131CylMasks_ring_step {w : ℕ} {p : Program}
    {traceP markP scanP rowP : ℕ} {names : List String}
    (x : L131CylMasksInput)
    (hTrace : Meets w p traceP
      ((traceGndFromDescSpec w).withCost fun s _ => traceGndFromDescCost s.cV.length))
    (hMark : Meets w p markP
      ((markCycleFlagsSpec w).withCost fun x _ => markCycleFlagsCost x.2.length))
    (hScan : Meets w p scanP
      ((traceSideScanSpec w).withCost fun x _ => traceSideScanCost x.1))
    (hRow : Meets w p rowP
      ((l131MaskRowSpec w).withCost fun x _ => l131MaskRowCost x.S.graph.m))
    (hpTab : x.pTab + 12 < 2 ^ w)
    (hpT0 : x.pT0 + (l131PinMap x.R).F < 2 ^ w)
    (hpT2 : x.pT2 + (l131PinMap x.R).F < 2 ^ w)
    (hpLab : x.pLab + (l131PinMap x.R).F < 2 ^ w)
    (hpPO : x.pPO + x.R.cells.length + 1 < 2 ^ w)
    (hpFace : x.pFace + x.R.cells.length < 2 ^ w)
    (hpBase : x.pBase + x.R.cells.length < 2 ^ w)
    (hpEC : x.pEC + x.S.graph.m < 2 ^ w)
    (hpIsN : x.pIsN + x.S.graph.n < 2 ^ w)
    (hpC : x.pC + (encodeCycles (List.ofFn x.C)).length < 2 ^ w)
    (hpOut : x.pOut + x.σ * x.S.graph.m < 2 ^ w)
    (hbuf : x.buf + l131CylMasksSpace x.σ (encodeCycles (List.ofFn x.C)).length (l131PinMap x.R).F + x.rem < 2 ^ w)
    (i : ℕ) (hi : i < x.σ) (sides : List (List ℕ))
    (hinv : cmLoopInvP x i sides)
    (st_t len_t pCV_t pCE_t trLen_t tmp_t rowOut_t j_t : ℕ) :
    let M' := l131PinMap x.R
    let nC := x.R.cells.length
    let m := x.S.graph.m
    let fP := fun k => (x.R.cells.getD k emptyCell).ports
    let Cs := List.ofFn x.C
    let encLen := (encodeCycles Cs).length
    let t0 := mapT0Table M'.toMap
    let t1 := mapT1Table M'.toMap
    let t2 := mapT2Table M'.toMap
    let labTbl := nodeMapLabTable M'
    let poTbl := offsets nC fP
    let faceTbl := x.R.cells.map Cell.face
    let baseTbl := (List.range nC).map (l131PinBase x.R)
    let ecTbl := edgeToCellPrefix x.R.cells m nC
    let isNTbl := l131IsNodeTable x.R.map x.S.graph.n
    let tabDesc : List ℕ := [x.pT0, x.pT1, x.pT2, x.pLab, x.pLabC, M'.F,
      x.pPO, x.pPD, x.pFace, x.pBase, x.pEC, x.pIsN]
    let sFlag := (x.R.cells[x.R.center]'x.hCyl.1).face
    let space := l131CylMasksSpace x.σ encLen M'.F
    let pTD := x.buf + x.σ
    let pPos := pTD + 6
    let pTrOut := pPos + encLen
    let pOnC := pTrOut + encLen
    let pScan := pOnC + M'.F
    let td := cmTracedDesc x
    let starts := (List.range Cs.length).map (l131RingStart Cs)
    let stepC := cmStepCost x
    SE w p names
      [x.pTab, x.pC, x.σ, m, x.R.center, x.pOut, x.buf,
       x.pT0, x.pT1, x.pT2, x.pLab, M'.F, x.pPO, x.pFace, x.pBase, x.pEC, x.pIsN,
       sFlag, encLen, pTD, pPos, pTrOut, pOnC, pScan, 3 * M'.F, x.σ + 6,
       i, st_t, len_t, pCV_t, pCE_t, trLen_t, tmp_t, rowOut_t, j_t]
      (((x.σ : ℤ) - (i : ℤ)) * (stepC : ℤ) + 15 * ((x.σ : ℤ) + 6) + 40)
      [Assn.list x.pTab tabDesc,
       Assn.list x.pT0 t0, Assn.list x.pT1 t1, Assn.list x.pT2 t2,
       Assn.list x.pLab labTbl, Assn.list x.pPO poTbl, Assn.list x.pFace faceTbl,
       Assn.list x.pBase baseTbl, Assn.list x.pEC ecTbl, Assn.list x.pIsN isNTbl,
       Assn.list x.pC (encodeCycles Cs), Assn.list x.buf starts, Assn.list pTD td.words,
       Assn.free pPos encLen, Assn.free pTrOut encLen,
       Assn.free pOnC M'.F, Assn.free pScan (2 * M'.F),
       Assn.list x.pOut (List.flatten (sides.map fun sd => l131MaskRow x.R m sd)),
       Assn.free (x.pOut + i * m) ((x.σ - i) * m),
       Assn.free (x.buf + space) x.rem]
      (cmRingBody traceP markP scanP rowP)
      (fun o ρ =>
        ⌜o = Outcome.normal⌝ *
        (⨆ b' : List (List ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ,
          ⌜ρ = argRegs ([x.pTab, x.pC, x.σ, m, x.R.center, x.pOut, x.buf,
              x.pT0, x.pT1, x.pT2, x.pLab, M'.F, x.pPO, x.pFace, x.pBase, x.pEC, x.pIsN,
              sFlag, encLen, pTD, pPos, pTrOut, pOnC, pScan, 3 * M'.F, x.σ + 6,
              i + 1, b'.2.1, b'.2.2.1, b'.2.2.2.1, b'.2.2.2.2.1, b'.2.2.2.2.2.1,
              b'.2.2.2.2.2.2.1, b'.2.2.2.2.2.2.2.1, b'.2.2.2.2.2.2.2.2].set 26 i) ∧
            cmLoopInvP x (i + 1) b'.1⌝ *
          $ (((x.σ : ℤ) - ↑(i + 1)) * (stepC : ℤ) + 15 * ((x.σ : ℤ) + 6) + 40) *
          [Assn.list x.pTab tabDesc,
           Assn.list x.pT0 t0, Assn.list x.pT1 t1, Assn.list x.pT2 t2,
           Assn.list x.pLab labTbl, Assn.list x.pPO poTbl, Assn.list x.pFace faceTbl,
           Assn.list x.pBase baseTbl, Assn.list x.pEC ecTbl, Assn.list x.pIsN isNTbl,
           Assn.list x.pC (encodeCycles Cs), Assn.list x.buf starts, Assn.list pTD td.words,
           Assn.free pPos encLen, Assn.free pTrOut encLen,
           Assn.free pOnC M'.F, Assn.free pScan (2 * M'.F),
           Assn.list x.pOut (List.flatten (b'.1.map fun sd => l131MaskRow x.R m sd)),
           Assn.free (x.pOut + (i + 1) * m) ((x.σ - (i + 1)) * m),
           Assn.free (x.buf + space) x.rem].prod) * Assn.gc) := by
  change SE w p cmRegNames _ _ _ _ _
  wr_set M' := l131PinMap x.R
  wr_set nC := x.R.cells.length
  wr_set m := x.S.graph.m
  wr_set fP := fun k => (x.R.cells.getD k emptyCell).ports
  wr_set Cs := List.ofFn x.C
  wr_set encLen := (encodeCycles Cs).length
  wr_set t0 := mapT0Table M'.toMap
  wr_set t1 := mapT1Table M'.toMap
  wr_set t2 := mapT2Table M'.toMap
  wr_set labTbl := nodeMapLabTable M'
  wr_set poTbl := offsets nC fP
  wr_set faceTbl := x.R.cells.map Cell.face
  wr_set baseTbl := (List.range nC).map (l131PinBase x.R)
  wr_set ecTbl := edgeToCellPrefix x.R.cells m nC
  wr_set isNTbl := l131IsNodeTable x.R.map x.S.graph.n
  let tabDesc : List ℕ := [x.pT0, x.pT1, x.pT2, x.pLab, x.pLabC, M'.F,
    x.pPO, x.pPD, x.pFace, x.pBase, x.pEC, x.pIsN]
  wr_set sFlag := (x.R.cells[x.R.center]'x.hCyl.1).face
  wr_set space := l131CylMasksSpace x.σ encLen M'.F
  wr_set pTD := x.buf + x.σ
  wr_set pPos := pTD + 6
  wr_set pTrOut := pPos + encLen
  wr_set pOnC := pTrOut + encLen
  wr_set pScan := pOnC + M'.F
  wr_set td := cmTracedDesc x
  wr_set starts := (List.range Cs.length).map (l131RingStart Cs)
  wr_set stepC := cmStepCost x
  have hCs_len : Cs.length = x.σ := List.length_ofFn
  have hstarts_len : starts.length = x.σ := by simp [starts, hCs_len]
  have hs_lt : sFlag < M'.F := l131CenterFace_lt_F x.hR x.hCyl
  have hEC_len : ecTbl.length = m := edgeToCellPrefix_length x.R.cells m nC
  have hIsN_len : isNTbl.length = x.S.graph.n := l131IsNodeTable_length x.R.map x.S.graph.n
  have hT0_len : t0.length = M'.F := mapT0Table_length M'.toMap
  have hT1_len : t1.length = M'.F := mapT1Table_length M'.toMap
  have hT2_len : t2.length = M'.F := mapT2Table_length M'.toMap
  have hSpace_def : space = x.σ + 6 + 2 * encLen + 3 * M'.F := rfl
  have htd_fits : td.Fits w := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [td, cmTracedDesc]; rw [hIsN_len]; exact hpIsN
    · dsimp only [td, cmTracedDesc]; rw [hEC_len]; exact hpEC
    · exact hpPO
    · exact hpFace
    · exact hpBase
    · exact hpLab
  obtain ⟨hi_le, hsides_len, hsides_ok⟩ := hinv
  have hi_Cs : i < Cs.length := by wr_omega
  wr_set ciFin : Fin x.σ := ⟨i, hi⟩
  have hCi_eq : Cs[i]'hi_Cs = x.C ciFin := by simp [Cs, ciFin]
  wr_set st_i := l131RingStart Cs i
  wr_set len_i := (x.C ciFin).verts.length
  have hst_get : starts[i]'(by simp [starts, hi_Cs]) = st_i := by
    simp [starts, st_i]
  have hst_next := l131RingStart_succ Cs hi_Cs
  rw [hCi_eq] at hst_next
  have hst_le : l131RingStart Cs (i + 1) ≤ encLen := by
    dsimp only [encLen]; rw [← l131RingStart_end]; exact l131RingStart_mono Cs (by wr_omega)
  have hlen_le : len_i ≤ encLen := by wr_omega
  have hst_lt : st_i < encLen := by wr_omega
  obtain ⟨hC_len, hC_vlt, hC_eok, Γ_i, hΓ_i⟩ :=
    l131Cyl_traceGnd_pre x.hR x.hCyl (x.hG ciFin) (x.hAv ciFin)
  unfold cmRingBody
  -- Step 1: `st := mem[buf + i]`
  sep_step
  rw [hst_get]
  -- Split `Assn.list x.pC (encodeCycles Cs)` around cycle `i`
  have hC_split := assn_encodeCycles_split x.pC Cs hi_Cs
  rw [hCi_eq] at hC_split
  sep_apply hC_split
  -- Step 2: `len := mem[pC + st]`, `pCV := pC + st + 1`, `pCE := pCV + len + 1`
  sep_step; subst len
  sep_step; subst pCV
  sep_step; subst pCE
  -- Split `pPos`, `pTrOut` to `len_i` + tail, and fold `td.assn pTD`
  have hpos_split : Assn.free pPos encLen =
      Assn.free pPos len_i * Assn.free (pPos + len_i) (encLen - len_i) := by
    rw [← cm_free_split, Nat.add_sub_of_le hlen_le]
  have htr_split : Assn.free pTrOut encLen =
      Assn.free pTrOut len_i * Assn.free (pTrOut + len_i) (encLen - len_i) := by
    rw [← cm_free_split, Nat.add_sub_of_le hlen_le]
  have htd_fold :
      Assn.list pTD td.words * Assn.list x.pIsN isNTbl * Assn.list x.pEC ecTbl *
      Assn.list x.pPO poTbl * Assn.list x.pFace faceTbl * Assn.list x.pBase baseTbl *
      Assn.list x.pLab labTbl = td.assn pTD := rfl
  sep_apply hpos_split
  sep_apply htr_split
  sep_apply htd_fold
  -- Step 3: `trLen := traceP(pCV, pCE, len, pTD, pPos, pTrOut)`
  wr_set ps_i := nodePositionsNat isNTbl (x.C ciFin).verts len_i
  wr_set gamma_i := traceGroundedList M' x.R.cells (l131PinBase x.R) ecTbl
    (x.C ciFin).verts (x.C ciFin).edges ps_i
  have hps_le : ps_i.length ≤ len_i := by
    simp only [ps_i, nodePositionsNat]
    exact (List.length_filter_le _ _).trans (by simp)
  have hΓ_len : Γ_i.length = ps_i.length := by
    have h1 : (Γ_i.map Fin.val).length = gamma_i.length := congrArg List.length hΓ_i
    rw [List.length_map] at h1
    simpa only [gamma_i, traceGroundedList, List.length_map, List.length_range] using h1
  sep_step from (⟨pTD, td, (x.C ciFin).verts, (x.C ciFin).edges⟩ : TraceGndDescInput)
  subst trLen
  sep_apply htd_fold.symm
  sep_apply hC_split.symm
  -- Step 4: `tmp := markP(pT0, pT2, pTrOut, trLen, pOnC)`
  have htrOut_eq : Assn.list pTrOut gamma_i = Assn.list pTrOut (Γ_i.map Fin.val) := by
    rw [hΓ_i]
  sep_apply htrOut_eq
  have hΓ_len_sym : ps_i.length = Γ_i.length := hΓ_len.symm
  -- match the unfolded nodePositionsNat length to Γ_i.length
  have htr_len_eq :
      (nodePositionsNat td.isNode (x.C ciFin).verts (x.C ciFin).verts.length).length = Γ_i.length :=
    hΓ_len_sym
  sep_step from (⟨M'.toMap, Γ_i⟩ : Σ M : Map, List (Fin M.F))
  -- Step 5: `tmp := scanP(pT0, pT1, pT2, pOnC, fN, s, pScan)`
  have honC_len : (cycleMarkArray M'.toMap Γ_i).length = M'.F := by simp [cycleMarkArray]
  have hTbl_lt : ∀ u < M'.F, t0.getD u 0 < M'.F ∧ t1.getD u 0 < M'.F ∧ t2.getD u 0 < M'.F :=
    fun u hu => l131PinMap_tables_lt x.R hu
  have hpScan_eq : Assn.free pScan (2 * M'.F) = Assn.free pScan (M'.F + M'.F + 0) := by
    congr 1; wr_omega
  sep_apply hpScan_eq
  apply cm_pull_free_to_tank (a := pScan) (n := M'.F + M'.F + 0)
  sep_step from (M'.F, t0, t1, t2, cycleMarkArray M'.toMap Γ_i, sFlag, 0)
  have htank0 : Assn.tank (pScan + (M'.F + M'.F)) 0 = 1 := by simp [Assn.tank, Assn.free]
  sep_apply htank0
  -- Step 6: `rowOut := pOut + i * m`, `tmp := rowP(pTab, pScan, m, center, rowOut)`
  have hside_len : side.length = M'.F := h.1
  have hpScan_fit : pScan + (l131PinMap x.R).F < 2 ^ w := by
    change pScan + M'.F < 2 ^ w; wr_omega
  have hout_split : Assn.free (x.pOut + i * m) ((x.σ - i) * m) =
      Assn.free (x.pOut + i * m) m * Assn.free (x.pOut + (i + 1) * m) ((x.σ - (i + 1)) * m) := by
    rw [show (x.σ - i) * m = m + (x.σ - (i + 1)) * m by
      rw [show x.σ - i = 1 + (x.σ - (i + 1)) by wr_omega, Nat.add_mul, one_mul]]
    rw [cm_free_split, show x.pOut + i * m + m = x.pOut + (i + 1) * m by
      rw [Nat.add_mul, one_mul]; wr_omega]
  have hrow_fit : x.pOut + i * m + m < 2 ^ w := by
    have h1 : (i + 1) * m ≤ x.σ * m := Nat.mul_le_mul_right m (by wr_omega)
    have h2 : i * m + m = (i + 1) * m := by rw [Nat.add_mul, one_mul]
    wr_omega
  sep_apply hout_split
  sep_step; subst rowOut
  sep_step from (⟨x.S, x.R, x.hR, x.hCyl, side, hside_len, x.pTab, x.pT0, x.pT1, x.pT2,
    x.pLab, x.pLabC, x.pPO, x.pPD, x.pFace, x.pBase, x.pEC, x.pIsN, pScan,
    x.pOut + i * m⟩ : L131MaskRowInput)
  have hrow_merge :
      Assn.list x.pOut (List.flatten (sides.map fun sd => l131MaskRow x.R m sd)) *
      Assn.list (x.pOut + i * m) (l131MaskRow x.R m side) =
      Assn.list x.pOut (List.flatten ((sides ++ [side]).map fun sd => l131MaskRow x.R m sd)) := by
    rw [cm_flatten_mask_append, Assn.list_append, cm_flatten_mask_length, hsides_len]
  sep_apply hrow_merge
  -- Step 7: zero `pPos[0 .. ps_i.length)` and `pTrOut[0 .. ps_i.length)`
  have hpack_z1 := cmPack_eq (
    Assn.list x.pTab tabDesc *
    Assn.list x.pT0 t0 * Assn.list x.pT1 t1 * Assn.list x.pT2 t2 *
    Assn.list x.pLab labTbl * Assn.list x.pPO poTbl * Assn.list x.pFace faceTbl *
    Assn.list x.pBase baseTbl * Assn.list x.pEC ecTbl * Assn.list x.pIsN isNTbl *
    Assn.list x.pC (encodeCycles Cs) * Assn.list x.buf starts * Assn.list pTD td.words *
    Assn.free (pPos + ps_i.length) (len_i - ps_i.length) *
    Assn.free (pPos + len_i) (encLen - len_i) *
    Assn.free (pTrOut + ps_i.length) (len_i - ps_i.length) *
    Assn.free (pTrOut + len_i) (encLen - len_i) *
    Assn.list pOnC (cycleMarkArray M'.toMap Γ_i) *
    Assn.list pScan side * Assn.block (pScan + M'.F) M'.F *
    Assn.list x.pOut (List.flatten ((sides ++ [side]).map fun sd => l131MaskRow x.R m sd)) *
    Assn.free (x.pOut + (i + 1) * m) ((x.σ - (i + 1)) * m) *
    Assn.free (x.buf + space) x.rem)
  sep_apply hpack_z1
  have hps_init : Assn.list pPos ps_i = Assn.list pPos (List.replicate 0 0 ++ ps_i.drop 0) := by simp
  have htr_init : Assn.list pTrOut (Γ_i.map Fin.val) =
      Assn.list pTrOut (List.replicate 0 0 ++ (Γ_i.map Fin.val).drop 0) := by simp
  sep_apply hps_init
  sep_apply htr_init
  have hΓm_len : (Γ_i.map Fin.val).length = ps_i.length := by rw [List.length_map, hΓ_len]
  sep_for (fun j =>
    ⟨[x.pTab, x.pC, x.σ, m, x.R.center, x.pOut, x.buf,
      x.pT0, x.pT1, x.pT2, x.pLab, M'.F, x.pPO, x.pFace, x.pBase, x.pEC, x.pIsN,
      sFlag, encLen, pTD, pPos, pTrOut, pOnC, pScan, 3 * M'.F, x.σ + 6,
      i, st_i, len_i, x.pC + st_i + 1, x.pC + st_i + 1 + len_i + 1, ps_i.length, 0,
      x.pOut + i * m, j],
     j ≤ ps_i.length,
     11 * (ps_i.length - j) + 45 * M'.F + (x.σ - (i + 1)) * stepC + 15 * (x.σ + 6) + 75,
     [cmPack _,
      Assn.list pPos (List.replicate j 0 ++ ps_i.drop j),
      Assn.list pTrOut (List.replicate j 0 ++ (Γ_i.map Fin.val).drop j)]⟩)
  · have hj : j < ps_i.length := by wr_omega
    have h1 := cm_zero_list_step (l := ps_i) (j := j) hj
    have h2 := cm_zero_list_step (l := Γ_i.map Fin.val) (j := j) (by rw [hΓm_len]; exact hj)
    have hl1 : (List.replicate j 0 ++ ps_i.drop j).length = ps_i.length := by simp; wr_omega
    have hl2 : (List.replicate j 0 ++ (Γ_i.map Fin.val).drop j).length = ps_i.length := by
      simp [hΓm_len]; wr_omega
    sep_step
    sep_step
  · have hps_eq : (nodePositionsNat td.isNode (x.C ciFin).verts (x.C ciFin).verts.length).length =
        ps_i.length := rfl
    have hps_done : List.replicate ps_i.length 0 ++ ps_i.drop ps_i.length =
        List.replicate ps_i.length 0 := by simp
    have htr_done : List.replicate ps_i.length 0 ++ (Γ_i.map Fin.val).drop ps_i.length =
        List.replicate ps_i.length 0 := by simp [hΓm_len]
    rw [hps_eq, hps_done, htr_done]
    sep_apply hpack_z1.symm
    have hpos_restore :
        Assn.list pPos (List.replicate ps_i.length 0) *
        Assn.free (pPos + ps_i.length) (len_i - ps_i.length) *
        Assn.free (pPos + len_i) (encLen - len_i) = Assn.free pPos encLen := by
      change Assn.free pPos ps_i.length * _ * _ = _
      rw [← cm_free_split, Nat.add_sub_of_le hps_le, ← cm_free_split, Nat.add_sub_of_le hlen_le]
    have htr_restore :
        Assn.list pTrOut (List.replicate ps_i.length 0) *
        Assn.free (pTrOut + ps_i.length) (len_i - ps_i.length) *
        Assn.free (pTrOut + len_i) (encLen - len_i) = Assn.free pTrOut encLen := by
      change Assn.free pTrOut ps_i.length * _ * _ = _
      rw [← cm_free_split, Nat.add_sub_of_le hps_le, ← cm_free_split, Nat.add_sub_of_le hlen_le]
    sep_apply hpos_restore
    sep_apply htr_restore
    sep_apply cm_side_merge_block (show pScan = pOnC + M'.F from rfl) honC_len hside_len
    have hpack_z2 := cmPack_eq (
      Assn.list x.pTab tabDesc *
      Assn.list x.pT0 t0 * Assn.list x.pT1 t1 * Assn.list x.pT2 t2 *
      Assn.list x.pLab labTbl * Assn.list x.pPO poTbl * Assn.list x.pFace faceTbl *
      Assn.list x.pBase baseTbl * Assn.list x.pEC ecTbl * Assn.list x.pIsN isNTbl *
      Assn.list x.pC (encodeCycles Cs) * Assn.list x.buf starts * Assn.list pTD td.words *
      Assn.free pPos encLen * Assn.free pTrOut encLen *
      Assn.list x.pOut (List.flatten ((sides ++ [side]).map fun sd => l131MaskRow x.R m sd)) *
      Assn.free (x.pOut + (i + 1) * m) ((x.σ - (i + 1)) * m) *
      Assn.free (x.buf + space) x.rem)
    sep_apply hpack_z2
    apply cm_unpack_block (a := pOnC) (n := 3 * M'.F)
    intro xs3 hxs3_len
    have hxs3_init : Assn.list pOnC xs3 = Assn.list pOnC (List.replicate 0 0 ++ xs3.drop 0) := by simp
    sep_apply hxs3_init
    -- Step 8: zero `pOnC[0 .. 3 * M'.F)`
    sep_for (fun j =>
      ⟨[x.pTab, x.pC, x.σ, m, x.R.center, x.pOut, x.buf,
        x.pT0, x.pT1, x.pT2, x.pLab, M'.F, x.pPO, x.pFace, x.pBase, x.pEC, x.pIsN,
        sFlag, encLen, pTD, pPos, pTrOut, pOnC, pScan, 3 * M'.F, x.σ + 6,
        i, st_i, len_i, x.pC + st_i + 1, x.pC + st_i + 1 + len_i + 1, ps_i.length, 0,
        x.pOut + i * m, j],
       j ≤ 3 * M'.F,
       6 * (3 * M'.F - j) + (x.σ - (i + 1)) * stepC + 15 * (x.σ + 6) + 55,
       [cmPack _, Assn.list pOnC (List.replicate j 0 ++ xs3.drop j)]⟩)
    · have hj : j < 3 * M'.F := by wr_omega
      have h1 := cm_zero_list_step (l := xs3) (j := j) (by wr_omega)
      have hl1 : (List.replicate j 0 ++ xs3.drop j).length = 3 * M'.F := by simp [hxs3_len]; wr_omega
      sep_step
    · have hxs3_done : List.replicate (3 * M'.F) 0 ++ xs3.drop (3 * M'.F) =
          List.replicate (3 * M'.F) 0 := by simp [hxs3_len]
      rw [hxs3_done]
      sep_apply hpack_z2.symm
      have honC_split : Assn.list pOnC (List.replicate (3 * M'.F) 0) =
          Assn.free pOnC M'.F * Assn.free pScan (2 * M'.F) := by
        change Assn.free pOnC (3 * M'.F) = _
        rw [show 3 * M'.F = M'.F + 2 * M'.F by wr_omega, cm_free_split]
      sep_apply honC_split
      have hinv_next : cmLoopInvP x (i + 1) (sides ++ [side]) := by
        refine ⟨by wr_omega, by simp [hsides_len], fun k hk => ?_⟩
        by_cases hki : k < i
        · obtain ⟨hkσ, Γ, hΓ, hside_k⟩ := hsides_ok k hki
          refine ⟨hkσ, Γ, hΓ, ?_⟩
          rw [List.getD_eq_getElem _ _ (by simp [hsides_len]; wr_omega),
            List.getElem_append_left (by wr_omega : k < sides.length)]
          rwa [List.getD_eq_getElem _ _ (by wr_omega : k < sides.length)] at hside_k
        · have hkeq : k = i := by wr_omega
          subst hkeq
          refine ⟨hi, Γ_i, hΓ_i, ?_⟩
          rw [List.getD_eq_getElem _ _ (by simp [hsides_len]),
            List.getElem_append_right (by wr_omega : sides.length ≤ k)]
          simpa only [hsides_len, Nat.sub_self, List.getElem_cons_zero] using h
      rw [show (⌜Outcome.normal = Outcome.normal⌝ : Assn) = 1 by simp, one_mul]
      refine le_trans ?_ (Assn.le_mul_gc _)
      refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ (sides ++ [side], st_i, len_i,
        x.pC + st_i + 1, x.pC + st_i + 1 + len_i + 1, ps_i.length, 0,
        x.pOut + i * m, 3 * M'.F)) le_rfl)
      have hcr : $ (6 * (3 * (M'.F : ℤ) - ↑(3 * M'.F)) + ((x.σ : ℤ) - ((i : ℤ) + 1)) * (stepC : ℤ) +
          15 * ((x.σ : ℤ) + 6) + 55) =
          $ (((x.σ : ℤ) - ↑(i + 1)) * (stepC : ℤ) + 15 * ((x.σ : ℤ) + 6) + 40) * $ (15 : ℤ) := by
        rw [← Assn.credits_add]; congr 1; push_cast; wr_omega
      rw [hcr]
      have hgc : ($ (15 : ℤ) : Assn) ≤ Assn.gc := Assn.credits_le_gc (by wr_omega)
      refine le_trans ?_ (Assn.mul_le_mul_of_le le_rfl hgc)
      rw [mul_assoc, mul_comm ($ (15 : ℤ)), ← mul_assoc]
      refine Assn.mul_le_mul_of_le ?_ le_rfl
      conv_rhs => rw [mul_assoc]
      refine Assn.le_pure_mul ⟨rfl, hinv_next⟩ ?_
      apply le_of_eq
      simp only [List.prod_cons, List.prod_nil, mul_one]
      ac_rfl
  · have hbud := cm_iter_budget (F' := M'.F) (m := m) hlen_le hps_le
    have hps_eq : (nodePositionsNat td.isNode (x.C ciFin).verts (x.C ciFin).verts.length).length =
        ps_i.length := rfl
    have hstep_z : ((x.σ : ℤ) - (i : ℤ)) * (stepC : ℤ) =
        (stepC : ℤ) + ((x.σ : ℤ) - ((i : ℤ) + 1)) * (stepC : ℤ) := by ring
    dsimp only [stepC, cmStepCost, len_i, m, M', encLen, Cs] at hbud hstep_z ⊢
    rw [hps_eq, hΓ_len, Nat.sub_zero]
    have hbud_z : ((traceGndFromDescCost (x.C ciFin).verts.length +
        markCycleFlagsCost ps_i.length + traceSideScanCost (l131PinMap x.R).F +
        2 * (l131PinMap x.R).F + l131MaskRowCost x.S.graph.m +
        20 * ps_i.length + 45 * (l131PinMap x.R).F + 140 : ℕ) : ℤ) ≤
        ((550 * ((l131PinMap x.R).F + x.S.graph.m + (encodeCycles (List.ofFn x.C)).length + 1) : ℕ) : ℤ) :=
      Nat.cast_le.mpr hbud
    push_cast at hbud_z hstep_z ⊢
    wr_omega

end MinorDecomp.Wall
