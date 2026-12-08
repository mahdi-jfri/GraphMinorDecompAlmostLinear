module

public import MinorDecomp.Nest.L107ChildHostProcs
public import MinorDecomp.Nest.L107ChildPrepSpecs
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook
set_option fastArith false

/-!
# W4: Deterministic Host Fill (`L107ChildHostProg`)

Top-level verified deterministic Word-RAM procedure `l107ChildHostFillWords` implementing the
kind-generic W4 contract `l107ChildHostFillSpec w` (`MinorDecomp/Nest/L107ChildPrepSpecs.lean`) for
any number of openings `k` and any rendition `H`. Uses a scratch hole-lookup table so the total
running time is `O(H.encode.length + (k + 1) * (G.n + G.m) + 1)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

/-! ## 0. Ownership and scratch helpers -/

private lemma l107p_assnSepFin_eq_listArray {k : ℕ} (ptrs : Fin k → ℕ) (lists : Fin k → List ℕ) :
    assnSepFin (fun o => Assn.list (ptrs o) (lists o)) =
      l107HostListArray (List.ofFn ptrs) (List.ofFn lists) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [assnSepFin, l107HostListArray, List.ofFn_succ, List.foldr_cons,
      List.zip_cons_cons, List.map_cons, List.prod_cons]
    exact congrArg (Assn.list (ptrs 0) (lists 0) * ·)
      (ih (fun i => ptrs i.succ) (fun i => lists i.succ))

private lemma l107p_hostScr_merge (scrP nc scrLen : ℕ) (hle : nc ≤ scrLen)
    (hm : List ℕ) (hhm : hm.length = nc) :
    Assn.list scrP hm * Assn.free (scrP + nc) (scrLen - nc) ≤ Assn.block scrP scrLen := by
  calc Assn.list scrP hm * Assn.free (scrP + nc) (scrLen - nc)
      ≤ Assn.block scrP nc * Assn.block (scrP + nc) (scrLen - nc) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block hhm) (Assn.free_le_block _ _)
    _ = Assn.block scrP (nc + (scrLen - nc)) := (Assn.block_add _ _ _).symm
    _ = Assn.block scrP scrLen := by congr 1; wr_omega

/-! ## 1. `l107ChildHostFillWords` (W4 top-level) -/

@[expose] public section

/-- Emit the filled host rendition `(l107ChildHostRend G H hout_lt hole Vh Eh Vf Ef).encode` at
`dst` for any number of openings `k`, returning its encoded length. -/
wram_def l107ChildHostFillWords (copyP buildHoleMapP emitMapP emitCellP : ℕ)
    (nOpenings, hostPtr, hostLen, holesPtr, vListPtrs, vListLens, eListPtrs, eListLens,
      vfPtr, vfLen, efPtr, efLen, dst, scrP) {
  F := mem[hostPtr]
  f4 := F + F + F + F
  nc := mem[hostPtr + (2 + f4)]
  tmp0 := buildHoleMapP(nOpenings, holesPtr, scrP)
  dstPos := emitMapP(hostPtr, dst)
  srcPos := hostPtr + (3 + f4)
  for i in 0 .. nc {
    pLen := mem[srcPos]
    vOff := srcPos + 1 + pLen
    vLen := mem[vOff]
    eOff := vOff + 1 + vLen
    eLen := mem[eOff]
    fOff := eOff + 1 + eLen
    cFace := mem[fOff]
    cLen := fOff + 1 - srcPos
    dstPos := emitCellP(vListPtrs, vListLens, eListPtrs, eListLens, scrP,
      srcPos, pLen, cLen, cFace, dstPos, i)
    srcPos := srcPos + cLen
    live := 0
  }
  mem[dstPos] := 0
  mem[dstPos + 1] := vfLen
  tmp := copyP(vfPtr, dstPos + 2, vfLen)
  dstPos := dstPos + 2 + vfLen
  mem[dstPos] := efLen
  tmp := copyP(efPtr, dstPos + 1, efLen)
  dstPos := dstPos + 1 + efLen
  mem[dstPos] := F + 2
  ctr := mem[hostPtr + (hostLen - 1)]
  mem[dstPos + 1] := ctr
  dstPos := dstPos + 2
  return dstPos - dst
}

end

set_option maxHeartbeats 2000000 in
/-- `l107ChildHostFillWords` meets the kind-generic W4 contract `l107ChildHostFillSpec w`. -/
public theorem l107ChildHostFill_meets {w : ℕ} {p : Program}
    {f copyP buildHoleMapP emitMapP emitCellP : ℕ}
    (hp : p.procs[f]? = some (l107ChildHostFillWords copyP buildHoleMapP emitMapP emitCellP))
    (hCopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hMapHole : Meets w p buildHoleMapP ((l107HostBuildHoleMapSpec w).withCost fun s _ =>
      l107HostBuildHoleMapCost s.k))
    (hMap : Meets w p emitMapP ((l107HostEmitMapAndHdrSpec w).withCost fun s _ =>
      l107HostEmitMapAndHdrCost s.H.map.F))
    (hCell : Meets w p emitCellP ((l107HostEmitOneCellSpec w).withCost fun s _ =>
      l107HostEmitOneCellCost s.H.cells[s.i].encode.length
        (l107HostOutCell s.G s.H s.hole s.Vh s.Eh s.i).encode.length)) :
    Meets w p f (l107ChildHostFillSpec w) := by
  sep_enter s with hcap hw2 hF4 hnc1 hpHost hpHoles hpVPtrs hpVLens hpEPtrs hpELens
    hVEBnd hpVf hpEf hpDst hpScr
  rcases s with ⟨G, H, hout_lt, k, hole, hinj, Vh, Eh, Vf, Ef, dstCap, vPtrs, ePtrs⟩
  dsimp only [l107ChildHostFillCost, l107ChildHostFillScratch] at *
  have hw4 : 4 < 2 ^ w := by wr_omega
  have hk_le_nc : k ≤ H.cells.length := by
    have hcard := Fintype.card_le_of_injective hole hinj
    simpa using hcard
  have hmLen : H.map.encode.length = 1 + 4 * H.map.F := l107HostMap_encode_len H.map
  have hhLen : H.encode.length = 4 + 4 * H.map.F + (H.cells.flatMap Cell.encode).length :=
    l107Host_encode_len H
  have hnc_le : H.cells.length ≤ (H.cells.flatMap Cell.encode).length :=
    l107Host_cells_length_le_flatMap H.cells
  let scrLen := 16 * (H.encode.length + k + 1)
  have hnc_le_scr : H.cells.length ≤ scrLen := by dsimp only [scrLen]; wr_omega
  let holesL := List.ofFn fun o : Fin k => (hole o).1
  let vLists := List.ofFn fun o : Fin k => l107ChildSetList G.n (Vh o)
  let eLists := List.ofFn fun o : Fin k => l107ChildSetList G.m (Eh o)
  let vLens := vLists.map List.length
  let eLens := eLists.map List.length
  let vPtrsL := List.ofFn vPtrs
  let ePtrsL := List.ofFn ePtrs
  let vf := l107ChildSetList G.n Vf
  let ef := l107ChildSetList G.m Ef
  let outR := l107ChildHostRend G H hout_lt hole Vh Eh Vf Ef
  let newCells : List Cell := List.ofFn fun i : Fin H.cells.length =>
    l107HostOutCell G H hole Vh Eh i
  let freeCell : Cell := ⟨[], vf, ef, H.map.F + 2⟩
  let M' := l107ChildAddLoopMap H.map ⟨H.outer, hout_lt⟩
  have hM'_len : M'.encode.length = H.map.encode.length + 16 := by
    simp [M', l107HostMap_encode_len, l107ChildAddLoopMap_F]; wr_omega
  have hout_enc : outR.encode =
      (M'.encode ++ [H.outer, H.cells.length + 1]) ++
      newCells.flatMap Cell.encode ++ (freeCell.encode ++ [H.center]) := by
    dsimp only [outR, M', newCells, freeCell, l107HostOutCell, vf, ef]
    simp only [Rendition.encode, l107ChildHostRend, l107ChildHostCells, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, List.length_append,
      List.length_ofFn, List.length_cons, List.length_nil, List.cons_append, List.append_assoc,
      Nat.zero_add]
    rfl
  have hfree_len : freeCell.encode.length = 4 + vf.length + ef.length := by
    simp [freeCell, Cell.encode, encList]; wr_omega
  have hvf_le : vf.length ≤ G.n := l107ChildSetList_length_le _ _
  have hef_le : ef.length ≤ G.m := l107ChildSetList_length_le _ _
  have hout_len_le : outR.encode.length ≤
      H.encode.length + 16 + k * (G.n + G.m) + G.n + G.m + 4 :=
    l107ChildHostRend_encode_length_le (G := G) hout_lt hole Vh Eh Vf Ef
  have hcap' : outR.encode.length ≤ dstCap := hcap
  have hout_len_eq : outR.encode.length =
      (H.map.encode.length + 18) + (newCells.flatMap Cell.encode).length + (5 + vf.length + ef.length) := by
    rw [hout_enc]; simp [hM'_len, hfree_len]; wr_omega
  have hpDst_out : dstP + outR.encode.length < 2 ^ w := by wr_omega
  have hF_g : H.encode.getD 0 0 = H.map.F := by rw [l107HostMap_split H]; rfl
  have hnc_g : H.encode.getD (2 + 4 * H.map.F) 0 = H.cells.length := by
    rw [l107HostMap_split H]
    simp only [List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
    rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
    rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
    rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
    rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
    simp only [List.length_singleton, List.length_ofFn]
    rw [show 2 + 4 * H.map.F - 1 - H.map.F - H.map.F - H.map.F - H.map.F = 1 by wr_omega]
    rfl
  have hctr_g : H.encode.getD (H.encode.length - 1) 0 = H.center := by
    rw [l107HostMap_split H]
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp only [List.length_append, List.length_ofFn, List.length_cons,
      List.length_nil]
    rw [show 1 + H.map.F + H.map.F + H.map.F + H.map.F + 2 + (H.cells.flatMap Cell.encode).length + 1 - 1 -
        (1 + H.map.F + H.map.F + H.map.F + H.map.F + 2 + (H.cells.flatMap Cell.encode).length) = 0 by wr_omega]
    rfl
  have hvLens_eq : (List.ofFn fun o : Fin k => (l107ChildSetList G.n (Vh o)).length) = vLens := by
    simp [vLens, vLists, List.map_ofFn, Function.comp_def]
  have heLens_eq : (List.ofFn fun o : Fin k => (l107ChildSetList G.m (Eh o)).length) = eLens := by
    simp [eLens, eLists, List.map_ofFn, Function.comp_def]
  have hvArr_eq := l107p_assnSepFin_eq_listArray vPtrs (fun o => l107ChildSetList G.n (Vh o))
  have heArr_eq := l107p_assnSepFin_eq_listArray ePtrs (fun o => l107ChildSetList G.m (Eh o))
  have hdst_cap_split : Assn.free dstP dstCap =
      Assn.free dstP outR.encode.length *
      Assn.free (dstP + outR.encode.length) (dstCap - outR.encode.length) := by
    have h := Assn.free_add' dstP outR.encode.length (dstCap - outR.encode.length)
    rwa [show outR.encode.length + (dstCap - outR.encode.length) = dstCap by wr_omega] at h
  have hdst_init : Assn.free dstP outR.encode.length =
      Assn.free dstP (H.map.encode.length + 18) *
      Assn.free (dstP + (H.map.encode.length + 18)) (newCells.flatMap Cell.encode).length *
      Assn.free (dstP + (H.map.encode.length + 18) + (newCells.flatMap Cell.encode).length)
        (5 + vf.length + ef.length) := by
    rw [hout_len_eq, Assn.free_add', Assn.free_add']
    exact congrArg₂ (· * ·) rfl (congrArg (Assn.free · _) (by wr_omega))
  have hscr_split : Assn.free scrP scrLen =
      Assn.free scrP H.cells.length *
      Assn.free (scrP + H.cells.length) (scrLen - H.cells.length) := by
    have h := Assn.free_add' scrP H.cells.length (scrLen - H.cells.length)
    rwa [show H.cells.length + (scrLen - H.cells.length) = scrLen by wr_omega] at h
  rw [hvLens_eq, heLens_eq]
  sep_apply hvArr_eq; sep_apply heArr_eq
  sep_apply hdst_cap_split; sep_apply hdst_init; sep_apply hscr_split
  sep_step; (try subst F); rw [← List.getD_eq_getElem H.encode 0 (by wr_omega), hF_g]
  sep_step; (try subst f4); rw [show H.map.F + H.map.F + H.map.F + H.map.F = 4 * H.map.F by wr_omega]
  sep_step; (try subst nc); rw [← List.getD_eq_getElem H.encode 0 (by wr_omega), hnc_g]
  sep_step from (⟨H.cells.length, k, hole, hinj⟩ : L107HostBuildHoleMapInput)
  sep_step from (⟨H, hout_lt⟩ : L107HostEmitMapInput)
  (try subst dstPos)
  sep_step; (try subst srcPos)
  have hH_split3 : Assn.list hostP H.encode =
      Assn.list hostP (H.map.encode ++ [H.outer, H.cells.length]) *
      Assn.list (hostP + (3 + 4 * H.map.F)) (H.cells.flatMap Cell.encode) *
      Assn.list (hostP + (3 + 4 * H.map.F) + (H.cells.flatMap Cell.encode).length) [H.center] := by
    conv_lhs => unfold Rendition.encode
    rw [show H.outer :: H.cells.length :: H.cells.flatMap Cell.encode =
        [H.outer, H.cells.length] ++ H.cells.flatMap Cell.encode from rfl,
      ← List.append_assoc, Assn.list_append, Assn.list_append]
    simp only [List.length_append, List.length_cons, List.length_nil, hmLen]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (congrArg (Assn.list · _) (by wr_omega)))
      (congrArg (Assn.list · _) (by wr_omega))
  sep_apply hH_split3
  let srcPref : ℕ → List ℕ := fun i => (H.cells.take i).flatMap Cell.encode
  let srcSuff : ℕ → List ℕ := fun i => (H.cells.drop i).flatMap Cell.encode
  let dstPref : ℕ → List ℕ := fun i => (newCells.take i).flatMap Cell.encode
  let dstSuff : ℕ → List ℕ := fun i => (newCells.drop i).flatMap Cell.encode
  have hcells_init : Assn.list (hostP + (3 + 4 * H.map.F)) (H.cells.flatMap Cell.encode) =
      Assn.list (hostP + (3 + 4 * H.map.F)) (srcPref 0) *
      Assn.list (hostP + (3 + 4 * H.map.F) + (srcPref 0).length) (srcSuff 0) := by
    simp [srcPref, srcSuff]
  have hdstC_init : Assn.free (dstP + (H.map.encode.length + 18)) (newCells.flatMap Cell.encode).length =
      Assn.list (dstP + (H.map.encode.length + 18)) (dstPref 0) *
      Assn.free (dstP + (H.map.encode.length + 18) + (dstPref 0).length) (dstSuff 0).length := by
    simp [dstPref, dstSuff]
  sep_apply hcells_init; sep_apply hdstC_init
  rw [show dstP + H.map.encode.length + 18 = dstP + (H.map.encode.length + 18) by wr_omega]
  have hsrcSuff0 : (srcSuff 0).length = (H.cells.flatMap Cell.encode).length := by simp [srcSuff]
  have hmul : (k + 1) * (G.n + G.m) = k * (G.n + G.m) + (G.n + G.m) := by ring
  have hdstSuff0_le : (dstSuff 0).length ≤
      (H.cells.flatMap Cell.encode).length + (k + 1) * (G.n + G.m) + 20 := by
    dsimp only [dstSuff]; rw [List.drop_zero]; wr_omega
  dsimp only [l107HostBuildHoleMapCost, l107HostEmitMapAndHdrCost]
  sep_for (fun i (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[k, hostP, H.encode.length, holesP, vPtrsP, vLensP, ePtrsP, eLensP,
      vfP, vf.length, efP, ef.length, dstP, scrP,
      H.map.F, 4 * H.map.F, H.cells.length, 0,
      dstP + (H.map.encode.length + 18) + (dstPref i).length,
      hostP + (3 + 4 * H.map.F) + (srcPref i).length, i,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1,
      st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2, 0, 0],
     i ≤ H.cells.length,
     100 * (srcSuff i).length + 40 * (dstSuff i).length + 40 * (vf.length + ef.length) + 120,
     [Assn.list hostP (H.map.encode ++ [H.outer, H.cells.length]),
      Assn.list (hostP + (3 + 4 * H.map.F)) (srcPref i),
      Assn.list (hostP + (3 + 4 * H.map.F) + (srcPref i).length) (srcSuff i),
      Assn.list (hostP + (3 + 4 * H.map.F) + (H.cells.flatMap Cell.encode).length) [H.center],
      Assn.list holesP holesL, Assn.list vPtrsP vPtrsL, Assn.list vLensP vLens,
      Assn.list ePtrsP ePtrsL, Assn.list eLensP eLens,
      Assn.list scrP (l107HostHoleMap hole),
      Assn.free (scrP + H.cells.length) (scrLen - H.cells.length),
      l107HostListArray vPtrsL vLists, l107HostListArray ePtrsL eLists,
      Assn.list vfP vf, Assn.list efP ef,
      Assn.list dstP (M'.encode ++ [H.outer, H.cells.length + 1]),
      Assn.list (dstP + (H.map.encode.length + 18)) (dstPref i),
      Assn.free (dstP + (H.map.encode.length + 18) + (dstPref i).length) (dstSuff i).length,
      Assn.free (dstP + (H.map.encode.length + 18) + (newCells.flatMap Cell.encode).length)
        (5 + vf.length + ef.length),
      Assn.free (dstP + outR.encode.length) (dstCap - outR.encode.length)]⟩) with st
  · have hi : i < H.cells.length := by wr_omega
    let fi : Fin H.cells.length := ⟨i, hi⟩
    let ci := H.cells[fi]
    let cOut := l107HostOutCell G H hole Vh Eh fi
    have hsrc_step : srcSuff i = ci.encode ++ srcSuff (i + 1) := by
      dsimp only [srcSuff, ci]; rw [List.drop_eq_getElem_cons hi, List.flatMap_cons]; rfl
    have hsrcP_step : srcPref (i + 1) = srcPref i ++ ci.encode := by
      dsimp only [srcPref, ci]; rw [List.take_succ_eq_append_getElem hi, List.flatMap_append, List.flatMap_singleton]; rfl
    have hdst_step : dstSuff i = cOut.encode ++ dstSuff (i + 1) := by
      dsimp only [dstSuff, newCells, cOut]
      rw [List.drop_eq_getElem_cons (by simp [hi]), List.flatMap_cons, List.getElem_ofFn]
    have hdstP_step : dstPref (i + 1) = dstPref i ++ cOut.encode := by
      dsimp only [dstPref, newCells, cOut]
      rw [List.take_succ_eq_append_getElem (by simp [hi]), List.flatMap_append,
        List.flatMap_singleton, List.getElem_ofFn]
    have hsrc_tot : (srcPref i).length + (srcSuff i).length = (H.cells.flatMap Cell.encode).length := by
      rw [← List.length_append]; dsimp only [srcPref, srcSuff]
      rw [← List.flatMap_append, List.take_append_drop]
    have hdst_tot : (dstPref i).length + (dstSuff i).length = (newCells.flatMap Cell.encode).length := by
      rw [← List.length_append]; dsimp only [dstPref, dstSuff]
      rw [← List.flatMap_append, List.take_append_drop]
    have hci_len : ci.encode.length = 4 + ci.ports.length + ci.verts.length + ci.edges.length := by
      simp [Cell.encode, encList]; wr_omega
    have hsrcS_len : (srcSuff i).length = ci.encode.length + (srcSuff (i + 1)).length := by
      rw [hsrc_step, List.length_append]
    have hdstS_len : (dstSuff i).length = cOut.encode.length + (dstSuff (i + 1)).length := by
      rw [hdst_step, List.length_append]
    have hci_eq_i : H.cells[fi].encode.length = ci.encode.length := rfl
    have hcOut_eq_i : (l107HostOutCell G H hole Vh Eh fi).encode.length = cOut.encode.length := rfl
    have hvPL : vPtrsL.length = k := by simp [vPtrsL]
    have hePL : ePtrsL.length = k := by simp [ePtrsL]
    have hsrc_unfold : Assn.list (hostP + (3 + 4 * H.map.F) + (srcPref i).length) (srcSuff i) =
        Assn.list (hostP + (3 + 4 * H.map.F) + (srcPref i).length) ci.encode *
        Assn.list (hostP + (3 + 4 * H.map.F) + (srcPref i).length + ci.encode.length) (srcSuff (i + 1)) := by
      rw [hsrc_step, Assn.list_append]
    have hdst_unfold : Assn.free (dstP + (H.map.encode.length + 18) + (dstPref i).length) (dstSuff i).length =
        Assn.free (dstP + (H.map.encode.length + 18) + (dstPref i).length) cOut.encode.length *
        Assn.free (dstP + (H.map.encode.length + 18) + (dstPref i).length + cOut.encode.length) (dstSuff (i + 1)).length := by
      rw [hdst_step, List.length_append, Assn.free_add']
    have hpL_g : ci.encode.getD 0 0 = ci.ports.length := rfl
    have hvL_g : ci.encode.getD (1 + ci.ports.length) 0 = ci.verts.length := by
      simp only [Cell.encode, encList, List.cons_append, List.append_assoc]
      rw [show 1 + ci.ports.length = ci.ports.length + 1 by wr_omega,
        List.getD_cons_succ, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; rfl
    have heL_g : ci.encode.getD (2 + ci.ports.length + ci.verts.length) 0 = ci.edges.length := by
      simp only [Cell.encode, encList, List.cons_append, List.append_assoc]
      rw [show 2 + ci.ports.length + ci.verts.length = (ci.ports.length + ci.verts.length + 1) + 1 by wr_omega,
        List.getD_cons_succ, List.getD_append_right _ _ _ _ (by wr_omega),
        show ci.ports.length + ci.verts.length + 1 - ci.ports.length = ci.verts.length + 1 by wr_omega,
        List.getD_cons_succ, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; rfl
    have hf_g : ci.encode.getD (3 + ci.ports.length + ci.verts.length + ci.edges.length) 0 = ci.face := by
      simp only [Cell.encode, encList, List.cons_append, List.append_assoc]
      rw [show 3 + ci.ports.length + ci.verts.length + ci.edges.length =
          (ci.ports.length + ci.verts.length + ci.edges.length + 2) + 1 by wr_omega,
        List.getD_cons_succ, List.getD_append_right _ _ _ _ (by wr_omega)]
      rw [show ci.ports.length + ci.verts.length + ci.edges.length + 2 - ci.ports.length =
          (ci.verts.length + ci.edges.length + 1) + 1 by wr_omega,
        List.getD_cons_succ, List.getD_append_right _ _ _ _ (by wr_omega)]
      rw [show ci.verts.length + ci.edges.length + 1 - ci.verts.length =
          ci.edges.length + 1 by wr_omega,
        List.getD_cons_succ, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; rfl
    have hvL_g' : ∀ idx, idx = 1 + ci.ports.length → ci.encode.getD idx 0 = ci.verts.length :=
      fun _ h => h ▸ hvL_g
    have heL_g' : ∀ idx, idx = 2 + ci.ports.length + ci.verts.length →
        ci.encode.getD idx 0 = ci.edges.length := fun _ h => h ▸ heL_g
    have hf_g' : ∀ idx, idx = 3 + ci.ports.length + ci.verts.length + ci.edges.length →
        ci.encode.getD idx 0 = ci.face := fun _ h => h ▸ hf_g
    sep_apply hsrc_unfold; sep_apply hdst_unfold
    sep_step; (try subst pLen); rw [← List.getD_eq_getElem ci.encode 0 (by wr_omega), hpL_g]
    sep_step; (try subst vOff)
    sep_step; (try subst vLen); rw [← List.getD_eq_getElem ci.encode 0 (by wr_omega), hvL_g' _ (by wr_omega)]
    sep_step; (try subst eOff)
    sep_step; (try subst eLen); rw [← List.getD_eq_getElem ci.encode 0 (by wr_omega), heL_g' _ (by wr_omega)]
    sep_step; (try subst fOff)
    sep_step; (try subst cFace); rw [← List.getD_eq_getElem ci.encode 0 (by wr_omega), hf_g' _ (by wr_omega)]
    sep_step; (try subst cLen)
    rw [show hostP + (3 + 4 * H.map.F) + (srcPref i).length + 1 + ci.ports.length + 1 + ci.verts.length + 1 + ci.edges.length + 1 -
        (hostP + (3 + 4 * H.map.F) + (srcPref i).length) = ci.encode.length by wr_omega]
    sep_step from (⟨G, H, k, hole, hinj, Vh, Eh, vPtrsL, ePtrsL, fi⟩ : L107HostEmitOneCellInput)
    (try subst dstPos)
    sep_step; (try subst srcPos)
    have hsrcP_merge :
        Assn.list (hostP + (3 + 4 * H.map.F)) (srcPref i) *
        Assn.list (hostP + (3 + 4 * H.map.F) + (srcPref i).length) ci.encode =
        Assn.list (hostP + (3 + 4 * H.map.F)) (srcPref (i + 1)) := by
      rw [hsrcP_step, Assn.list_append]
    have hdstP_merge :
        Assn.list (dstP + (H.map.encode.length + 18)) (dstPref i) *
        Assn.list (dstP + (H.map.encode.length + 18) + (dstPref i).length) cOut.encode =
        Assn.list (dstP + (H.map.encode.length + 18)) (dstPref (i + 1)) := by
      rw [hdstP_step, Assn.list_append]
    sep_apply hsrcP_merge; sep_apply hdstP_merge
    have hsrcLen_eq : (srcPref i).length + ci.encode.length = (srcPref (i + 1)).length := by
      rw [hsrcP_step, List.length_append]
    have hdstLen_eq : (dstPref i).length + cOut.encode.length = (dstPref (i + 1)).length := by
      rw [hdstP_step, List.length_append]
    rw [show hostP + (3 + 4 * H.map.F) + (srcPref i).length + ci.encode.length =
        hostP + (3 + 4 * H.map.F) + (srcPref (i + 1)).length by wr_omega,
      show dstP + (H.map.encode.length + 18) + (dstPref i).length + cOut.encode.length =
        dstP + (H.map.encode.length + 18) + (dstPref (i + 1)).length by wr_omega]
    dsimp only [l107HostEmitOneCellCost]
    sep_step
  · have hsrcP_full : srcPref H.cells.length = H.cells.flatMap Cell.encode := by
      simp [srcPref]
    have hsrcS_full : srcSuff H.cells.length = [] := by simp [srcSuff]
    have hdstP_full : dstPref H.cells.length = newCells.flatMap Cell.encode := by
      dsimp only [dstPref]; rw [List.take_of_length_le (by simp [newCells])]
    have hdstS_full : dstSuff H.cells.length = [] := by
      dsimp only [dstSuff]; rw [List.drop_eq_nil_of_le (by simp [newCells])]; rfl
    rw [hsrcP_full, hsrcS_full, hdstP_full, hdstS_full]
    simp only [Assn.list_nil, Assn.free_zero, List.length_nil]
    sep_apply hH_split3.symm
    let pFree := dstP + (H.map.encode.length + 18) + (newCells.flatMap Cell.encode).length
    have hfree_split : Assn.free pFree (5 + vf.length + ef.length) =
        Assn.list pFree [0, 0] *
        Assn.list (pFree + 2) (List.replicate vf.length 0) *
        Assn.list (pFree + 2 + vf.length) [0] *
        Assn.list (pFree + 2 + vf.length + 1) (List.replicate ef.length 0) *
        Assn.list (pFree + 2 + vf.length + 1 + ef.length) [0, 0] := by
      rw [show 5 + vf.length + ef.length = 2 + vf.length + 1 + ef.length + 2 by wr_omega]
      simp only [Assn.free_add']
      simp only [Assn.free]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl rfl)
        (congrArg (Assn.list · _) (by wr_omega))) (congrArg (Assn.list · _) (by wr_omega)))
        (congrArg (Assn.list · _) (by wr_omega))
    sep_apply hfree_split
    sep_step; sep_step
    sep_step from ((vf, List.replicate vf.length 0) : List ℕ × List ℕ)
    sep_step; (try subst dstPos); sep_step
    sep_step from ((ef, List.replicate ef.length 0) : List ℕ × List ℕ)
    sep_step; (try subst dstPos); sep_step
    sep_step; (try subst ctr); rw [← List.getD_eq_getElem H.encode 0 (by wr_omega), hctr_g]
    sep_step; sep_step; (try subst dstPos)
    have hdst_all :
        Assn.list dstP (M'.encode ++ [H.outer, H.cells.length + 1]) *
        Assn.list (dstP + (H.map.encode.length + 18)) (newCells.flatMap Cell.encode) *
        Assn.list pFree (([0, 0] : List ℕ).set 0 0 |>.set 1 vf.length) *
        Assn.list (pFree + 2) vf *
        Assn.list (pFree + 2 + vf.length) (([0] : List ℕ).set 0 ef.length) *
        Assn.list (pFree + 2 + vf.length + 1) ef *
        Assn.list (pFree + 2 + vf.length + 1 + ef.length) (([0, 0] : List ℕ).set 0 (H.map.F + 2) |>.set 1 H.center) =
        Assn.list dstP outR.encode := by
      rw [hout_enc]
      simp only [freeCell, Cell.encode, encList, List.cons_append, List.nil_append,
        List.append_assoc, Assn.list_append, Assn.list_cons, Assn.list_nil,
        List.set_cons_zero, List.set_cons_succ, List.length_nil, hM'_len, pFree, mul_one,
        mul_assoc]
      refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl
        (congrArg₂ (· * ·) (congrArg (Assn.list · _) (by wr_omega))
        (congrArg₂ (· * ·) (congrArg (· ↦ _) (by wr_omega))
        (congrArg₂ (· * ·) (congrArg (· ↦ _) (by wr_omega))
        (congrArg₂ (· * ·) (congrArg (Assn.list · _) (by wr_omega))
        (congrArg₂ (· * ·) (congrArg (· ↦ _) (by wr_omega))
        (congrArg₂ (· * ·) (congrArg (Assn.list · _) (by wr_omega))
        (congrArg₂ (· * ·) (congrArg (· ↦ _) (by wr_omega))
        (congrArg (· ↦ _) (by wr_omega)))))))))))
    sep_apply hdst_all
    sep_apply (l107p_hostScr_merge scrP H.cells.length scrLen hnc_le_scr
      (l107HostHoleMap hole) (by simp [l107HostHoleMap]))
    sep_apply hvArr_eq.symm
    sep_apply heArr_eq.symm
    sep_apply (show Assn.block scrP scrLen =
      Assn.block scrP (l107ChildHostFillScratch H.encode.length k) from rfl)
    rw [← hvLens_eq, ← heLens_eq]
    sep_step
    change _ = outR.encode.length; rw [hout_len_eq]; wr_omega

end MinorDecomp
