module

public import MinorDecomp.Society.LiftAlgoBridge
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Lemma 8.7 — Modular Phase 1–4 Word-RAM drivers (`LiftAlgoDrivers`)

This file implements and verifies the modular phase drivers composing the low-level Word-RAM
procedures of `LiftAlgoPhase1`, `LiftAlgoFrame`, `LiftAlgoFrame2`, and `LiftAlgoEmit` for
**Lemma 8.7 (Lifting through terminal partitions)** (Section 8):

1. `lift_fillOne`: fills an `n`-word array with `1` in `O(n + 1)` time.
2. `lift_phase1a`: locates `cH` in `R_J` and computes `extArr[0..k-1]` and `inHE[0..mJ-1]`.
3. `lift_phase1b`: builds `S_cap_algo.encode`, `capKind`, and `capOrig`.
4. `lift_phase2a`: computes `isRemV[0..nJ-1]` and `isMark[0..nCap-1]`.
5. `lift_phase2b`: computes `isOuter`, `notSurv`, BFS 1 (`CompΩ`), `isCompE`, and `t1Comp`.
6. `lift_phase3`: locates `f_in`, runs BFS 2 (`ReachIn`), builds `onW`/`repFlag`, finds a valid
   start `(v0, z_in)` (either on `Ω` or via BFS 3), rotates to `a`, and runs stack loop-erasure
   producing `(C_D, D_algo)` satisfying `AlgoCycleValid`.
7. `lift_phase4`: patches `cdT1`/`onCD`, runs BFS 4 (`SideOut`), compacts kept flags, emits
   `M_out_G`, non-vortex cells `ordCells_G`, and the vortex cell `c_new_G`, producing exact
   `R_G_algo.encode` at `outBuf`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Section 1: Heap/block helpers and `lift_fillOne` -/

theorem lift_free_eq_list (a n : ℕ) : Assn.free a n = Assn.list a (List.replicate n 0) := rfl

theorem lift_free_split (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

theorem lift_block_merge {a b n m : ℕ} (h : a + n = b) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  subst h; exact (Assn.block_add a n m).symm

theorem lift_block_of_pt {a v : ℕ} : (a ↦ v) ≤ Assn.block a 1 := by
  simpa using (Assn.list_le_block (a := a) (l := [v]) rfl)

theorem lift_list_le_block_eq {a : ℕ} {l : List ℕ} {n : ℕ} (h : l.length = n) :
    Assn.list a l ≤ Assn.block a n :=
  Assn.list_le_block h

theorem lift_set_append_drop {xs ys : List ℕ} {val pos m : ℕ}
    (hm : m < ys.length) (hpos : xs.length = pos) :
    (xs ++ ys.drop m).set pos val = (xs ++ [val]) ++ ys.drop (m + 1) := by
  rw [List.set_append_right _ _ (by wr_omega), show pos - xs.length = 0 by wr_omega,
    List.drop_eq_getElem_cons hm, List.set_cons_zero]
  simp [List.append_assoc]

/-- Fill `mem[p .. p + n - 1]` with `1` in `O(n + 1)` time. -/
wram_def lift_fillOne (p, n) {
  for i in 0 .. n {
    mem[p + i] := 1
  }
  return 0
}

def lift_fillOneSpec (w : ℕ) : Spec (List ℕ) where
  pre := fun xs args => ⨆ p : ℕ,
    ⌜args = [p, xs.length] ∧ p + xs.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list p xs
  post := fun xs args r => ⨆ p : ℕ,
    ⌜args = [p, xs.length] ∧ r = 0⌝ *
    Assn.list p (List.replicate xs.length 1)

theorem lift_fillOne_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some lift_fillOne) :
    Meets w prog f ((lift_fillOneSpec w).withCost fun xs _ => 30 * xs.length + 20) := by
  sep_enter xs with hfit hw1
  sep_for fun i => ⟨[p, xs.length, i], i ≤ xs.length, 20 * (xs.length - i) + 5,
      [Assn.list p (List.replicate i 1 ++ xs.drop i)]⟩
  · have hsucc : List.replicate (i + 1) 1 ++ xs.drop (i + 1) =
        (List.replicate i 1 ++ xs.drop i).set i 1 := by
      have hrl : (List.replicate i 1).length = i := List.length_replicate
      rw [list_set_one_at (by wr_omega) hrl, List.replicate_succ', List.append_assoc]
    rw [hsucc]; sep_run
  · have hdone : List.replicate xs.length 1 ++ xs.drop xs.length = List.replicate xs.length 1 := by
      rw [List.drop_of_length_le (le_refl _), List.append_nil]
    rw [hdone]; sep_run

/-! ## Section 2: `lift_phase1a` (locate `cH` and compute `extArr`, `inHE`) -/

/-- Phase 1a: locate the vortex cell `cH` in `R_J`, compute `inHE[0..mJ-1]` and `extArr[0..k-1]`,
store `[cHPtr, extArr, inHE]` at `out3`, and return `hp'`. -/
wram_def lift_phase1a (skipCellsP fillOneP markListP markExtOwnerP markExtPortsP : ℕ)
    (pJ, pPorts, pOVJ, pOEJ, pRJ, hp, out3) {
  nJ := mem[pJ]
  mJ := mem[pJ + 1]
  k := mem[pPorts]
  FJ := mem[pRJ]
  pNumC := pRJ + 2 + FJ + FJ + FJ + FJ
  numC := mem[pNumC]
  pCellsJ := pNumC + 1
  pCenter := skipCellsP(pCellsJ, numC)
  center := mem[pCenter]
  cHPtr := skipCellsP(pCellsJ, center)
  mC := mem[cHPtr]
  pHV := cHPtr + 1 + mC
  lvH := mem[pHV]
  pHE := pHV + 1 + lvH
  inC := hp
  inHV := inC + nJ
  inHE := inHV + nJ
  extArr := inHE + mJ
  hpEnd := extArr + k
  tmp := fillOneP(extArr, k)
  tmp := markListP(cHPtr, inC, 1)
  tmp := markListP(pHV, inHV, 1)
  tmp := markListP(pHE, inHE, 1)
  tmp := markExtOwnerP(pHE, pOEJ, extArr)
  tmp := markExtOwnerP(pHV, pOVJ, extArr)
  tmp := markExtPortsP(pPorts, inHV, inC, extArr)
  mem[out3] := cHPtr
  mem[out3 + 1] := extArr
  mem[out3 + 2] := inHE
  return hpEnd
}

def lift_phase1aSpec (w : ℕ) : Spec (LiftInputData × List ℕ) where
  pre := fun (D, out3_0) args =>
    ⨆ (pJ : ℕ) (pPorts : ℕ) (pOVJ : ℕ) (pOEJ : ℕ) (pRJ : ℕ) (hp : ℕ) (out3 : ℕ),
      ⌜args = [pJ, pPorts, pOVJ, pOEJ, pRJ, hp, out3] ∧
        D.IsValid ∧ out3_0.length = 3 ∧
        pJ + D.J.encode.length < 2 ^ w ∧
        pPorts + (encLists D.portsList).length < 2 ^ w ∧
        pOVJ + D.J.n < 2 ^ w ∧ pOEJ + D.J.m < 2 ^ w ∧
        pRJ + D.R_J.encode.length < 2 ^ w ∧
        hp + D.J.n + D.J.n + D.J.m + D.k < 2 ^ w ∧
        out3 + 3 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pJ D.J.encode * Assn.list pPorts (encLists D.portsList) *
      Assn.list pOVJ D.ownerVJ * Assn.list pOEJ D.ownerEJ *
      Assn.list pRJ D.R_J.encode *
      Assn.free hp (D.J.n + D.J.n + D.J.m + D.k) * Assn.list out3 out3_0
  post := fun (D, _out3_0) args ret =>
    ⨆ (pJ : ℕ) (pPorts : ℕ) (pOVJ : ℕ) (pOEJ : ℕ) (pRJ : ℕ) (hp : ℕ) (out3 : ℕ),
      let cHOff := 3 + 4 * D.R_J.map.F + ((D.R_J.cells.take D.R_J.center).flatMap Cell.encode).length
      let cHPtr := pRJ + cHOff
      let inHEPtr := hp + D.J.n + D.J.n
      let extPtr := inHEPtr + D.J.m
      let extArr := (List.range D.k).map fun i => if D.extFlag i then 1 else 0
      let inHE := markListFun D.cH.edges 1 (List.replicate D.J.m 0)
      ⌜args = [pJ, pPorts, pOVJ, pOEJ, pRJ, hp, out3] ∧
        ret = extPtr + D.k⌝ *
      Assn.list pJ D.J.encode * Assn.list pPorts (encLists D.portsList) *
      Assn.list pOVJ D.ownerVJ * Assn.list pOEJ D.ownerEJ *
      Assn.list pRJ D.R_J.encode *
      Assn.block hp (D.J.n + D.J.n) *
      Assn.list inHEPtr inHE * Assn.list extPtr extArr *
      Assn.list out3 [cHPtr, extPtr, inHEPtr]

set_option maxHeartbeats 1200000 in
theorem lift_phase1a_meets {w : ℕ} {prog : Program}
    {f skipCellsP fillOneP markListP markExtOwnerP markExtPortsP : ℕ}
    (hproc : prog.procs[f]? = some (lift_phase1a skipCellsP fillOneP markListP markExtOwnerP markExtPortsP))
    (hSkip : Meets w prog skipCellsP ((lift_skipCellsSpec w).withCost fun x _ => 80 * x.2.1 + 30))
    (hFill : Meets w prog fillOneP ((lift_fillOneSpec w).withCost fun xs _ => 30 * xs.length + 20))
    (hMark : Meets w prog markListP ((lift_markListSpec w).withCost fun x _ => 35 * x.1.length + 25))
    (hExtO : Meets w prog markExtOwnerP ((lift_markExtByOwnerSpec w).withCost fun x _ => 55 * x.1.length + 25))
    (hExtP : Meets w prog markExtPortsP ((lift_markExtByPortsSpec w).withCost fun x _ => 100 * (encLists x.1).length + 35)) :
    Meets w prog f ((lift_phase1aSpec w).withCost fun x _ =>
      160 * x.1.R_J.cells.length + 30 * x.1.k +
      90 * x.1.cH.encode.length + 100 * (encLists x.1.portsList).length + 450) := by
  sep_enter ⟨D, out3_0⟩ with hD hout3l hfitJ hfitP hfitOVJ hfitOEJ hfitRJ hfithp hfitOut hw1
  have hArr := hD.2.2.2.2.2.2.2.2.2.2
  have hcyl := hD.2.2.2.2.2.2.2.2.1
  have hcH_lt : D.R_J.center < D.R_J.cells.length := hcyl.1
  have hcH_eq : D.R_J.cells[D.R_J.center]'hcH_lt = D.cH := by
    unfold LiftInputData.cH; rw [List.getD_eq_getElem _ _ hcH_lt]
  have hcH_mem : D.cH ∈ D.R_J.cells := hcH_eq ▸ List.getElem_mem hcH_lt
  have hRJ_rend := hD.2.2.2.2.2.2.2.1
  have hcH_val := hRJ_rend.2.2.2.2.1 D.cH hcH_mem
  have hcH_edg := hRJ_rend.2.2.2.2.2.2.2.1 D.cH hcH_mem
  have hJenc : D.J.encode = [D.J.n, D.J.m] ++ liftFlatPairs D.J.edges := graph_encode_eq_liftFlatPairs D.J
  have hJlen : 2 ≤ D.J.encode.length := by rw [hJenc]; simp
  have hJ0 : D.J.encode[0]'(by wr_omega) = D.J.n := by simp [hJenc]
  have hJ1 : D.J.encode[1]'(by wr_omega) = D.J.m := by simp [hJenc]
  have hPlen : 0 < (encLists D.portsList).length := by simp [encLists]
  have hP0 : (encLists D.portsList)[0]'hPlen = D.k := by
    simp [encLists, hArr.1]
  have hRJ_parts : D.R_J.encode =
      ([D.R_J.map.F] ++ rendT0 D.R_J ++ rendT1 D.R_J ++ rendT2 D.R_J ++ rendLab D.R_J ++
       [D.R_J.outer, D.R_J.cells.length]) ++
      (D.R_J.cells.flatMap Cell.encode ++ [D.R_J.center]) := by
    rw [rendition_encode_parts]; simp only [List.append_assoc]
  have hRJ_pref_len : ([D.R_J.map.F] ++ rendT0 D.R_J ++ rendT1 D.R_J ++ rendT2 D.R_J ++ rendLab D.R_J ++
      [D.R_J.outer, D.R_J.cells.length]).length = 3 + 4 * D.R_J.map.F := by
    simp [rendT0_length, rendT1_length, rendT2_length, rendLab_length]; wr_omega
  have hRJ_len := rendition_encode_length_eq D.R_J
  have hRJ0 : D.R_J.encode[0]'(by wr_omega) = D.R_J.map.F := by simp [hRJ_parts]
  have hRJ_numC : D.R_J.encode[2 + 4 * D.R_J.map.F]'(by wr_omega) = D.R_J.cells.length := by
    rw [List.getElem_of_eq hRJ_parts, List.getElem_append_left (by wr_omega)]
    have hpref2 : [D.R_J.map.F] ++ rendT0 D.R_J ++ rendT1 D.R_J ++ rendT2 D.R_J ++ rendLab D.R_J ++
        [D.R_J.outer, D.R_J.cells.length] =
        ([D.R_J.map.F] ++ rendT0 D.R_J ++ rendT1 D.R_J ++ rendT2 D.R_J ++ rendLab D.R_J ++ [D.R_J.outer]) ++
        [D.R_J.cells.length] := by simp only [List.append_assoc]; rfl
    rw [List.getElem_of_eq hpref2, List.getElem_append_right]
    · simp [rendT0_length, rendT1_length, rendT2_length, rendLab_length]
    · simp [rendT0_length, rendT1_length, rendT2_length, rendLab_length]; wr_omega
  have hcH_split : D.R_J.cells.flatMap Cell.encode ++ [D.R_J.center] =
      (D.R_J.cells.take D.R_J.center).flatMap Cell.encode ++
      (encList D.cH.ports ++ (encList D.cH.verts ++ (encList D.cH.edges ++
        ([D.cH.face] ++ ((D.R_J.cells.drop (D.R_J.center + 1)).flatMap Cell.encode ++ [D.R_J.center]))))) := by
    have hcells : D.R_J.cells = D.R_J.cells.take D.R_J.center ++ D.cH :: D.R_J.cells.drop (D.R_J.center + 1) := by
      rw [← hcH_eq, ← List.drop_eq_getElem_cons hcH_lt, List.take_append_drop]
    conv_lhs => rw [hcells]
    simp only [List.flatMap_append, List.flatMap_cons, Cell.encode, List.append_assoc]
  have hcells_sub_len : ((D.R_J.cells.take D.R_J.center).flatMap Cell.encode).length + D.cH.encode.length ≤
      (D.R_J.cells.flatMap Cell.encode).length := by
    have hcells : D.R_J.cells = D.R_J.cells.take D.R_J.center ++ D.cH :: D.R_J.cells.drop (D.R_J.center + 1) := by
      rw [← hcH_eq, ← List.drop_eq_getElem_cons hcH_lt, List.take_append_drop]
    conv_rhs => rw [hcells, List.flatMap_append, List.flatMap_cons, List.length_append, List.length_append]
    wr_omega
  have hcH_enc_len : D.cH.encode.length = D.cH.ports.length + D.cH.verts.length + D.cH.edges.length + 4 := by
    simp [Cell.encode, encList]; wr_omega
  have hRJ_center_idx : D.R_J.encode[3 + 4 * D.R_J.map.F + (D.R_J.cells.flatMap Cell.encode).length]'(by wr_omega) = D.R_J.center := by
    rw [List.getElem_of_eq hRJ_parts, List.getElem_append_right (by wr_omega)]
    rw [List.getElem_append_right (by wr_omega)]
    simp
  -- Step through header reads & `skipCells` calls:
  sep_step -- nJ := mem[pJ]
  rw [hJ0] at hnJ; subst hnJ
  sep_step -- mJ := mem[pJ + 1]
  rw [hJ1] at hmJ; subst hmJ
  sep_step -- k := mem[pPorts]
  rw [hP0] at hk; subst hk
  sep_step -- FJ := mem[pRJ]
  rw [hRJ0] at hFJ; subst hFJ
  sep_step -- pNumC := ...
  subst hpNumC
  sep_step -- numC := mem[pNumC]
  have h4F : pRJ + 2 + D.R_J.map.F + D.R_J.map.F + D.R_J.map.F + D.R_J.map.F - pRJ = 2 + 4 * D.R_J.map.F := by wr_omega
  rw [show D.R_J.encode[D.R_J.map.F + D.R_J.map.F + D.R_J.map.F + D.R_J.map.F + 2]'(by wr_omega) = D.R_J.cells.length by
    simpa [show D.R_J.map.F + D.R_J.map.F + D.R_J.map.F + D.R_J.map.F + 2 = 2 + 4 * D.R_J.map.F by wr_omega] using hRJ_numC] at hnumC
  subst hnumC
  sep_step -- pCellsJ := pNumC + 1
  subst hpCellsJ
  -- Split `R_J.encode` into prefix and `cells ++ [center]`:
  sep_apply (congrArg (Assn.list pRJ) hRJ_parts)
  sep_apply Assn.list_append pRJ
    ([D.R_J.map.F] ++ rendT0 D.R_J ++ rendT1 D.R_J ++ rendT2 D.R_J ++ rendLab D.R_J ++
     [D.R_J.outer, D.R_J.cells.length])
    (D.R_J.cells.flatMap Cell.encode ++ [D.R_J.center])
  have hpCells_addr : pRJ + ([D.R_J.map.F] ++ rendT0 D.R_J ++ rendT1 D.R_J ++ rendT2 D.R_J ++ rendLab D.R_J ++
      [D.R_J.outer, D.R_J.cells.length]).length =
      pRJ + 2 + D.R_J.map.F + D.R_J.map.F + D.R_J.map.F + D.R_J.map.F + 1 := by
    rw [hRJ_pref_len]; wr_omega
  rw [hpCells_addr]
  -- Call 1: `skipCells(pCellsJ, numC)`:
  sep_step from (D.R_J.cells, D.R_J.cells.length, [D.R_J.center])
  focus
    rw [List.take_length] at hpCenter; subst hpCenter
    -- Read `center` from `[D.R_J.center]` at `pCellsJ + cellsEnc.length`:
    sep_apply Assn.list_append (pRJ + 2 + D.R_J.map.F + D.R_J.map.F + D.R_J.map.F + D.R_J.map.F + 1)
      (D.R_J.cells.flatMap Cell.encode) [D.R_J.center]
    sep_step -- center := mem[pCenter]
    subst hcenter
    sep_apply (Assn.list_append (pRJ + 2 + D.R_J.map.F + D.R_J.map.F + D.R_J.map.F + D.R_J.map.F + 1)
      (D.R_J.cells.flatMap Cell.encode) [D.R_J.center]).symm
    -- Call 2: `skipCells(pCellsJ, center)`:
    sep_step from (D.R_J.cells, D.R_J.center, [D.R_J.center])
    focus
      subst hcHPtr
      -- Split `cells ++ [center]` around `cH.ports`, `cH.verts`, `cH.edges`:
      sep_apply (congrArg (Assn.list (pRJ + 2 + D.R_J.map.F + D.R_J.map.F + D.R_J.map.F + D.R_J.map.F + 1)) hcH_split)
      sep_apply Assn.list_append (pRJ + 2 + D.R_J.map.F + D.R_J.map.F + D.R_J.map.F + D.R_J.map.F + 1)
        ((D.R_J.cells.take D.R_J.center).flatMap Cell.encode)
        (encList D.cH.ports ++ (encList D.cH.verts ++ (encList D.cH.edges ++
          ([D.cH.face] ++ ((D.R_J.cells.drop (D.R_J.center + 1)).flatMap Cell.encode ++ [D.R_J.center])))))
      wr_set pC := pRJ + 2 + D.R_J.map.F + D.R_J.map.F + D.R_J.map.F + D.R_J.map.F + 1 +
          ((D.R_J.cells.take D.R_J.center).flatMap Cell.encode).length
      sep_apply Assn.list_append pC (encList D.cH.ports)
        (encList D.cH.verts ++ (encList D.cH.edges ++
          ([D.cH.face] ++ ((D.R_J.cells.drop (D.R_J.center + 1)).flatMap Cell.encode ++ [D.R_J.center]))))
      sep_apply Assn.list_append (pC + (encList D.cH.ports).length) (encList D.cH.verts)
        (encList D.cH.edges ++ ([D.cH.face] ++ ((D.R_J.cells.drop (D.R_J.center + 1)).flatMap Cell.encode ++ [D.R_J.center])))
      sep_apply Assn.list_append (pC + (encList D.cH.ports).length + (encList D.cH.verts).length)
        (encList D.cH.edges) ([D.cH.face] ++ ((D.R_J.cells.drop (D.R_J.center + 1)).flatMap Cell.encode ++ [D.R_J.center]))
      have hlen_p : (encList D.cH.ports).length = D.cH.ports.length + 1 := by simp [encList]
      have hlen_v : (encList D.cH.verts).length = D.cH.verts.length + 1 := by simp [encList]
      have hlen_e : (encList D.cH.edges).length = D.cH.edges.length + 1 := by simp [encList]
      sep_step -- mC := mem[cHPtr]
      change mC = D.cH.ports.length at hmC; subst hmC
      sep_step -- pHV := cHPtr + 1 + mC
      have hpHV_eq : pC + 1 + D.cH.ports.length = pC + (encList D.cH.ports).length := by wr_omega
      rw [hpHV_eq] at hpHV; subst hpHV
      sep_step -- lvH := mem[pHV]
      change lvH = D.cH.verts.length at hlvH; subst hlvH
      sep_step -- pHE := pHV + 1 + lvH
      have hpHE_eq : pC + (encList D.cH.ports).length + 1 + D.cH.verts.length =
          pC + (encList D.cH.ports).length + (encList D.cH.verts).length := by wr_omega
      rw [hpHE_eq] at hpHE; subst hpHE
      sep_step -- inC := hp
      sep_step; subst hinHV
      sep_step; subst hinHE
      sep_step; subst hextArr
      sep_step; subst hhpEnd
      -- Split `Assn.free hp (nJ + nJ + mJ + k)` into 4 zeroed lists!
      sep_apply lift_free_split hp D.J.n (D.J.n + D.J.m + D.k)
      sep_apply lift_free_split (hp + D.J.n) D.J.n (D.J.m + D.k)
      sep_apply lift_free_split (hp + D.J.n + D.J.n) D.J.m D.k
      rw [lift_free_eq_list hp D.J.n, lift_free_eq_list (hp + D.J.n) D.J.n,
        lift_free_eq_list (hp + D.J.n + D.J.n) D.J.m,
        lift_free_eq_list (hp + D.J.n + D.J.n + D.J.m) D.k]
      -- Call `fillOne(extArr, k)`:
      sep_step from (List.replicate D.k 0)
      focus
        rw [List.length_replicate]
        -- Call `markListP(cHPtr, inC, 1)`:
        sep_step from (D.cH.ports, List.replicate D.J.n 0, 1)
        focus
          -- Call `markListP(pHV, inHV, 1)`:
          sep_step from (D.cH.verts, List.replicate D.J.n 0, 1)
          focus
            -- Call `markListP(pHE, inHE, 1)`:
            sep_step from (D.cH.edges, List.replicate D.J.m 0, 1)
            focus
              -- Call `markExtByOwner(pHE, pOEJ, extArr)`:
              have howEJ_le : ∀ e ∈ D.cH.edges, D.ownerEJ.getD e 0 ≤ D.k := by
                intro e he
                have he_lt : e < D.J.m := (hcH_edg e he).1
                rcases D.A_J.edge_cover ⟨e, he_lt⟩ with ⟨b, hb⟩ | ⟨i, g, hg⟩
                · have h0 := (hArr.2.2.2.2.2.2.2.2.2.1 ⟨e, he_lt⟩).1.mpr ⟨b, hb⟩; dsimp only at h0; wr_omega
                · have h0 := ((hArr.2.2.2.2.2.2.2.2.2.1 ⟨e, he_lt⟩).2 i).mpr ⟨g, hg⟩; dsimp only at h0; have := i.2; wr_omega
              have howVJ_le : ∀ v ∈ D.cH.verts, D.ownerVJ.getD v 0 ≤ D.k := by
                intro v hv
                have hv_lt : v < D.J.n := hcH_val.2.2.1 v hv
                by_cases hR : v ∈ D.R
                · have h0 := (hArr.2.2.2.2.2.1 v hv_lt).1.mpr hR; wr_omega
                · rcases D.A_J.vert_cover v hv_lt with hR' | ⟨i, x, hx, hxv⟩
                  · exact (hR hR').elim
                  · have h0 := ((hArr.2.2.2.2.2.1 v hv_lt).2 i).mpr ⟨hR, x, hx, hxv⟩; have := i.2; wr_omega
              sep_step from (D.cH.edges, D.ownerEJ, List.replicate D.k 1)
              focus
                -- Call `markExtByOwner(pHV, pOVJ, extArr)`:
                sep_step from (D.cH.verts, D.ownerVJ, markExtByOwnerFun D.cH.edges D.ownerEJ (List.replicate D.k 1))
                focus
                  -- Call `markExtByPorts(pPorts, inHV, inC, extArr)`:
                  have hps_lt : ∀ ps ∈ D.portsList, ∀ u ∈ ps, u < D.J.n := by
                    intro ps hps u hu
                    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hps
                    have hi' : i < D.k := hArr.1 ▸ hi
                    have hu_mem : u ∈ D.ports ⟨i, hi'⟩ := by
                      rw [← (hArr.2.1 ⟨i, hi'⟩).2, List.getD_eq_getElem _ _ hi]
                      exact List.mem_toFinset.mpr hu
                    exact D.A_J.R_lt u (D.A_J.ports_subset _ hu_mem)
                  sep_step from (D.portsList, markListFun D.cH.verts 1 (List.replicate D.J.n 0),
                    markListFun D.cH.ports 1 (List.replicate D.J.n 0),
                    markExtByOwnerFun D.cH.verts D.ownerVJ (markExtByOwnerFun D.cH.edges D.ownerEJ (List.replicate D.k 1)))
                  focus -- Reassemble `R_J.encode`!
                    sep_apply (Assn.list_append (pC + (encList D.cH.ports).length + (encList D.cH.verts).length)
                      (encList D.cH.edges) ([D.cH.face] ++ ((D.R_J.cells.drop (D.R_J.center + 1)).flatMap Cell.encode ++ [D.R_J.center]))).symm
                    sep_apply (Assn.list_append (pC + (encList D.cH.ports).length) (encList D.cH.verts)
                      (encList D.cH.edges ++ ([D.cH.face] ++ ((D.R_J.cells.drop (D.R_J.center + 1)).flatMap Cell.encode ++ [D.R_J.center])))).symm
                    sep_apply (Assn.list_append pC (encList D.cH.ports)
                      (encList D.cH.verts ++ (encList D.cH.edges ++
                        ([D.cH.face] ++ ((D.R_J.cells.drop (D.R_J.center + 1)).flatMap Cell.encode ++ [D.R_J.center]))))).symm
                    sep_apply (Assn.list_append (pRJ + 2 + D.R_J.map.F + D.R_J.map.F + D.R_J.map.F + D.R_J.map.F + 1)
                      ((D.R_J.cells.take D.R_J.center).flatMap Cell.encode)
                      (encList D.cH.ports ++ (encList D.cH.verts ++ (encList D.cH.edges ++
                        ([D.cH.face] ++ ((D.R_J.cells.drop (D.R_J.center + 1)).flatMap Cell.encode ++ [D.R_J.center])))))).symm
                    sep_apply (congrArg (Assn.list (pRJ + 2 + D.R_J.map.F + D.R_J.map.F + D.R_J.map.F + D.R_J.map.F + 1)) hcH_split.symm)
                    rw [← hpCells_addr]
                    sep_apply (Assn.list_append pRJ
                      ([D.R_J.map.F] ++ rendT0 D.R_J ++ rendT1 D.R_J ++ rendT2 D.R_J ++ rendLab D.R_J ++
                       [D.R_J.outer, D.R_J.cells.length])
                      (D.R_J.cells.flatMap Cell.encode ++ [D.R_J.center])).symm
                    sep_apply (congrArg (Assn.list pRJ) hRJ_parts.symm)
                    -- Rewrite `ext3` using `phase1_extArr_spec` and merge `inC, inHV` into `Assn.block hp (nJ + nJ)`:
                    have hext_eq := (phase1_extArr_spec D hD).1
                    sep_apply (congrArg (Assn.list (hp + D.J.n + D.J.n + D.J.m)) hext_eq)
                    sep_apply lift_list_le_block_eq (a := hp)
                      (l := markListFun D.cH.ports 1 (List.replicate D.J.n 0)) (n := D.J.n)
                      (by rw [markListFun_length, List.length_replicate])
                    sep_apply lift_list_le_block_eq (a := hp + D.J.n)
                      (l := markListFun D.cH.verts 1 (List.replicate D.J.n 0)) (n := D.J.n)
                      (by rw [markListFun_length, List.length_replicate])
                    sep_apply lift_block_merge (a := hp) (b := hp + D.J.n) (n := D.J.n) (m := D.J.n) rfl
                    have hout3_set : ((out3_0.set 0 pC).set 1 (hp + D.J.n + D.J.n + D.J.m)).set 2 (hp + D.J.n + D.J.n) =
                        [pC, hp + D.J.n + D.J.n + D.J.m, hp + D.J.n + D.J.n] := by
                      rcases List.length_eq_three.mp hout3l with ⟨a, b, c, rfl⟩; rfl
                    have hpC_eq : pC = pRJ + (3 + 4 * D.R_J.map.F + ((D.R_J.cells.take D.R_J.center).flatMap Cell.encode).length) := by
                      dsimp only [pC]; wr_omega
                    sep_run
                    rw [hout3_set, hpC_eq]
                  all_goals
                    try simp only [hArr.1, markExtByOwnerFun_length, markListFun_length, List.length_replicate]
                    first | done | wr_omega | exact fun ps hps u hu => ⟨hps_lt ps hps u hu, hps_lt ps hps u hu⟩
                all_goals
                  try simp only [hArr.2.2.2.2.1, markExtByOwnerFun_length, List.length_replicate]
                  first | wr_omega | exact fun v hv => hcH_val.2.2.1 v hv
              all_goals
                try simp only [hArr.2.2.2.2.2.2.2.2.1]
                first | wr_omega | exact fun e he => (hcH_edg e he).1
            all_goals
              try simp only [List.length_replicate]
              first | wr_omega | exact fun e he => (hcH_edg e he).1
        all_goals
          try simp only [List.length_replicate]
          first | wr_omega | exact fun p hp => hcH_val.2.2.1 p (hcH_val.2.1 p hp)
  all_goals
    try simp only [List.take_length]
    wr_omega

/-! ## Section 3: `lift_phase1b` (emit `S_cap_algo.encode`, `capKind`, `capOrig`) -/

/-- Phase 1b: allocate `capBuf`, `capKind`, `capOrig` at `hp`, emit all edges of `G_cap_algo`,
copy `encList Ω`, write `[nCap, mCap]`, store `[capBuf, capLen, capKind, capOrig]` at `out4`,
and return `hp'`. -/
wram_def lift_phase1b (emitKeepJP emitExtGP emitListRimP emitCapRingsP copyP : ℕ)
    (pG, pJ, pΩ, pOVG, pOEG, pOEJ, pBase, cHPtr, extArr, inHE, hp, out4) {
  nG := mem[pG]
  mG := mem[pG + 1]
  nJ := mem[pJ]
  mJ := mem[pJ + 1]
  lenΩ := mem[pΩ]
  mC := mem[cHPtr]
  baseG := nJ + mC
  nCap := baseG + nG
  maxM := mJ + mG + lenΩ + mC + mC + mC + mC
  capBuf := hp
  capE := capBuf + 2
  capKind := capE + maxM + maxM + 1 + lenΩ
  capOrig := capKind + maxM
  hpEnd := capOrig + maxM
  cnt := emitKeepJP(pJ, pOEJ, pBase, inHE, extArr, capE, capKind, capOrig)
  cnt := emitExtGP(pG, pOVG, pOEG, extArr, baseG, capE, capKind, capOrig, cnt)
  cnt := emitListRimP(pΩ, capE, capKind, capOrig, cnt)
  cnt := emitListRimP(cHPtr, capE, capKind, capOrig, cnt)
  cnt := emitCapRingsP(cHPtr, nJ, capE, capKind, capOrig, cnt)
  mem[capBuf] := nCap
  mem[capBuf + 1] := cnt
  tmp := copyP(pΩ, capE + cnt + cnt, 1 + lenΩ)
  mem[out4] := capBuf
  mem[out4 + 1] := 3 + cnt + cnt + lenΩ
  mem[out4 + 2] := capKind
  mem[out4 + 3] := capOrig
  return hpEnd
}

def lift_phase1bSpec (w : ℕ) : Spec (LiftInputData × List ℕ) where
  pre := fun (D, out4_0) args =>
    ⨆ (pG : ℕ) (pJ : ℕ) (pΩ : ℕ) (pOVG : ℕ) (pOEG : ℕ) (pOEJ : ℕ) (pBase : ℕ)
      (cHPtr : ℕ) (extPtr : ℕ) (inHEPtr : ℕ) (hp : ℕ) (out4 : ℕ),
      let maxM := D.J.m + D.G.m + D.Ω.length + 4 * D.mC
      let heapNeed := 3 + D.Ω.length + 4 * maxM
      let extArr := (List.range D.k).map fun i => if D.extFlag i then 1 else 0
      let inHE := markListFun D.cH.edges 1 (List.replicate D.J.m 0)
      ⌜args = [pG, pJ, pΩ, pOVG, pOEG, pOEJ, pBase, cHPtr, extPtr, inHEPtr, hp, out4] ∧
        D.IsValid ∧ out4_0.length = 4 ∧
        pG + D.G.encode.length < 2 ^ w ∧ pJ + D.J.encode.length < 2 ^ w ∧
        pΩ + (encList D.Ω).length < 2 ^ w ∧
        pOVG + D.G.n < 2 ^ w ∧ pOEG + D.G.m < 2 ^ w ∧
        pOEJ + D.J.m < 2 ^ w ∧ pBase + D.J.m < 2 ^ w ∧
        cHPtr + (encList D.C).length < 2 ^ w ∧
        extPtr + D.k < 2 ^ w ∧ inHEPtr + D.J.m < 2 ^ w ∧
        hp + heapNeed < 2 ^ w ∧ out4 + 4 < 2 ^ w ∧
        D.nCap < 2 ^ w ∧ 3 < 2 ^ w⌝ *
      Assn.list pG D.G.encode * Assn.list pJ D.J.encode * Assn.list pΩ (encList D.Ω) *
      Assn.list pOVG D.ownerVG * Assn.list pOEG D.ownerEG * Assn.list pOEJ D.ownerEJ *
      Assn.list pBase D.baseJtoG * Assn.list cHPtr (encList D.C) *
      Assn.list extPtr extArr * Assn.list inHEPtr inHE *
      Assn.free hp heapNeed * Assn.list out4 out4_0
  post := fun (D, _out4_0) args ret =>
    ⨆ (pG : ℕ) (pJ : ℕ) (pΩ : ℕ) (pOVG : ℕ) (pOEG : ℕ) (pOEJ : ℕ) (pBase : ℕ)
      (cHPtr : ℕ) (extPtr : ℕ) (inHEPtr : ℕ) (hp : ℕ) (out4 : ℕ),
      let maxM := D.J.m + D.G.m + D.Ω.length + 4 * D.mC
      let capKindPtr := hp + 3 + D.Ω.length + 2 * maxM
      let capOrigPtr := capKindPtr + maxM
      let extArr := (List.range D.k).map fun i => if D.extFlag i then 1 else 0
      let inHE := markListFun D.cH.edges 1 (List.replicate D.J.m 0)
      ⌜args = [pG, pJ, pΩ, pOVG, pOEG, pOEJ, pBase, cHPtr, extPtr, inHEPtr, hp, out4] ∧
        ret = capOrigPtr + maxM⌝ *
      Assn.list pG D.G.encode * Assn.list pJ D.J.encode * Assn.list pΩ (encList D.Ω) *
      Assn.list pOVG D.ownerVG * Assn.list pOEG D.ownerEG * Assn.list pOEJ D.ownerEJ *
      Assn.list pBase D.baseJtoG * Assn.list cHPtr (encList D.C) *
      Assn.list extPtr extArr * Assn.list inHEPtr inHE *
      Assn.list hp D.S_cap_algo.encode *
      Assn.block (hp + D.S_cap_algo.encode.length) (capKindPtr - (hp + D.S_cap_algo.encode.length)) *
      Assn.list capKindPtr D.capKind *
      Assn.block (capKindPtr + D.capKind.length) (maxM - D.capKind.length) *
      Assn.list capOrigPtr D.capOrig *
      Assn.block (capOrigPtr + D.capOrig.length) (maxM - D.capOrig.length) *
      Assn.list out4 [hp, D.S_cap_algo.encode.length, capKindPtr, capOrigPtr]

set_option maxHeartbeats 1200000 in
theorem lift_phase1b_meets {w : ℕ} {prog : Program}
    {f emitKeepJP emitExtGP emitListRimP emitCapRingsP copyP : ℕ}
    (hproc : prog.procs[f]? = some (lift_phase1b emitKeepJP emitExtGP emitListRimP emitCapRingsP copyP))
    (hKeepJ : Meets w prog emitKeepJP ((lift_emitKeepJSpec w).withCost fun x _ => 140 * x.1.m + 40))
    (hExtG : Meets w prog emitExtGP ((lift_emitExtGSpec w).withCost fun x _ => 145 * x.1.m + 40))
    (hRim : Meets w prog emitListRimP ((lift_emitListRimSpec w).withCost fun x _ => 95 * x.1.length + 30))
    (hRings : Meets w prog emitCapRingsP ((lift_emitCapRingsSpec w).withCost fun x _ => 270 * x.1.length + 80))
    (hCopy : Meets w prog copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w prog f ((lift_phase1bSpec w).withCost fun x _ =>
      140 * x.1.J.m + 145 * x.1.G.m + 115 * x.1.Ω.length + 365 * x.1.mC + 450) := by
  sep_enter ⟨D, out4_0⟩ with hD hout4l hfitG hfitJ hfitΩ hfitOVG hfitOEG hfitOEJ hfitBase hfitC hfitExt hfitHE hfithp hfitOut hnCapFit hw3
  have hArr := hD.2.2.2.2.2.2.2.2.2.2
  wr_set maxM := D.J.m + D.G.m + D.Ω.length + 4 * D.mC
  wr_set extArr := (List.range D.k).map fun i => if D.extFlag i then 1 else 0
  wr_set inHE := markListFun D.cH.edges 1 (List.replicate D.J.m 0)
  have hGenc : D.G.encode = [D.G.n, D.G.m] ++ liftFlatPairs D.G.edges := graph_encode_eq_liftFlatPairs D.G
  have hJenc : D.J.encode = [D.J.n, D.J.m] ++ liftFlatPairs D.J.edges := graph_encode_eq_liftFlatPairs D.J
  have hGlen : 2 ≤ D.G.encode.length := by rw [hGenc]; simp
  have hJlen : 2 ≤ D.J.encode.length := by rw [hJenc]; simp
  have hG0 : D.G.encode[0]'(by wr_omega) = D.G.n := by simp [hGenc]
  have hG1 : D.G.encode[1]'(by wr_omega) = D.G.m := by simp [hGenc]
  have hJ0 : D.J.encode[0]'(by wr_omega) = D.J.n := by simp [hJenc]
  have hJ1 : D.J.encode[1]'(by wr_omega) = D.J.m := by simp [hJenc]
  have hΩlen : 0 < (encList D.Ω).length := by simp [encList]
  have hClen : 0 < (encList D.C).length := by simp [encList]
  have hΩ0 : (encList D.Ω)[0]'hΩlen = D.Ω.length := rfl
  have hC0 : (encList D.C)[0]'hClen = D.mC := rfl
  sep_step; rw [hG0] at hnG; subst hnG
  sep_step; rw [hG1] at hmG; subst hmG
  sep_step; rw [hJ0] at hnJ; subst hnJ
  sep_step; rw [hJ1] at hmJ; subst hmJ
  sep_step; rw [hΩ0] at hlenΩ; subst hlenΩ
  sep_step; rw [hC0] at hmC; subst hmC
  sep_step; subst hbaseG
  sep_step; subst hnCap
  sep_step; subst hmaxM_1
  sep_step -- capBuf := hp
  sep_step -- capE := capBuf + 2
  sep_step; subst hcapKind
  sep_step; subst hcapOrig
  sep_step; subst hhpEnd
  have hmaxM_eq : D.J.m + D.G.m + D.Ω.length + D.mC + D.mC + D.mC + D.mC = maxM := by dsimp only [maxM]; wr_omega
  -- Split `Assn.free hp (3 + lenΩ + 4 * maxM)` into:
  -- `[0, 0]` (2), `ysE` (`2 * maxM + 1 + lenΩ`), `ysK` (`maxM`), `ysO` (`maxM`)!
  have hheap_eq : 3 + D.Ω.length + 4 * maxM = 2 + (2 * maxM + 1 + D.Ω.length) + maxM + maxM := by wr_omega
  rw [hheap_eq]
  sep_apply lift_free_split hp (2 + (2 * maxM + 1 + D.Ω.length) + maxM) maxM
  sep_apply lift_free_split hp (2 + (2 * maxM + 1 + D.Ω.length)) maxM
  sep_apply lift_free_split hp 2 (2 * maxM + 1 + D.Ω.length)
  rw [lift_free_eq_list hp 2, lift_free_eq_list (hp + 2) (2 * maxM + 1 + D.Ω.length),
    lift_free_eq_list (hp + (2 + (2 * maxM + 1 + D.Ω.length))) maxM,
    lift_free_eq_list (hp + (2 + (2 * maxM + 1 + D.Ω.length) + maxM)) maxM]
  have hck_addr : hp + 2 + (D.J.m + D.G.m + D.Ω.length + D.mC + D.mC + D.mC + D.mC) +
      (D.J.m + D.G.m + D.Ω.length + D.mC + D.mC + D.mC + D.mC) + 1 + D.Ω.length =
      hp + (2 + (2 * maxM + 1 + D.Ω.length)) := by wr_omega
  have hco_addr : hp + (2 + (2 * maxM + 1 + D.Ω.length)) +
      (D.J.m + D.G.m + D.Ω.length + D.mC + D.mC + D.mC + D.mC) =
      hp + (2 + (2 * maxM + 1 + D.Ω.length) + maxM) := by wr_omega
  have howEJ_le : ∀ e < D.J.m, D.ownerEJ.getD e 0 ≤ extArr.length := by
    intro e he; simp only [extArr, List.length_map, List.length_range]
    rcases D.A_J.edge_cover ⟨e, he⟩ with ⟨b, hb⟩ | ⟨i, g, hg⟩
    · have h0 := (hArr.2.2.2.2.2.2.2.2.2.1 ⟨e, he⟩).1.mpr ⟨b, hb⟩; dsimp only at h0; wr_omega
    · have h0 := ((hArr.2.2.2.2.2.2.2.2.2.1 ⟨e, he⟩).2 i).mpr ⟨g, hg⟩; dsimp only at h0; have := i.2; wr_omega
  have howEG_le : ∀ e < D.G.m, D.ownerEG.getD e 0 ≤ extArr.length := by
    intro e he; simp only [extArr, List.length_map, List.length_range]
    rcases D.A_G.edge_cover ⟨e, he⟩ with ⟨b, hb⟩ | ⟨i, g, hg⟩
    · have h0 := (hArr.2.2.2.2.2.2.2.1 ⟨e, he⟩).1.mpr ⟨b, hb⟩; dsimp only at h0; wr_omega
    · have h0 := ((hArr.2.2.2.2.2.2.2.1 ⟨e, he⟩).2 i).mpr ⟨g, hg⟩; dsimp only at h0; have := i.2; wr_omega
  have hp1_len : (emitKeepJPrefix D.J D.ownerEJ D.baseJtoG inHE extArr D.J.m).length ≤ D.J.m :=
    emitKeepJPrefix_length_le _ _ _ _ _ _
  have hp2_len : (emitExtGPrefix D.G D.ownerVG D.ownerEG extArr (D.J.n + D.mC) D.G.m).length ≤ D.G.m :=
    emitExtGPrefix_length_le _ _ _ _ _ _
  -- Call 1: `emitKeepJ`
  sep_step from (D.J, D.ownerEJ, D.baseJtoG, inHE, extArr,
    List.replicate (2 * maxM + 1 + D.Ω.length) 0, List.replicate maxM 0, List.replicate maxM 0)
  focus
    subst hcnt
    -- Call 2: `emitExtG`
    sep_step from (D.G, D.ownerVG, D.ownerEG, extArr, D.J.n + D.mC,
      emitKeepJPrefix D.J D.ownerEJ D.baseJtoG inHE extArr D.J.m,
      List.replicate (2 * maxM + 1 + D.Ω.length) 0, List.replicate maxM 0, List.replicate maxM 0)
    focus
      subst hcnt
      wr_set p2 := emitKeepJPrefix D.J D.ownerEJ D.baseJtoG inHE extArr D.J.m ++
        emitExtGPrefix D.G D.ownerVG D.ownerEG extArr (D.J.n + D.mC) D.G.m
      have hp2_le : p2.length ≤ D.J.m + D.G.m := by simp [p2]; wr_omega
      -- Call 3: `emitListRim` on `Ω`
      sep_step from (D.Ω, p2, List.replicate (2 * maxM + 1 + D.Ω.length) 0,
        List.replicate maxM 0, List.replicate maxM 0)
      focus
        subst hcnt
        wr_set p3 := p2 ++ (((List.range D.Ω.length).map fun r => (D.Ω.getD r 0, D.Ω.getD ((r + 1) % D.Ω.length) 0)).map
          fun e => (e, 3, 0))
        have hp3_le : p3.length ≤ D.J.m + D.G.m + D.Ω.length := by simp [p3]; wr_omega
        -- Call 4: `emitListRim` on `C`
        sep_step from (D.C, p3, List.replicate (2 * maxM + 1 + D.Ω.length) 0,
          List.replicate maxM 0, List.replicate maxM 0)
        focus
          subst hcnt
          wr_set p4 := p3 ++ (((List.range D.C.length).map fun r => (D.C.getD r 0, D.C.getD ((r + 1) % D.C.length) 0)).map
            fun e => (e, 3, 0))
          have hp4_le : p4.length ≤ D.J.m + D.G.m + D.Ω.length + D.mC := by
            simp [p4, LiftInputData.mC]; wr_omega
          -- Call 5: `emitCapRings` on `C, J.n`
          sep_step from (D.C, D.J.n, p4, List.replicate (2 * maxM + 1 + D.Ω.length) 0,
            List.replicate maxM 0, List.replicate maxM 0)
          focus
            subst hcnt
            have hp5_eq := phase1_emit_eq_capEdgesTagged D hD
            dsimp only at hp5_eq
            have hcap_all_eq :
                p4 ++ ((List.range D.C.length).map fun r => ((D.J.n + r, D.J.n + (r + 1) % D.C.length), 3, 0)) ++
                ((List.range D.C.length).map fun r => ((D.J.n + r, D.C.getD r 0), 3, 0)) ++
                ((List.range D.C.length).map fun r => ((D.J.n + r, D.C.getD ((r + 1) % D.C.length) 0), 3, 0)) =
                D.capEdgesTagged := hp5_eq
            rw [hcap_all_eq]
            obtain ⟨hS_eq, hK_eq, hO_eq, hm_eq, hSlen_eq⟩ := phase1_S_cap_encode D
            rw [hK_eq, hO_eq]
            have hm_le : D.capEdgesTagged.length ≤ maxM := by
              rw [hm_eq]; exact D.G_cap_algo_m_le
            have hKlen : D.capKind.length = D.capEdgesTagged.length := by simp [LiftInputData.capKind]
            have hOlen : D.capOrig.length = D.capEdgesTagged.length := by simp [LiftInputData.capOrig]
            -- Write `[nCap, cnt]` at `hp, hp + 1`:
            sep_step -- mem[capBuf] := nCap
            sep_step -- mem[capBuf + 1] := cnt
            have hhdr2 : ((List.replicate 2 0).set 0 (D.J.n + D.mC + D.G.n)).set 1 D.capEdgesTagged.length =
                [D.nCap, D.capEdgesTagged.length] := rfl
            sep_apply (congrArg (Assn.list hp) hhdr2)
            -- Split `capE` list into `edges` + `encList Ω` slot + trailing tail!
            have hE_len : (liftFlatPairs (D.capEdgesTagged.map Prod.fst)).length =
                D.capEdgesTagged.length + D.capEdgesTagged.length := by
              rw [length_liftFlatPairs, List.length_map]
            have hdrop_split : (List.replicate (2 * maxM + 1 + D.Ω.length) 0).drop
                  (D.capEdgesTagged.length + D.capEdgesTagged.length) =
                List.replicate (1 + D.Ω.length) 0 ++
                List.replicate (2 * maxM - 2 * D.capEdgesTagged.length) 0 := by
              rw [List.drop_replicate, ← List.replicate_add]
              congr 1; wr_omega
            sep_apply Assn.list_append (hp + 2) (liftFlatPairs (D.capEdgesTagged.map Prod.fst))
              ((List.replicate (2 * maxM + 1 + D.Ω.length) 0).drop (D.capEdgesTagged.length + D.capEdgesTagged.length))
            sep_apply (congrArg (Assn.list (hp + 2 + (liftFlatPairs (D.capEdgesTagged.map Prod.fst)).length)) hdrop_split)
            sep_apply Assn.list_append (hp + 2 + (liftFlatPairs (D.capEdgesTagged.map Prod.fst)).length)
              (List.replicate (1 + D.Ω.length) 0) (List.replicate (2 * maxM - 2 * D.capEdgesTagged.length) 0)
            have hΩ_len_enc : (encList D.Ω).length = 1 + D.Ω.length := by simp [encList]; wr_omega
            -- Call `copy(pΩ, capE + cnt + cnt, 1 + lenΩ)`:
            sep_step from (encList D.Ω, List.replicate (1 + D.Ω.length) 0)
            focus
              -- Assemble `D.S_cap_algo.encode` at `hp`!
              sep_apply (Assn.list_append (hp + 2) (liftFlatPairs (D.capEdgesTagged.map Prod.fst)) (encList D.Ω)).symm
              sep_apply (show Assn.list hp [D.nCap, D.capEdgesTagged.length] *
                  Assn.list (hp + 2) (liftFlatPairs (D.capEdgesTagged.map Prod.fst) ++ encList D.Ω) =
                  Assn.list hp ([D.nCap, D.capEdgesTagged.length] ++
                    (liftFlatPairs (D.capEdgesTagged.map Prod.fst) ++ encList D.Ω)) by
                rw [Assn.list_append hp [D.nCap, D.capEdgesTagged.length]]; rfl)
              have hS_assoc : [D.nCap, D.capEdgesTagged.length] ++
                  (liftFlatPairs (D.capEdgesTagged.map Prod.fst) ++ encList D.Ω) = D.S_cap_algo.encode := by
                rw [hS_eq, List.append_assoc]
              sep_apply (congrArg (Assn.list hp) hS_assoc)
              -- Split `capKind` and `capOrig` tails into `Assn.block`:
              sep_apply Assn.list_append (hp + (2 + (2 * maxM + 1 + D.Ω.length))) D.capKind
                ((List.replicate maxM 0).drop D.capEdgesTagged.length)
              sep_apply Assn.list_append (hp + (2 + (2 * maxM + 1 + D.Ω.length) + maxM)) D.capOrig
                ((List.replicate maxM 0).drop D.capEdgesTagged.length)
              have hrepΩ_len : (List.replicate (1 + D.Ω.length) 0).length = (encList D.Ω).length := by
                simp [encList]; wr_omega
              rw [hrepΩ_len]
              sep_apply lift_list_le_block_eq
                (a := hp + 2 + (liftFlatPairs (D.capEdgesTagged.map Prod.fst)).length + (encList D.Ω).length)
                (l := List.replicate (2 * maxM - 2 * D.capEdgesTagged.length) 0)
                (n := 2 * maxM - 2 * D.capEdgesTagged.length) List.length_replicate
              sep_apply lift_list_le_block_eq
                (a := hp + (2 + (2 * maxM + 1 + D.Ω.length)) + D.capKind.length)
                (l := (List.replicate maxM 0).drop D.capEdgesTagged.length)
                (n := maxM - D.capKind.length) (by simp [hKlen])
              sep_apply lift_list_le_block_eq
                (a := hp + (2 + (2 * maxM + 1 + D.Ω.length) + maxM) + D.capOrig.length)
                (l := (List.replicate maxM 0).drop D.capEdgesTagged.length)
                (n := maxM - D.capOrig.length) (by simp [hOlen])
              sep_run
              rcases List.length_eq_four.mp hout4l with ⟨a, b, c, d, rfl⟩
              simp only [List.set_cons_zero, List.set_cons_succ, List.cons.injEq, and_true, true_and]
              exact ⟨by wr_omega, by wr_omega, by wr_omega⟩
            all_goals
              try simp only [encList, List.length_cons, List.getElem_cons_zero, LiftInputData.mC] at *
              wr_omega
          all_goals
            try simp only [LiftInputData.nCap, LiftInputData.mC, List.length_replicate] at *
            wr_omega
        all_goals
          try simp only [LiftInputData.mC, List.length_replicate] at *
          wr_omega
    all_goals
      try simp only [LiftInputData.nCap, extArr, List.length_map, List.length_range, List.length_replicate] at *
      first | done | exact hD.1.1 | exact hArr.2.2.1 | exact hArr.2.2.2.2.2.2.1 | wr_omega
  all_goals
    try simp only [inHE, extArr, markListFun_length, List.length_map, List.length_range, List.length_replicate,
      LiftInputData.nCap, LiftInputData.mC, encList, List.getElem_cons_zero] at *
    first | done | exact hArr.2.2.2.2.2.2.2.2.1 | exact hArr.2.2.2.2.2.2.2.2.2.2.1 | wr_omega

/-! ## Section 4: `lift_phase2a` and `lift_phase2b` -/

/-- Phase 2a: compute `isRemV[0..nJ-1]` and `isMark[0..nCap-1]`, returning `isMark = hp + nJ + nCap`. -/
wram_def lift_phase2a (markRemPrivP markRemPortsP copyP markListP markCellsRemP : ℕ)
    (pJ, pPorts, pOVJ, cHPtr, extArr, capKind, nCap, pRcap, hp) {
  nJ := mem[pJ]
  F := mem[pRcap]
  numCells := mem[pRcap + 2 + F + F + F + F]
  pCells := pRcap + 3 + F + F + F + F
  isRemV := hp
  seenPort := isRemV + nJ
  isMark := seenPort + nCap
  tmp := markRemPrivP(pOVJ, extArr, isRemV, nJ)
  tmp := markRemPortsP(pPorts, extArr, isRemV)
  tmp := copyP(isRemV, isMark, nJ)
  tmp := markListP(cHPtr, isMark, 1)
  tmp := markCellsRemP(pCells, numCells, capKind, isRemV, isMark, seenPort, nJ)
  return isMark
}

def lift_phase2aSpec (w : ℕ) : Spec (LiftInputData × Rendition) where
  pre := fun (D, R_cap) args =>
    ⨆ (pJ : ℕ) (pPorts : ℕ) (pOVJ : ℕ) (cHPtr : ℕ) (extPtr : ℕ) (pCK : ℕ) (pRcap : ℕ) (hp : ℕ),
      let F := R_cap.map.F
      let extArr := (List.range D.k).map fun i => if D.extFlag i then 1 else 0
      ⌜args = [pJ, pPorts, pOVJ, cHPtr, extPtr, pCK, D.nCap, pRcap, hp] ∧
        D.IsValid ∧ R_cap.IsRendition D.S_cap_algo ∧
        pJ + D.J.encode.length < 2 ^ w ∧
        pPorts + (encLists D.portsList).length < 2 ^ w ∧
        pOVJ + D.J.n < 2 ^ w ∧ cHPtr + (encList D.C).length < 2 ^ w ∧
        extPtr + D.k < 2 ^ w ∧ pCK + D.capKind.length < 2 ^ w ∧
        pRcap + R_cap.encode.length < 2 ^ w ∧
        hp + D.J.n + D.nCap + D.nCap < 2 ^ w ∧
        R_cap.cells.length + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pJ D.J.encode * Assn.list pPorts (encLists D.portsList) *
      Assn.list pOVJ D.ownerVJ * Assn.list cHPtr (encList D.C) *
      Assn.list extPtr extArr * Assn.list pCK D.capKind *
      (pRcap ↦ F) * (pRcap + 2 + 4 * F ↦ R_cap.cells.length) *
      Assn.list (pRcap + 3 + 4 * F) (R_cap.cells.flatMap Cell.encode) *
      Assn.free hp (D.J.n + D.nCap + D.nCap)
  post := fun (D, R_cap) args ret =>
    ⨆ (pJ : ℕ) (pPorts : ℕ) (pOVJ : ℕ) (cHPtr : ℕ) (extPtr : ℕ) (pCK : ℕ) (pRcap : ℕ) (hp : ℕ)
      (isMark : List ℕ),
      let F := R_cap.map.F
      let extArr := (List.range D.k).map fun i => if D.extFlag i then 1 else 0
      ⌜args = [pJ, pPorts, pOVJ, cHPtr, extPtr, pCK, D.nCap, pRcap, hp] ∧
        ret = hp + D.J.n + D.nCap ∧
        isMark.length = D.nCap ∧
        (∀ v < D.nCap, (isMark.getD v 0 ≠ 0 ↔ D.isMarkAlgo R_cap v = true) ∧
          (isMark.getD v 0 = 0 ↔ D.isMarkAlgo R_cap v = false))⌝ *
      Assn.list pJ D.J.encode * Assn.list pPorts (encLists D.portsList) *
      Assn.list pOVJ D.ownerVJ * Assn.list cHPtr (encList D.C) *
      Assn.list extPtr extArr * Assn.list pCK D.capKind *
      (pRcap ↦ F) * (pRcap + 2 + 4 * F ↦ R_cap.cells.length) *
      Assn.list (pRcap + 3 + 4 * F) (R_cap.cells.flatMap Cell.encode) *
      Assn.block hp (D.J.n + D.nCap) *
      Assn.list ret isMark

set_option maxHeartbeats 1200000 in
theorem lift_phase2a_meets {w : ℕ} {prog : Program}
    {f markRemPrivP markRemPortsP copyP markListP markCellsRemP : ℕ}
    (hproc : prog.procs[f]? = some (lift_phase2a markRemPrivP markRemPortsP copyP markListP markCellsRemP))
    (hPriv : Meets w prog markRemPrivP ((lift_markRemPrivSpec w).withCost fun x _ => 55 * x.1.length + 25))
    (hPorts : Meets w prog markRemPortsP ((lift_markRemPortsSpec w).withCost fun x _ => 75 * (encLists x.1).length + 35))
    (hCopy : Meets w prog copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hMark : Meets w prog markListP ((lift_markListSpec w).withCost fun x _ => 35 * x.1.length + 25))
    (hCells : Meets w prog markCellsRemP ((lift_markCellsRemSpec w).withCost fun x _ =>
      150 * (x.1.flatMap Cell.encode).length + 140 * x.1.length + 40)) :
    Meets w prog f ((lift_phase2aSpec w).withCost fun x _ =>
      75 * x.1.J.n + 75 * (encLists x.1.portsList).length + 35 * x.1.mC +
      150 * (x.2.cells.flatMap Cell.encode).length + 140 * x.2.cells.length + 350) := by
  sep_enter ⟨D, R_cap⟩ with hD hR hfitJ hfitP hfitOVJ hfitC hfitExt hfitCK hfitRc hfithp hclFit hw1
  have hArr := hD.2.2.2.2.2.2.2.2.2.2
  have hnJ_le : D.J.n ≤ D.nCap := by unfold LiftInputData.nCap; wr_omega
  have hRlen := rendition_encode_length_eq R_cap
  wr_set extArr := (List.range D.k).map fun i => if D.extFlag i then 1 else 0
  have hext_len : extArr.length = D.k := by simp [extArr]
  have hext_iff : ∀ i < D.k, extArr.getD i 0 = 0 ↔ D.extFlag i = false := by
    intro i hi; rw [List.getD_eq_getElem _ _ (by simp [extArr]; exact hi)]
    simp only [extArr, List.getElem_map, List.getElem_range]
    cases D.extFlag i <;> simp
  have hJenc : D.J.encode = [D.J.n, D.J.m] ++ liftFlatPairs D.J.edges := graph_encode_eq_liftFlatPairs D.J
  have hJlen : 2 ≤ D.J.encode.length := by rw [hJenc]; simp
  have hJ0 : D.J.encode[0]'(by wr_omega) = D.J.n := by simp [hJenc]
  sep_step; rw [hJ0] at hnJ; subst hnJ
  sep_step; subst hF
  have h4F1 : pRcap + 2 + R_cap.map.F + R_cap.map.F + R_cap.map.F + R_cap.map.F = pRcap + 2 + 4 * R_cap.map.F := by wr_omega
  have h4F2 : pRcap + 3 + R_cap.map.F + R_cap.map.F + R_cap.map.F + R_cap.map.F = pRcap + 3 + 4 * R_cap.map.F := by wr_omega
  sep_step; subst hnumCells
  sep_step; subst hpCells
  sep_step -- isRemV := hp
  sep_step; subst hseenPort
  sep_step; subst hisMark
  -- Split `Assn.free hp (nJ + nCap + nCap)`:
  sep_apply lift_free_split hp (D.J.n + D.nCap) D.nCap
  sep_apply lift_free_split hp D.J.n D.nCap
  rw [lift_free_eq_list hp D.J.n, lift_free_eq_list (hp + D.J.n) D.nCap,
    lift_free_eq_list (hp + (D.J.n + D.nCap)) D.nCap]
  have howVJ_le : ∀ v < D.ownerVJ.length, D.ownerVJ.getD v 0 ≤ extArr.length := by
    intro v hv; rw [hArr.2.2.2.2.1] at hv; rw [hext_len]
    by_cases hR' : v ∈ D.R
    · have := (hArr.2.2.2.2.2.1 v hv).1.mpr hR'; wr_omega
    · rcases D.A_J.vert_cover v hv with hR'' | ⟨i, x, hx, hxv⟩
      · exact (hR' hR'').elim
      · have := ((hArr.2.2.2.2.2.1 v hv).2 i).mpr ⟨hR', x, hx, hxv⟩; wr_omega
  -- Call 1: `markRemPriv`
  sep_step from (D.ownerVJ, extArr, List.replicate D.J.n 0)
  focus
    rw [hArr.2.2.2.2.1]
    -- Call 2: `markRemPorts`
    have hps_lt : ∀ ps ∈ D.portsList, ∀ u ∈ ps, u < D.J.n := by
      intro ps hps u hu
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hps
      have hi' : i < D.k := hArr.1 ▸ hi
      exact D.A_J.R_lt u (D.A_J.ports_subset _ (by rw [← (hArr.2.1 ⟨i, hi'⟩).2, List.getD_eq_getElem _ _ hi]; exact List.mem_toFinset.mpr hu))
    sep_step from (D.portsList, extArr, markRemPrivPrefix D.ownerVJ extArr (List.replicate D.J.n 0) D.J.n)
    focus
      rw [hArr.1]
      wr_set isRemV := markRemPortsPrefix D.portsList extArr
        (markRemPrivPrefix D.ownerVJ extArr (List.replicate D.J.n 0) D.J.n) D.k
      obtain ⟨_, hRem_iff⟩ := phase2_isRemV_iff D hD extArr hext_iff
      have hRem_len : isRemV.length = D.J.n := by
        simp only [isRemV, markRemPortsPrefix_length, markRemPrivPrefix_length, List.length_replicate]
      -- Split `isMark` (`List.replicate nCap 0`) into `nJ` + `(nCap - nJ)` and copy `isRemV`!
      have hrep_split : List.replicate D.nCap 0 = List.replicate D.J.n 0 ++ List.replicate (D.nCap - D.J.n) 0 := by
        rw [← List.replicate_add, Nat.add_sub_cancel' hnJ_le]
      sep_apply (congrArg (Assn.list (hp + (D.J.n + D.nCap))) hrep_split)
      sep_apply Assn.list_append (hp + (D.J.n + D.nCap)) (List.replicate D.J.n 0) (List.replicate (D.nCap - D.J.n) 0)
      -- Call 3: `copy(isRemV, isMark, nJ)`
      sep_step from (isRemV, List.replicate D.J.n 0)
      focus
        sep_apply (show Assn.list (hp + (D.J.n + D.nCap)) isRemV *
            Assn.list (hp + (D.J.n + D.nCap) + (List.replicate D.J.n 0).length) (List.replicate (D.nCap - D.J.n) 0) =
            Assn.list (hp + (D.J.n + D.nCap)) (isRemV ++ List.replicate (D.nCap - D.J.n) 0) by
          rw [Assn.list_append, hRem_len, List.length_replicate])
        -- Call 4: `markListP(cHPtr, isMark, 1)`
        have hC_lt : ∀ v ∈ D.C, v < (isRemV ++ List.replicate (D.nCap - D.J.n) 0).length := by
          intro v hv; simp only [List.length_append, List.length_replicate]
          have hcH_mem : D.cH ∈ D.R_J.cells := by
            unfold LiftInputData.cH; rw [List.getD_eq_getElem _ _ hD.2.2.2.2.2.2.2.2.1.1]; exact List.getElem_mem _
          have hcv := hD.2.2.2.2.2.2.2.1.2.2.2.2.1 D.cH hcH_mem
          have h1 := hcv.2.2.1 v (hcv.2.1 v hv); dsimp only at h1; wr_omega
        sep_step from (D.C, isRemV ++ List.replicate (D.nCap - D.J.n) 0, 1)
        focus
          -- Call 5: `markCellsRem`
          have hcb := cell_bounds_of_rendition hR
          have hcell_list : R_cap.cells.flatMap Cell.encode = R_cap.cells.flatMap Cell.encode ++ [] := (List.append_nil _).symm
          sep_apply (congrArg (Assn.list (pRcap + 3 + 4 * R_cap.map.F)) hcell_list)
          sep_step from (R_cap.cells, ([] : List ℕ), D.capKind, isRemV,
            markListFun D.C 1 (isRemV ++ List.replicate (D.nCap - D.J.n) 0), List.replicate D.nCap 0, D.J.n)
          focus
            sep_apply (congrArg (Assn.list (pRcap + 3 + 4 * R_cap.map.F)) hcell_list.symm)
            obtain ⟨hm2_len, hm2_iff⟩ := phase2_isMark_iff D isRemV hRem_len hRem_iff
            wr_set isMark2 := (markCellsRemPrefix R_cap.cells D.capKind isRemV
              (markListFun D.C 1 (isRemV ++ List.replicate (D.nCap - D.J.n) 0))
              (List.replicate D.nCap 0) D.J.n R_cap.cells.length).1
            have hisMark2_len : isMark2.length = D.nCap := hm2_len
            wr_set seen2 := (markCellsRemPrefix R_cap.cells D.capKind isRemV
              (markListFun D.C 1 (isRemV ++ List.replicate (D.nCap - D.J.n) 0))
              (List.replicate D.nCap 0) D.J.n R_cap.cells.length).2
            have hseen0 : ∀ v < (List.replicate D.nCap 0).length, (List.replicate D.nCap 0).getD v 0 = 0 := by
              intro v hv; rw [List.getD_eq_getElem _ _ hv, List.getElem_replicate]
            have hseen2_len : seen2.length = D.nCap :=
              (markCellsRemPrefix_props _ _ _ _ _ _ hseen0 _).2.1.trans List.length_replicate
            sep_apply lift_list_le_block_eq (a := hp) (l := isRemV) (n := D.J.n) hRem_len
            sep_apply lift_list_le_block_eq (a := hp + D.J.n) (l := seen2) (n := D.nCap) hseen2_len
            sep_apply lift_block_merge (a := hp) (b := hp + D.J.n) (n := D.J.n) (m := D.nCap) rfl
            sep_run
            simp only [hRem_len, LiftInputData.mC] at *; wr_omega
          all_goals
            have hm1_len : (markListFun D.C 1 (isRemV ++ List.replicate (D.nCap - D.J.n) 0)).length = D.nCap := by
              rw [markListFun_length, List.length_append, hRem_len, List.length_replicate]; wr_omega
            first
            | wr_omega
            | exact fun v hv => by rw [List.getD_eq_getElem _ _ hv, List.getElem_replicate]
            | (intro c hc; obtain ⟨_, hpB, hvB, heB⟩ := hcb c hc
               exact ⟨fun p hp => ⟨by rw [hm1_len]; exact hpB p hp, by rw [List.length_replicate]; exact hpB p hp⟩,
                 fun v hv => by rw [List.length_replicate]; exact hvB v hv,
                 fun e he => by simpa [LiftInputData.capKind, LiftInputData.S_cap_algo, LiftInputData.G_cap_algo, Graph.m] using heB e he⟩)
    all_goals
      try simp only [hArr.1, hext_len, markRemPrivPrefix_length, List.length_replicate]
      first | done | exact hps_lt | wr_omega
  all_goals
    try simp only [hArr.2.2.2.2.1, List.length_replicate]
    first | done | wr_omega

/-- Phase 2b: compute `isOuter`, `notSurv`, BFS 1 (`CompΩ`), `inCompV`, `isCompE`, and `t1Comp`,
returning `isCompE = hp + 4 * F + nCap` (with `t1Comp = isCompE + F`). -/
wram_def lift_phase2b (markOuterP markNotSurvP bfsMap3P markFlagVertsP buildCompEP computeT1P : ℕ)
    (pRcap, isMark, nJ, baseG, nCap, hp) {
  F := mem[pRcap]
  pT0 := pRcap + 1
  pT1 := pT0 + F
  pT2 := pT1 + F
  pLab := pT2 + F
  outer := mem[pLab + F]
  isOuter := hp
  notSurv := isOuter + F
  vis1 := notSurv + F
  q1 := vis1 + F
  inCompV := q1 + F
  isCompE := inCompV + nCap
  t1Comp := isCompE + F
  tmp := markOuterP(pT0, pT1, pT2, outer, F, isOuter)
  tmp := markNotSurvP(pT0, pLab, F, isOuter, isMark, nJ, baseG, notSurv)
  tmp := bfsMap3P(pT1, pT2, pT0, notSurv, outer, F, vis1, q1)
  tmp := markFlagVertsP(pLab, F, vis1, inCompV)
  tmp := buildCompEP(pT0, pLab, F, notSurv, inCompV, isCompE)
  tmp := computeT1P(pT1, pT2, F, isCompE, t1Comp)
  return isCompE
}

def lift_phase2bSpec (w : ℕ) : Spec (LiftInputData × Finset ℕ × Rendition × List ℕ) where
  pre := fun (D, B_cap, R_cap, isMark) args =>
    ⨆ (pRcap : ℕ) (pMark : ℕ) (hp : ℕ),
      let F := R_cap.map.F
      ⌜args = [pRcap, pMark, D.J.n, D.baseG, D.nCap, hp] ∧
        D.IsValid ∧ R_cap.IsRendition D.S_cap_algo ∧ IsDiskMap D.S_cap_algo B_cap R_cap ∧
        isMark.length = D.nCap ∧
        (∀ v < D.nCap, isMark.getD v 0 = 0 ↔ D.isMarkAlgo R_cap v = false) ∧
        pRcap + R_cap.encode.length < 2 ^ w ∧ pMark + D.nCap < 2 ^ w ∧
        hp + 6 * F + D.nCap < 2 ^ w ∧ D.nCap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      (pRcap ↦ F) * Assn.list (pRcap + 1) (rendT0 R_cap) *
      Assn.list (pRcap + 1 + F) (rendT1 R_cap) *
      Assn.list (pRcap + 1 + 2 * F) (rendT2 R_cap) *
      Assn.list (pRcap + 1 + 3 * F) (rendLab R_cap) *
      (pRcap + 1 + 4 * F ↦ R_cap.outer) *
      Assn.list pMark isMark *
      Assn.free hp (6 * F + D.nCap)
  post := fun (D, _B_cap, R_cap, isMark) args ret =>
    ⨆ (pRcap : ℕ) (pMark : ℕ) (hp : ℕ) (isCompE : List ℕ) (t1Comp : List ℕ),
      let F := R_cap.map.F
      ⌜args = [pRcap, pMark, D.J.n, D.baseG, D.nCap, hp] ∧
        ret = hp + 4 * F + D.nCap ∧
        isCompE.length = F ∧ t1Comp.length = F ∧
        (∀ z : Fin F, isCompE.getD z.1 0 ≠ 0 ↔ D.isCompEdge R_cap z) ∧
        (∀ x < F, isCompE.getD ((rendT0 R_cap).getD x 0) 0 ≠ 0 ↔ isCompE.getD x 0 ≠ 0) ∧
        (∀ x < F, isCompE.getD ((rendT2 R_cap).getD x 0) 0 ≠ 0 ↔ isCompE.getD x 0 ≠ 0) ∧
        (∀ x < F, t1Comp.getD x 0 < F) ∧
        (∀ z : Fin F, isCompE.getD z.1 0 ≠ 0 →
          t1Comp.getD z.1 0 = (LiftInputData.t1CompLoop R_cap.map.toMap
            (fun y => decide (isCompE.getD y.1 0 ≠ 0)) F (R_cap.map.t1 z)).1) ∧
        (∀ z < F, isCompE.getD z 0 ≠ 0 →
          let y := t1Comp.getD ((rendT2 R_cap).getD z 0) 0
          y < F ∧ isCompE.getD y 0 ≠ 0 ∧ (rendLab R_cap).getD y 0 = (rendLab R_cap).getD z 0) ∧
        (∀ a b, a < F → b < F → isCompE.getD a 0 ≠ 0 → isCompE.getD b 0 ≠ 0 →
          t1Comp.getD ((rendT2 R_cap).getD a 0) 0 = t1Comp.getD ((rendT2 R_cap).getD b 0) 0 → a = b) ∧
        (∀ z1 z2, z1 < F → z2 < F → isCompE.getD z1 0 ≠ 0 → isCompE.getD z2 0 ≠ 0 →
          (rendLab R_cap).getD z1 0 = (rendLab R_cap).getD z2 0 →
          ∃ k, (fun x => t1Comp.getD ((rendT2 R_cap).getD x 0) 0)^[k] z1 = z2 ∨
               (fun x => t1Comp.getD ((rendT2 R_cap).getD x 0) 0)^[k] z1 = (rendT2 R_cap).getD z2 0) ∧
        (∀ z < F, (rendLab R_cap).getD ((rendT0 R_cap).getD ((rendT2 R_cap).getD z 0) 0) 0 =
          (rendLab R_cap).getD ((rendT0 R_cap).getD z 0) 0)⌝ *
      (pRcap ↦ F) * Assn.list (pRcap + 1) (rendT0 R_cap) *
      Assn.list (pRcap + 1 + F) (rendT1 R_cap) *
      Assn.list (pRcap + 1 + 2 * F) (rendT2 R_cap) *
      Assn.list (pRcap + 1 + 3 * F) (rendLab R_cap) *
      (pRcap + 1 + 4 * F ↦ R_cap.outer) *
      Assn.list pMark isMark *
      Assn.block hp (4 * F + D.nCap) *
      Assn.list ret isCompE * Assn.list (ret + F) t1Comp

set_option maxHeartbeats 1200000 in
theorem lift_phase2b_meets {w : ℕ} {prog : Program}
    {f markOuterP markNotSurvP bfsMap3P markFlagVertsP buildCompEP computeT1P : ℕ}
    (hproc : prog.procs[f]? = some (lift_phase2b markOuterP markNotSurvP bfsMap3P markFlagVertsP buildCompEP computeT1P))
    (hOuter : Meets w prog markOuterP ((lift_markOuterRimSpec w).withCost fun x _ => 80 * x.1 + 30))
    (hNS : Meets w prog markNotSurvP ((lift_markNotSurvSpec w).withCost fun x _ => 130 * x.1 + 40))
    (hBfs : Meets w prog bfsMap3P ((lift_bfsMap3Spec w).withCost fun x _ => 170 * x.1 + 50))
    (hFV : Meets w prog markFlagVertsP ((lift_markFlagVertsSpec w).withCost fun x _ => 50 * x.1 + 25))
    (hCE : Meets w prog buildCompEP ((lift_buildCompESpec w).withCost fun x _ => 95 * x.1 + 35))
    (hT1 : Meets w prog computeT1P ((lift_computeT1CompSpec w).withCost fun x _ => 140 * x.1 + 40)) :
    Meets w prog f ((lift_phase2bSpec w).withCost fun x _ => 670 * x.2.2.1.map.F + 400) := by
  sep_enter ⟨D, B_cap, R_cap, isMark⟩ with hD hR hDM hMlen hMiff hfitRc hfitM hfithp hnCapFit hw1
  wr_set F := R_cap.map.F
  have hRlen := rendition_encode_length_eq R_cap
  have hDMp := diskMap_encode_props hR hDM
  have hM := hR.1.1
  have ht012 : ∀ x < F, (rendT0 R_cap).getD x 0 < F ∧ (rendT1 R_cap).getD x 0 < F ∧ (rendT2 R_cap).getD x 0 < F := by
    intro x hx; rw [rendT0_getD R_cap ⟨x, hx⟩, rendT1_getD R_cap ⟨x, hx⟩, rendT2_getD R_cap ⟨x, hx⟩]
    exact ⟨(R_cap.map.t0 _).2, (R_cap.map.t1 _).2, (R_cap.map.t2 _).2⟩
  have hlabB : ∀ z < F, 0 < (rendLab R_cap).getD z 0 ∧ (rendLab R_cap).getD z 0 - 1 < D.nCap := by
    intro z hz; exact ⟨(hDMp.2 ⟨z, hz⟩).2.2.1, (hDMp.2 ⟨z, hz⟩).2.2.2⟩
  sep_step -- F := mem[pRcap]
  sep_step -- pT0 := pRcap + 1
  sep_step; subst hpT1
  sep_step; subst hpT2
  sep_step; subst hpLab
  sep_step -- outer := mem[pLab + F]
  sep_step -- isOuter := hp
  sep_step -- notSurv := isOuter + F
  sep_step; subst hvis1
  sep_step; subst hq1
  sep_step; subst hinCompV
  sep_step; subst hisCompE
  sep_step; subst ht1Comp
  -- Split `Assn.free hp (6 * F + nCap)` into 7 zeroed arrays:
  have h6F : 6 * F + D.nCap = F + F + F + F + D.nCap + F + F := by wr_omega
  rw [h6F]
  sep_apply lift_free_split hp (F + F + F + F + D.nCap + F) F
  sep_apply lift_free_split hp (F + F + F + F + D.nCap) F
  sep_apply lift_free_split hp (F + F + F + F) D.nCap
  sep_apply lift_free_split hp (F + F + F) F
  sep_apply lift_free_split hp (F + F) F
  sep_apply lift_free_split hp F F
  rw [lift_free_eq_list hp F, lift_free_eq_list (hp + F) F,
    lift_free_eq_list (hp + (F + F)) F, lift_free_eq_list (hp + (F + F + F)) F,
    lift_free_eq_list (hp + (F + F + F + F)) D.nCap,
    lift_free_eq_list (hp + (F + F + F + F + D.nCap)) F,
    lift_free_eq_list (hp + (F + F + F + F + D.nCap + F)) F]
  -- Call 1: `markOuterRim`
  sep_step from (F, rendT0 R_cap, rendT1 R_cap, rendT2 R_cap, R_cap.outer, List.replicate F 0)
  focus
    obtain ⟨hOlen, hOiff⟩ := phase2_isOuter_iff hR hDM
    wr_set isOuter := (markOuterRimSteps (rendT0 R_cap) (rendT1 R_cap) (rendT2 R_cap) R_cap.outer (List.replicate F 0) F).2
    -- Call 2: `markNotSurv`
    sep_step from (F, rendT0 R_cap, rendLab R_cap, isOuter, isMark, D.J.n, D.baseG, List.replicate F 0)
    focus
      obtain ⟨hNSlen, hNSiff⟩ := phase2_notSurv_iff D hR hDM isOuter isMark hOiff hMiff
      wr_set notSurv := (List.range F).map (notSurvEntry (rendT0 R_cap) (rendLab R_cap) isOuter isMark D.J.n D.baseG)
      -- Call 3: `bfsMap3` (BFS 1: `t1, t2, t0, notSurv` from `outer`)
      sep_step from (F, rendT1 R_cap, rendT2 R_cap, rendT0 R_cap, notSurv, R_cap.outer, List.replicate F 0)
        with hvisLen hqLen _ hvis01 hvis_iff
      focus
        have hvis1_iff := phase2_bfs1_iff D hR hDM notSurv vis hNSiff hvis01 hvis_iff
        -- Call 4: `markFlagVerts`
        sep_step from (F, rendLab R_cap, vis, List.replicate D.nCap 0)
        focus
          obtain ⟨hinVlen, hCElen, hinViff, hCEiff, hCE_t0, hCE_t2⟩ :=
            phase2_inCompV_and_isCompE_iff D hR hDM notSurv vis hNSiff hvis1_iff
          wr_set inCompV := markFlagVertsPrefix (rendLab R_cap) vis (List.replicate D.nCap 0) F
          -- Call 5: `buildCompE`
          sep_step from (F, rendT0 R_cap, rendLab R_cap, notSurv, inCompV, List.replicate F 0)
          focus
            wr_set isCompE := (List.range F).map (compEEntry (rendT0 R_cap) (rendLab R_cap) notSurv inCompV)
            -- Call 6: `computeT1Comp`
            have ht1_inv : ∀ x < F, (rendT1 R_cap).getD x 0 < F ∧ (rendT1 R_cap).getD ((rendT1 R_cap).getD x 0) 0 = x := by
              intro x hx; rw [rendT1_getD R_cap ⟨x, hx⟩, rendT1_getD R_cap (R_cap.map.t1 ⟨x, hx⟩), hM.t1_t1]
              exact ⟨(R_cap.map.t1 _).2, rfl⟩
            have ht2_inv : ∀ x < F, (rendT2 R_cap).getD x 0 < F ∧ (rendT2 R_cap).getD ((rendT2 R_cap).getD x 0) 0 = x := by
              intro x hx; rw [rendT2_getD R_cap ⟨x, hx⟩, rendT2_getD R_cap (R_cap.map.t2 ⟨x, hx⟩), hM.t2_t2]
              exact ⟨(R_cap.map.t2 _).2, rfl⟩
            sep_step from (F, rendT1 R_cap, rendT2 R_cap, isCompE, List.replicate F 0)
            focus
              obtain ⟨ht1cl, ht1c_lt, ht1c_eq, hσ_cl, hσ_inj, hσ_cov, ht2_t0⟩ :=
                phase2_t1Comp_spec hR hDM isCompE hCE_t2
              wr_set t1Comp := (List.range F).map (t1CompEntry (rendT1 R_cap) (rendT2 R_cap) isCompE (List.replicate F 0) F)
              -- Merge the 5 scratch arrays (`isOuter, notSurv, vis, qOut, inCompV`) into `Assn.block hp (4 * F + nCap)`!
              sep_apply lift_list_le_block_eq (a := hp) (l := isOuter) (n := F) hOlen
              sep_apply lift_list_le_block_eq (a := hp + F) (l := notSurv) (n := F) hNSlen
              sep_apply lift_list_le_block_eq (a := hp + (F + F)) (l := vis) (n := F) hvisLen
              sep_apply lift_list_le_block_eq (a := hp + (F + F + F)) (l := qOut) (n := F) hqLen
              sep_apply lift_list_le_block_eq (a := hp + (F + F + F + F)) (l := inCompV) (n := D.nCap) hinVlen
              sep_apply lift_block_merge (a := hp) (b := hp + F) (n := F) (m := F) rfl
              sep_apply lift_block_merge (a := hp) (b := hp + (F + F)) (n := F + F) (m := F) rfl
              sep_apply lift_block_merge (a := hp) (b := hp + (F + F + F)) (n := F + F + F) (m := F) rfl
              sep_apply lift_block_merge (a := hp) (b := hp + (F + F + F + F)) (n := F + F + F + F) (m := D.nCap) rfl
              sep_run
            all_goals
              try simp only [rendT1_length, rendT2_length]
              rfl
          all_goals
            try simp only [rendT0_length, rendLab_length, hinVlen]
            first | rfl | wr_omega | exact fun z hz => ⟨(ht012 z hz).1, (hlabB z hz).1, (hlabB z hz).2⟩
        all_goals
          try simp only [rendLab_length]
          rfl
      all_goals
        try simp only [rendT0_length, rendT1_length, rendT2_length]
        first | rfl | wr_omega | exact fun u hu => ⟨(ht012 u hu).2.1, (ht012 u hu).2.2, (ht012 u hu).1⟩
    all_goals
      try simp only [rendT0_length, rendLab_length, hOlen, hMlen, LiftInputData.nCap, LiftInputData.baseG, List.length_replicate] at *
      first | rfl | wr_omega | exact fun z hz => ⟨(ht012 z hz).1, (hlabB z hz).1, (hlabB z hz).2⟩
  all_goals
    try simp only [rendT0_length, rendT1_length, rendT2_length]
    rfl

/-! ## Section 5: `lift_phase3` (BFS 2, BFS 3 start, rotation to `a`, stack loop-erasure) -/

/-- Phase 3: locate `f_in`, run BFS 2 (`ReachIn`), mark `onW`/`repFlag`, find a valid start
`(v0, z_in)` (either on `Ω` or via BFS 3), rotate to `a`, and run stack loop-erasure writing
`C_D` at `stkF`, `D_algo` at `stkV`, storing `[stkF, stkV, lenD]` at `out3`, and returning `hp'`. -/
wram_def lift_phase3
    (findLabP bfsMap3P markOnWRepP findStartΩP bfs3StartP rotToReachP stackEraseP : ℕ)
    (pRcap, pΩ, nJ, nCap, isCompE, t1Comp, hp, out3) {
  F := mem[pRcap]
  pT0 := pRcap + 1
  pT1 := pT0 + F
  pT2 := pT1 + F
  pLab := pT2 + F
  outer := mem[pLab + F]
  lenΩ := mem[pΩ]
  inR := hp
  q2 := inR + F
  onW := q2 + F
  repFlag := onW + nCap
  startOut := repFlag + nCap
  visV := startOut + 2
  qV := visV + nCap
  bfsOut := qV + nCap
  posV := bfsOut + 3
  stkF := posV + nCap
  stkV := stkF + F
  hpEnd := stkV + F
  fIn := findLabP(pLab, F, nJ + 1)
  tmp := bfsMap3P(pT0, pT1, pT2, isCompE, fIn, F, inR, q2)
  tmp := markOnWRepP(pLab, F, isCompE, inR, onW, repFlag)
  found := findStartΩP(pT0, pT1, pLab, F, outer, pΩ + 1, lenΩ, onW, startOut)
  v0 := 0
  zIn := 0
  if found {
    v0 := mem[startOut]
    zIn := mem[startOut + 1]
  } else {
    tmp := bfs3StartP(pT0, pT2, pLab, F, pΩ + 1, lenΩ, t1Comp, onW, repFlag, visV, qV, bfsOut)
    v0 := mem[bfsOut]
    zIn := mem[bfsOut + 1]
  }
  a := rotToReachP(pT2, t1Comp, inR, F, zIn)
  lenD := stackEraseP(pT0, pLab, t1Comp, F, v0, a, posV, stkF, stkV)
  mem[out3] := stkF
  mem[out3 + 1] := stkV
  mem[out3 + 2] := lenD
  return hpEnd
}

def lift_phase3Spec (w : ℕ) : Spec (LiftInputData × Finset ℕ × Rendition × List ℕ × List ℕ × List ℕ) where
  pre := fun (D, B_cap, R_cap, isCompE, t1Comp, out3_0) args =>
    ⨆ (pRcap : ℕ) (pΩ : ℕ) (pCE : ℕ) (pT1C : ℕ) (hp : ℕ) (out3 : ℕ),
      let F := R_cap.map.F
      ⌜args = [pRcap, pΩ, D.J.n, D.nCap, pCE, pT1C, hp, out3] ∧
        D.IsValid ∧ DiskBagGuarantees D.S_cap_algo B_cap ∧
        R_cap.IsRendition D.S_cap_algo ∧ DiskCellStructure D.S_cap_algo B_cap R_cap ∧
        IsDiskMap D.S_cap_algo B_cap R_cap ∧
        out3_0.length = 3 ∧ isCompE.length = F ∧ t1Comp.length = F ∧
        (∀ z : Fin F, isCompE.getD z.1 0 ≠ 0 ↔ D.isCompEdge R_cap z) ∧
        (∀ x < F, isCompE.getD ((rendT0 R_cap).getD x 0) 0 ≠ 0 ↔ isCompE.getD x 0 ≠ 0) ∧
        (∀ x < F, isCompE.getD ((rendT2 R_cap).getD x 0) 0 ≠ 0 ↔ isCompE.getD x 0 ≠ 0) ∧
        (∀ x < F, t1Comp.getD x 0 < F) ∧
        (∀ z : Fin F, isCompE.getD z.1 0 ≠ 0 →
          t1Comp.getD z.1 0 = (LiftInputData.t1CompLoop R_cap.map.toMap
            (fun y => decide (isCompE.getD y.1 0 ≠ 0)) F (R_cap.map.t1 z)).1) ∧
        (∀ z < F, isCompE.getD z 0 ≠ 0 →
          let y := t1Comp.getD ((rendT2 R_cap).getD z 0) 0
          y < F ∧ isCompE.getD y 0 ≠ 0 ∧ (rendLab R_cap).getD y 0 = (rendLab R_cap).getD z 0) ∧
        (∀ a b, a < F → b < F → isCompE.getD a 0 ≠ 0 → isCompE.getD b 0 ≠ 0 →
          t1Comp.getD ((rendT2 R_cap).getD a 0) 0 = t1Comp.getD ((rendT2 R_cap).getD b 0) 0 → a = b) ∧
        (∀ z1 z2, z1 < F → z2 < F → isCompE.getD z1 0 ≠ 0 → isCompE.getD z2 0 ≠ 0 →
          (rendLab R_cap).getD z1 0 = (rendLab R_cap).getD z2 0 →
          ∃ k, (fun x => t1Comp.getD ((rendT2 R_cap).getD x 0) 0)^[k] z1 = z2 ∨
               (fun x => t1Comp.getD ((rendT2 R_cap).getD x 0) 0)^[k] z1 = (rendT2 R_cap).getD z2 0) ∧
        (∀ z < F, (rendLab R_cap).getD ((rendT0 R_cap).getD ((rendT2 R_cap).getD z 0) 0) 0 =
          (rendLab R_cap).getD ((rendT0 R_cap).getD z 0) 0) ∧
        pRcap + R_cap.encode.length < 2 ^ w ∧ pΩ + (encList D.Ω).length < 2 ^ w ∧
        pCE + F < 2 ^ w ∧ pT1C + F < 2 ^ w ∧
        hp + 4 * F + 5 * D.nCap + 5 < 2 ^ w ∧ out3 + 3 < 2 ^ w ∧
        F + 1 < 2 ^ w ∧ D.nCap + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      (pRcap ↦ F) * Assn.list (pRcap + 1) (rendT0 R_cap) *
      Assn.list (pRcap + 1 + F) (rendT1 R_cap) *
      Assn.list (pRcap + 1 + 2 * F) (rendT2 R_cap) *
      Assn.list (pRcap + 1 + 3 * F) (rendLab R_cap) *
      (pRcap + 1 + 4 * F ↦ R_cap.outer) *
      Assn.list pΩ (encList D.Ω) *
      Assn.list pCE isCompE * Assn.list pT1C t1Comp *
      Assn.free hp (4 * F + 5 * D.nCap + 5) * Assn.list out3 out3_0
  post := fun (D, _B_cap, R_cap, isCompE, t1Comp, _out3_0) args ret =>
    ⨆ (pRcap : ℕ) (pΩ : ℕ) (pCE : ℕ) (pT1C : ℕ) (hp : ℕ) (out3 : ℕ)
      (f_in : Fin R_cap.map.F) (C_D : List (Fin R_cap.map.F)) (D_algo : List ℕ),
      let F := R_cap.map.F
      let stkFPtr := hp + 2 * F + 5 * D.nCap + 5
      let stkVPtr := stkFPtr + F
      ⌜args = [pRcap, pΩ, D.J.n, D.nCap, pCE, pT1C, hp, out3] ∧
        ret = stkVPtr + F ∧
        0 < C_D.length ∧ C_D.length ≤ F ∧ D_algo.length = C_D.length ∧
        D.AlgoCycleValid R_cap f_in C_D D_algo⌝ *
      (pRcap ↦ F) * Assn.list (pRcap + 1) (rendT0 R_cap) *
      Assn.list (pRcap + 1 + F) (rendT1 R_cap) *
      Assn.list (pRcap + 1 + 2 * F) (rendT2 R_cap) *
      Assn.list (pRcap + 1 + 3 * F) (rendLab R_cap) *
      (pRcap + 1 + 4 * F ↦ R_cap.outer) *
      Assn.list pΩ (encList D.Ω) *
      Assn.list pCE isCompE * Assn.list pT1C t1Comp *
      Assn.block hp (2 * F + 5 * D.nCap + 5) *
      Assn.list stkFPtr (C_D.map Fin.val) *
      Assn.block (stkFPtr + C_D.length) (F - C_D.length) *
      Assn.list stkVPtr D_algo *
      Assn.block (stkVPtr + D_algo.length) (F - D_algo.length) *
      Assn.list out3 [stkFPtr, stkVPtr, C_D.length]

set_option maxHeartbeats 1600000 in
theorem lift_phase3_meets {w : ℕ} {prog : Program}
    {f findLabP bfsMap3P markOnWRepP findStartΩP bfs3StartP rotToReachP stackEraseP : ℕ}
    (hproc : prog.procs[f]? = some
      (lift_phase3 findLabP bfsMap3P markOnWRepP findStartΩP bfs3StartP rotToReachP stackEraseP))
    (hFind : Meets w prog findLabP ((lift_findLabFlagSpec w).withCost fun x _ => 40 * x.1 + 25))
    (hBfs : Meets w prog bfsMap3P ((lift_bfsMap3Spec w).withCost fun x _ => 170 * x.1 + 50))
    (hOnW : Meets w prog markOnWRepP ((lift_markOnWAndRepSpec w).withCost fun x _ => 75 * x.1 + 30))
    (hStartΩ : Meets w prog findStartΩP ((lift_findStartOnOmegaSpec w).withCost fun x _ =>
      60 * x.2.2.2.2.2.1.length + 60 * x.1 + 60))
    (hBfs3 : Meets w prog bfs3StartP ((lift_bfs3StartSpec w).withCost fun x _ =>
      55 * x.2.2.2.2.2.2.2.1.length + 100 * x.2.1 + 100 * x.1 + 80))
    (hRot : Meets w prog rotToReachP ((lift_rotToReachInSpec w).withCost fun x _ => 55 * x.1 + 30))
    (hStk : Meets w prog stackEraseP ((lift_stackLoopEraseSpec w).withCost fun x _ => 200 * x.1 + 45)) :
    Meets w prog f ((lift_phase3Spec w).withCost fun x _ =>
      710 * x.2.2.1.map.F + 105 * x.1.nCap + 120 * x.1.Ω.length + 650) := by
  sep_enter ⟨D, B_cap, R_cap, isCompE, t1Comp, out3_0⟩
    with hD hBG hR hDCS hDM hout3l hCEl ht1Cl hCEiff hCE_t0 hCE_t2 ht1c_lt ht1c_eq hσ_cl hσ_inj hσ_cov ht2_t0
         hfitRc hfitΩ hfitCE hfitT1C hfithp hfitOut hFfit hNfit hw1
  wr_set F := R_cap.map.F
  have hRlen := rendition_encode_length_eq R_cap
  have hDMp := diskMap_encode_props hR hDM
  have hM := hR.1.1
  have ht012 : ∀ x < F, (rendT0 R_cap).getD x 0 < F ∧ (rendT1 R_cap).getD x 0 < F ∧ (rendT2 R_cap).getD x 0 < F := by
    intro x hx; rw [rendT0_getD R_cap ⟨x, hx⟩, rendT1_getD R_cap ⟨x, hx⟩, rendT2_getD R_cap ⟨x, hx⟩]
    exact ⟨(R_cap.map.t0 _).2, (R_cap.map.t1 _).2, (R_cap.map.t2 _).2⟩
  have hlabB : ∀ z < F, 0 < (rendLab R_cap).getD z 0 ∧ (rendLab R_cap).getD z 0 - 1 < D.nCap := by
    intro z hz; exact ⟨(hDMp.2 ⟨z, hz⟩).2.2.1, (hDMp.2 ⟨z, hz⟩).2.2.2⟩
  have hΩ_lt : ∀ i < D.Ω.length, D.Ω.getD i 0 < D.nCap := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]
    have h1 : D.Ω[i]'hi < D.J.n := hD.2.1.2.2 _ (List.getElem_mem hi)
    unfold LiftInputData.nCap; wr_omega
  have hΩ_cons : encList D.Ω = D.Ω.length :: D.Ω := rfl
  sep_apply (congrArg (Assn.list pΩ) hΩ_cons)
  sep_apply Assn.list_cons pΩ D.Ω.length D.Ω
  sep_step -- F := mem[pRcap]
  sep_step -- pT0 := pRcap + 1
  sep_step; subst hpT1
  sep_step; subst hpT2
  sep_step; subst hpLab
  sep_step -- outer := mem[pLab + F]
  sep_step; subst hlenΩ
  sep_step -- inR := hp
  sep_step -- q2 := inR + F
  sep_step; subst honW
  sep_step; subst hrepFlag
  sep_step; subst hstartOut
  sep_step; subst hvisV
  sep_step; subst hqV
  sep_step; subst hbfsOut
  sep_step; subst hposV
  sep_step; subst hstkF
  sep_step; subst hstkV
  sep_step; subst hhpEnd
  -- Split `Assn.free hp (4 * F + 5 * nCap + 5)` into 11 zeroed arrays:
  have hheap : 4 * F + 5 * D.nCap + 5 =
      F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap + 3 + D.nCap + F + F := by wr_omega
  rw [hheap]
  sep_apply lift_free_split hp (F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap + 3 + D.nCap + F) F
  sep_apply lift_free_split hp (F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap + 3 + D.nCap) F
  sep_apply lift_free_split hp (F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap + 3) D.nCap
  sep_apply lift_free_split hp (F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap) 3
  sep_apply lift_free_split hp (F + F + D.nCap + D.nCap + 2 + D.nCap) D.nCap
  sep_apply lift_free_split hp (F + F + D.nCap + D.nCap + 2) D.nCap
  sep_apply lift_free_split hp (F + F + D.nCap + D.nCap) 2
  sep_apply lift_free_split hp (F + F + D.nCap) D.nCap
  sep_apply lift_free_split hp (F + F) D.nCap
  sep_apply lift_free_split hp F F
  rw [lift_free_eq_list hp F, lift_free_eq_list (hp + F) F,
    lift_free_eq_list (hp + (F + F)) D.nCap, lift_free_eq_list (hp + (F + F + D.nCap)) D.nCap,
    lift_free_eq_list (hp + (F + F + D.nCap + D.nCap)) 2,
    lift_free_eq_list (hp + (F + F + D.nCap + D.nCap + 2)) D.nCap,
    lift_free_eq_list (hp + (F + F + D.nCap + D.nCap + 2 + D.nCap)) D.nCap,
    lift_free_eq_list (hp + (F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap)) 3,
    lift_free_eq_list (hp + (F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap + 3)) D.nCap,
    lift_free_eq_list (hp + (F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap + 3 + D.nCap)) F,
    lift_free_eq_list (hp + (F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap + 3 + D.nCap + F)) F]
  -- Call 1: `findLabFlag(pLab, F, nJ + 1)`
  have hnJ1_fit : D.J.n + 1 < 2 ^ w := by unfold LiftInputData.nCap at *; wr_omega
  sep_step from (F, rendLab R_cap, D.J.n + 1)
  focus
    subst hfIn
    obtain ⟨hfIn_lt, hfIn_lab⟩ := phase3_findLab_spec D hD hBG hDCS
    wr_set fInNat := findLabFlagPrefix (rendLab R_cap) (D.J.n + 1) F
    let f_in : Fin F := ⟨fInNat, hfIn_lt⟩
    -- Call 2: `bfsMap3(pT0, pT1, pT2, isCompE, fIn, F, inR, q2)`
    sep_step from (F, rendT0 R_cap, rendT1 R_cap, rendT2 R_cap, isCompE, fInNat, List.replicate F 0)
      with hvisLen hqLen _ hvis01 hvis_iff
    focus
      have hCE_t2_fin : ∀ z : Fin F, D.isCompEdge R_cap (R_cap.map.t2 z) ↔ D.isCompEdge R_cap z := fun z => by
        rw [← hCEiff (R_cap.map.t2 z), ← hCEiff z, ← rendT2_getD R_cap z]; exact hCE_t2 z.1 z.2
      have hinR_iff := phase3_bfs2_iff D hR f_in isCompE vis hCEiff hCE_t2_fin hvis01 hvis_iff
      -- Call 3: `markOnWAndRep`
      sep_step from (F, rendLab R_cap, isCompE, vis, List.replicate D.nCap 0, List.replicate D.nCap 0)
      focus
        obtain ⟨honW_l, hrep_l, honW_iff, hrep_ok, hrep_cov⟩ :=
          phase3_onW_rep_spec D hR hDM f_in isCompE vis hCEiff hinR_iff
        wr_set onW := markOnWPrefix (rendLab R_cap) isCompE vis (List.replicate D.nCap 0) F
        wr_set repFlag := markRepPrefix (rendLab R_cap) isCompE (List.replicate D.nCap 0) F
        -- Call 4: `findStartOnOmega`
        sep_step from (F, rendT0 R_cap, rendT1 R_cap, rendLab R_cap, R_cap.outer, D.Ω, onW, List.replicate 2 0)
        focus
          subst hfound
          sep_step; sep_step -- v0 := 0; zIn := 0
          have hstartΩ := phase3_start_onOmega_valid D hD hR hDM f_in onW honW_iff
          -- Shared continuation helper once we have `(v0, z_in)` with `D.IsBfsStart R_cap f_in v0 z_in`!
          have hCE_t0_fin : ∀ z : Fin F, isCompE.getD (R_cap.map.t0 z).1 0 ≠ 0 ↔ isCompE.getD z.1 0 ≠ 0 := fun z => by
            rw [← rendT0_getD R_cap z]; exact hCE_t0 z.1 z.2
          have hCE_t2_fin' : ∀ z : Fin F, isCompE.getD (R_cap.map.t2 z).1 0 ≠ 0 ↔ isCompE.getD z.1 0 ≠ 0 := fun z => by
            rw [← rendT2_getD R_cap z]; exact hCE_t2 z.1 z.2
          have ht1c_ce_fin : ∀ z : Fin F, isCompE.getD z.1 0 ≠ 0 →
              isCompE.getD (t1Comp.getD (R_cap.map.t2 z).1 0) 0 ≠ 0 := fun z hkz => by
            rw [← rendT2_getD R_cap z]; exact (hσ_cl z.1 z.2 hkz).2.1
          sep_step with hfound_nz
          · -- Branch 1: `found ≠ 0` (`startOut` holds `[v0, zIn]`)
            rw [ite_eq_left hfound_nz]
            obtain ⟨hz_lt, hv0_lt, hStart⟩ := hstartΩ.1 hfound_nz
            wr_set v0_1 := (findOnWOmegaPrefix D.Ω onW D.Ω.length).2
            wr_set zIn_1 := (findOuterFlagPrefix (rendT0 R_cap) (rendT1 R_cap) (rendLab R_cap) R_cap.outer (v0_1 + 1) F).2
            sep_step -- seq_assoc
            sep_step; simp only [List.getElem_cons_zero] at hv0; subst hv0
            sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hzIn; subst hzIn
            -- Call `rotToReachIn`
            sep_step from (F, rendT2 R_cap, t1Comp, vis, zIn_1)
            focus
              subst ha
              obtain ⟨ha_lt, C_D, D_algo, hfst, hsnd, hlenC, hlenD, hposC, hleC, hACV⟩ :=
                phase3_rot_and_erase_valid D hD hBG hR hDCS hDM f_in hfIn_lab isCompE t1Comp vis
                  hCEiff hCE_t0_fin hCE_t2_fin' ht1c_eq ht1c_ce_fin hinR_iff v0_1 ⟨zIn_1, hz_lt⟩ hStart
              -- Call `stackLoopErase`
              sep_step from (F, D.nCap, rendT0 R_cap, rendLab R_cap, t1Comp, v0_1,
                rotToReachInList (rendT2 R_cap) t1Comp vis F zIn_1,
                List.replicate D.nCap 0, List.replicate F 0, List.replicate F 0)
                with hsfLen hsvLen hposLen htakeF htakeV hlenD_1
              focus
                rw [hlenC] at hlenD_1; subst hlenD_1
                -- Reassemble `encList D.Ω`, split `stkF`/`stkV` at `C_D.length`, merge all scratch blocks!
                sep_apply (Assn.list_cons pΩ D.Ω.length D.Ω).symm
                sep_apply (congrArg (Assn.list pΩ) hΩ_cons.symm)
                have hsf_split : stkF' = C_D.map Fin.val ++ stkF'.drop C_D.length := by
                  rw [← hfst, ← htakeF, hlenC, List.take_append_drop]
                have hsv_split : stkV' = D_algo ++ stkV'.drop D_algo.length := by
                  rw [hlenD, ← hsnd, ← htakeV, hlenC, List.take_append_drop]
                sep_apply (congrArg (Assn.list (hp + (F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap + 3 + D.nCap))) hsf_split)
                sep_apply Assn.list_append (hp + (F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap + 3 + D.nCap))
                  (C_D.map Fin.val) (stkF'.drop C_D.length)
                sep_apply (congrArg (Assn.list (hp + (F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap + 3 + D.nCap + F))) hsv_split)
                sep_apply Assn.list_append (hp + (F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap + 3 + D.nCap + F))
                  D_algo (stkV'.drop D_algo.length)
                -- Convert 9 scratch arrays into `Assn.block hp (2 * F + 5 * nCap + 5)`!
                sep_apply lift_list_le_block_eq (a := hp) (l := vis) (n := F) hvisLen
                sep_apply lift_list_le_block_eq (a := hp + F) (l := qOut) (n := F) hqLen
                sep_apply lift_list_le_block_eq (a := hp + (F + F)) (l := onW) (n := D.nCap) honW_l
                sep_apply lift_list_le_block_eq (a := hp + (F + F + D.nCap)) (l := repFlag) (n := D.nCap) hrep_l
                sep_apply lift_list_le_block_eq (a := hp + (F + F + D.nCap + D.nCap)) (l := [v0_1, zIn_1]) (n := 2) rfl
                sep_apply lift_list_le_block_eq (a := hp + (F + F + D.nCap + D.nCap + 2)) (l := List.replicate D.nCap 0) (n := D.nCap) List.length_replicate
                sep_apply lift_list_le_block_eq (a := hp + (F + F + D.nCap + D.nCap + 2 + D.nCap)) (l := List.replicate D.nCap 0) (n := D.nCap) List.length_replicate
                sep_apply lift_list_le_block_eq (a := hp + (F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap)) (l := List.replicate 3 0) (n := 3) List.length_replicate
                sep_apply lift_list_le_block_eq (a := hp + (F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap + 3)) (l := posV') (n := D.nCap) hposLen
                sep_apply lift_block_merge (a := hp) (b := hp + F) (n := F) (m := F) rfl
                sep_apply lift_block_merge (a := hp) (b := hp + (F + F)) (n := F + F) (m := D.nCap) rfl
                sep_apply lift_block_merge (a := hp) (b := hp + (F + F + D.nCap)) (n := F + F + D.nCap) (m := D.nCap) rfl
                sep_apply lift_block_merge (a := hp) (b := hp + (F + F + D.nCap + D.nCap)) (n := F + F + D.nCap + D.nCap) (m := 2) rfl
                sep_apply lift_block_merge (a := hp) (b := hp + (F + F + D.nCap + D.nCap + 2)) (n := F + F + D.nCap + D.nCap + 2) (m := D.nCap) rfl
                sep_apply lift_block_merge (a := hp) (b := hp + (F + F + D.nCap + D.nCap + 2 + D.nCap)) (n := F + F + D.nCap + D.nCap + 2 + D.nCap) (m := D.nCap) rfl
                sep_apply lift_block_merge (a := hp) (b := hp + (F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap)) (n := F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap) (m := 3) rfl
                sep_apply lift_block_merge (a := hp) (b := hp + (F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap + 3)) (n := F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap + 3) (m := D.nCap) rfl
                sep_apply lift_list_le_block_eq
                  (a := hp + (F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap + 3 + D.nCap) + (C_D.map Fin.val).length)
                  (l := stkF'.drop C_D.length) (n := F - C_D.length) (by simp [hsfLen])
                sep_apply lift_list_le_block_eq
                  (a := hp + (F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap + 3 + D.nCap + F) + D_algo.length)
                  (l := stkV'.drop D_algo.length) (n := F - D_algo.length) (by simp [hsvLen])
                have hsf_addr : hp + (F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap + 3 + D.nCap) + (C_D.map Fin.val).length =
                    hp + 2 * F + 5 * D.nCap + 5 + C_D.length := by simp; wr_omega
                rw [hsf_addr]
                sep_run
                have hout3_set :
                    ((out3_0.set 0 (hp + F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap + 3 + D.nCap)).set 1
                      (hp + F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap + 3 + D.nCap + F)).set 2 C_D.length =
                    [hp + 2 * F + 5 * D.nCap + 5, hp + 2 * F + 5 * D.nCap + 5 + F, C_D.length] := by
                  rcases List.length_eq_three.mp hout3l with ⟨a1, b1, c1, rfl⟩
                  simp only [List.set_cons_zero, List.set_cons_succ, List.cons.injEq, and_true]
                  exact ⟨by wr_omega, by wr_omega⟩
                rw [hout3_set]
                sep_exists pRcap, pΩ, pCE, pT1C, hp, out3, f_in, C_D, D_algo
              all_goals
                try simp only [rendT0_length, rendLab_length]
                first
                | rfl
                | wr_omega
                | exact fun x hx => ⟨(ht012 x hx).1, ht1c_lt x hx, (hlabB x hx).1, (hlabB x hx).2⟩
            all_goals
              try simp only [rendT2_length]
              first
              | rfl
              | wr_omega
              | exact fun x hx => ⟨(ht012 x hx).2.2, ht1c_lt x hx⟩
          · -- Branch 2: `found = 0` (run BFS 3 via `bfs3StartP`)
            rw [ite_eq_right (show ¬ (findOnWOmegaPrefix D.Ω onW D.Ω.length).1 ≠ 0 by wr_omega)]
            have hΩ_all0 := hstartΩ.2 (by wr_omega)
            have ht0_inv : ∀ z < F, (rendT0 R_cap).getD z 0 < F ∧
                (rendT0 R_cap).getD ((rendT0 R_cap).getD z 0) 0 = z ∧
                (rendT2 R_cap).getD z 0 < F ∧ 0 < (rendLab R_cap).getD z 0 ∧ (rendLab R_cap).getD z 0 - 1 < D.nCap := by
              intro z hz
              refine ⟨(ht012 z hz).1, ?_, (ht012 z hz).2.2, (hlabB z hz).1, (hlabB z hz).2⟩
              rw [rendT0_getD R_cap ⟨z, hz⟩, rendT0_getD R_cap (R_cap.map.t0 ⟨z, hz⟩), hM.t0_t0]
            sep_step -- seq_assoc
            sep_step from (F, D.nCap, rendT0 R_cap, rendT2 R_cap, rendLab R_cap, isCompE, t1Comp, D.Ω, onW, repFlag,
              List.replicate D.nCap 0, List.replicate D.nCap 0, List.replicate 3 0)
              with houtLen' hΩvis hInvBfs
            focus
              have hΩ_not_onW : ∀ w0 ∈ D.Ω, onW.getD w0 0 = 0 := by
                intro w0 hw0; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw0
                have := (hΩ_all0 i hi).2; rwa [List.getD_eq_getElem _ _ hi] at this
              obtain ⟨_, hz_lt, hv0_lt, hStart⟩ :=
                phase3_start_bfs3_valid D hD hBG hR hDCS hDM f_in hfIn_lab isCompE onW visV' qV' out' tail
                  hCEiff honW_iff hΩ_not_onW hΩvis hInvBfs
              wr_set v0_2 := out'.getD 0 0
              wr_set zIn_2 := out'.getD 1 0
              have hout0_g : out'[0]'(by wr_omega) = v0_2 := (List.getD_eq_getElem out' 0 (by wr_omega)).symm
              have hout1_g : out'[1]'(by wr_omega) = zIn_2 := (List.getD_eq_getElem out' 0 (by wr_omega)).symm
              sep_step -- seq_assoc
              sep_step -- v0 := mem[bfsOut]
              sep_step -- zIn := mem[bfsOut + 1]
              rw [hout0_g, hout1_g]
              -- Call `rotToReachIn`
              sep_step from (F, rendT2 R_cap, t1Comp, vis, zIn_2)
              focus
                subst ha
                obtain ⟨ha_lt, C_D, D_algo, hfst, hsnd, hlenC, hlenD, hposC, hleC, hACV⟩ :=
                  phase3_rot_and_erase_valid D hD hBG hR hDCS hDM f_in hfIn_lab isCompE t1Comp vis
                    hCEiff hCE_t0_fin hCE_t2_fin' ht1c_eq ht1c_ce_fin hinR_iff v0_2 ⟨zIn_2, hz_lt⟩ hStart
                -- Call `stackLoopErase`
                sep_step from (F, D.nCap, rendT0 R_cap, rendLab R_cap, t1Comp, v0_2,
                  rotToReachInList (rendT2 R_cap) t1Comp vis F zIn_2,
                  List.replicate D.nCap 0, List.replicate F 0, List.replicate F 0)
                  with hsfLen hsvLen hposLen htakeF htakeV hlenD_1
                focus
                  rw [hlenC] at hlenD_1; subst hlenD_1
                  sep_apply (Assn.list_cons pΩ D.Ω.length D.Ω).symm
                  sep_apply (congrArg (Assn.list pΩ) hΩ_cons.symm)
                  have hsf_split : stkF' = C_D.map Fin.val ++ stkF'.drop C_D.length := by
                    rw [← hfst, ← htakeF, hlenC, List.take_append_drop]
                  have hsv_split : stkV' = D_algo ++ stkV'.drop D_algo.length := by
                    rw [hlenD, ← hsnd, ← htakeV, hlenC, List.take_append_drop]
                  sep_apply (congrArg (Assn.list (hp + (F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap + 3 + D.nCap))) hsf_split)
                  sep_apply Assn.list_append (hp + (F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap + 3 + D.nCap))
                    (C_D.map Fin.val) (stkF'.drop C_D.length)
                  sep_apply (congrArg (Assn.list (hp + (F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap + 3 + D.nCap + F))) hsv_split)
                  sep_apply Assn.list_append (hp + (F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap + 3 + D.nCap + F))
                    D_algo (stkV'.drop D_algo.length)
                  sep_apply lift_list_le_block_eq (a := hp) (l := vis) (n := F) hvisLen
                  sep_apply lift_list_le_block_eq (a := hp + F) (l := qOut) (n := F) hqLen
                  sep_apply lift_list_le_block_eq (a := hp + (F + F)) (l := onW) (n := D.nCap) honW_l
                  sep_apply lift_list_le_block_eq (a := hp + (F + F + D.nCap)) (l := repFlag) (n := D.nCap) hrep_l
                  sep_apply lift_list_le_block_eq (a := hp + (F + F + D.nCap + D.nCap)) (l := List.replicate 2 0) (n := 2) List.length_replicate
                  sep_apply lift_list_le_block_eq (a := hp + (F + F + D.nCap + D.nCap + 2)) (l := visV') (n := D.nCap) hInvBfs.1
                  sep_apply lift_list_le_block_eq (a := hp + (F + F + D.nCap + D.nCap + 2 + D.nCap)) (l := qV') (n := D.nCap) hInvBfs.2.1
                  sep_apply lift_list_le_block_eq (a := hp + (F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap)) (l := out') (n := 3) houtLen'
                  sep_apply lift_list_le_block_eq (a := hp + (F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap + 3)) (l := posV') (n := D.nCap) hposLen
                  sep_apply lift_block_merge (a := hp) (b := hp + F) (n := F) (m := F) rfl
                  sep_apply lift_block_merge (a := hp) (b := hp + (F + F)) (n := F + F) (m := D.nCap) rfl
                  sep_apply lift_block_merge (a := hp) (b := hp + (F + F + D.nCap)) (n := F + F + D.nCap) (m := D.nCap) rfl
                  sep_apply lift_block_merge (a := hp) (b := hp + (F + F + D.nCap + D.nCap)) (n := F + F + D.nCap + D.nCap) (m := 2) rfl
                  sep_apply lift_block_merge (a := hp) (b := hp + (F + F + D.nCap + D.nCap + 2)) (n := F + F + D.nCap + D.nCap + 2) (m := D.nCap) rfl
                  sep_apply lift_block_merge (a := hp) (b := hp + (F + F + D.nCap + D.nCap + 2 + D.nCap)) (n := F + F + D.nCap + D.nCap + 2 + D.nCap) (m := D.nCap) rfl
                  sep_apply lift_block_merge (a := hp) (b := hp + (F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap)) (n := F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap) (m := 3) rfl
                  sep_apply lift_block_merge (a := hp) (b := hp + (F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap + 3)) (n := F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap + 3) (m := D.nCap) rfl
                  sep_apply lift_list_le_block_eq
                    (a := hp + (F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap + 3 + D.nCap) + (C_D.map Fin.val).length)
                    (l := stkF'.drop C_D.length) (n := F - C_D.length) (by simp [hsfLen])
                  sep_apply lift_list_le_block_eq
                    (a := hp + (F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap + 3 + D.nCap + F) + D_algo.length)
                    (l := stkV'.drop D_algo.length) (n := F - D_algo.length) (by simp [hsvLen])
                  have hsf_addr : hp + (F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap + 3 + D.nCap) + (C_D.map Fin.val).length =
                      hp + 2 * F + 5 * D.nCap + 5 + C_D.length := by simp; wr_omega
                  rw [hsf_addr]
                  sep_run
                  have hout3_set :
                      ((out3_0.set 0 (hp + F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap + 3 + D.nCap)).set 1
                        (hp + F + F + D.nCap + D.nCap + 2 + D.nCap + D.nCap + 3 + D.nCap + F)).set 2 C_D.length =
                      [hp + 2 * F + 5 * D.nCap + 5, hp + 2 * F + 5 * D.nCap + 5 + F, C_D.length] := by
                    rcases List.length_eq_three.mp hout3l with ⟨a1, b1, c1, rfl⟩
                    simp only [List.set_cons_zero, List.set_cons_succ, List.cons.injEq, and_true]
                    exact ⟨by wr_omega, by wr_omega⟩
                  rw [hout3_set]
                  sep_exists pRcap, pΩ, pCE, pT1C, hp, out3, f_in, C_D, D_algo
                all_goals
                  try simp only [rendT0_length, rendLab_length]
                  first
                  | rfl
                  | wr_omega
                  | exact fun x hx => ⟨(ht012 x hx).1, ht1c_lt x hx, (hlabB x hx).1, (hlabB x hx).2⟩
              all_goals
                try simp only [rendT2_length]
                first
                | rfl
                | wr_omega
                | exact fun x hx => ⟨(ht012 x hx).2.2, ht1c_lt x hx⟩
            all_goals
              try simp only [rendT0_length, rendT2_length, rendLab_length, hCEl, honW_l, hrep_l,
                encList, List.length_cons, List.length_replicate] at *
              first
              | rfl
              | wr_omega
        all_goals
          try simp only [rendT0_length, rendT1_length, rendLab_length, honW_l, encList, List.length_cons] at *
          first
          | rfl
          | wr_omega
          | exact fun x hx => ⟨(ht012 x hx).1, (ht012 x hx).2.1⟩
      all_goals
        try simp only [rendLab_length]
        rfl
    all_goals
      try simp only [rendT0_length, rendT1_length, rendT2_length]
      rfl
  all_goals
    try simp only [rendLab_length]
    rfl

end MinorDecomp
