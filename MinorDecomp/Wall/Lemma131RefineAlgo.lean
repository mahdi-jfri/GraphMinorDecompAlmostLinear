module

public import MinorDecomp.Wall.Lemma131DiskTraced
public import MinorDecomp.Wall.Lemma131UnpackCells
public import WordRAM.Sep.Spec
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# In-Place `IsDiskMap` Chord Refinement for Lemma 13.1

Implements and verifies the linear-time Word-RAM chord-refinement procedures matching
`diskRefineCell`, `diskRefineFold`, `diskRefineBase`, and `diskRefineShrunk`
(`MinorDecomp/Wall/Lemma131MapTables.lean` and `Lemma131DiskTraced.lean`):

1. `addMapEdge`: performs `BaseMap.addEdge M x y` in place on the flat map arrays `(t0, t1, t2, lab)`
   of capacity `capF ≥ M.F + 4` in `O(1)` time. Writing the four `t1` corner updates in reverse
   priority order (`t1 y`, `y`, `t1 x`, `x`) matches `Map.addEdge` unconditionally.
2. `refineCell3`: performs the three `addMapEdge` calls for a 3-terminal non-vortex cell in `O(1)`.
3. `refineOneCell`: refines cell `i` (skipping `i = center`), writing `cBase[i]` and `cShrunk[i]`.
4. `refineOrdCells`: loops `i = 0 .. nC - 1` calling `refineOneCell`, building the exact tables
   of `(diskRefineFold M₀ cells center nC).toNodeMap`, `cBase`, and `cShrunk` in `O(nC + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp.Wall

private lemma list_set_pref_at' {D pref : List ℕ} {i v : ℕ}
    (hi : pref.length = i) (hlt : i < D.length) :
    (pref ++ D.drop i).set i v = (pref ++ [v]) ++ D.drop (i + 1) := by
  subst hi
  rw [List.set_append, ite_eq_right (by wr_omega), Nat.sub_self, List.append_assoc, List.singleton_append]
  congr 1
  rw [← List.cons_getElem_drop_succ (h := hlt), List.set_cons_zero]

/-! ## 1. Pure Array-Update Bridges for `BaseMap.addEdge` -/

private lemma set_quad_tail_eq {A B : List ℕ} {n capF v0 v1 v2 v3 : ℕ}
    (hA : A.length = n) (hB : B.length = n + 4) (hcap : n + 4 ≤ capF)
    (h_old : ∀ k (hk : k < n), B[k]'(by wr_omega) = A[k]'(by wr_omega))
    (h0 : B[n]'(by wr_omega) = v0) (h1 : B[n + 1]'(by wr_omega) = v1)
    (h2 : B[n + 2]'(by wr_omega) = v2) (h3 : B[n + 3]'(by wr_omega) = v3) :
    let D := List.replicate capF 0
    let a0 := A ++ D.drop n
    ((((a0.set n v0).set (n + 1) v1).set (n + 2) v2).set (n + 3) v3) = B ++ D.drop (n + 4) := by
  intro D a0
  have ha0 : a0.length = capF := by simp [a0, hA, D]; wr_omega
  apply List.ext_getElem
  · simp [ha0, hB, D]; wr_omega
  · intro k hk1 hk2
    have hk_cap : k < capF := by simpa [ha0] using hk1
    by_cases c3 : k = n + 3
    · subst c3; rw [List.getElem_set_self (by simp [ha0]; wr_omega), List.getElem_append_left (by wr_omega), h3]
    · rw [List.getElem_set_ne (Ne.symm c3) (by simp [ha0]; wr_omega)]
      by_cases c2 : k = n + 2
      · subst c2; rw [List.getElem_set_self (by simp [ha0]; wr_omega), List.getElem_append_left (by wr_omega), h2]
      · rw [List.getElem_set_ne (Ne.symm c2) (by simp [ha0]; wr_omega)]
        by_cases c1 : k = n + 1
        · subst c1; rw [List.getElem_set_self (by simp [ha0]; wr_omega), List.getElem_append_left (by wr_omega), h1]
        · rw [List.getElem_set_ne (Ne.symm c1) (by simp [ha0]; wr_omega)]
          by_cases c0 : k = n
          · subst c0; rw [List.getElem_set_self (by simp [ha0]; wr_omega), List.getElem_append_left (by wr_omega), h0]
          · rw [List.getElem_set_ne (Ne.symm c0) (by simp [ha0]; wr_omega)]
            by_cases hlt : k < n
            · rw [List.getElem_append_left (by wr_omega), List.getElem_append_left (by wr_omega), h_old k hlt]
            · rw [List.getElem_append_right (by wr_omega), List.getElem_append_right (by wr_omega)]; simp [D]

private lemma addEdge_t0_writes (M : BaseMap) (x y : Fin M.F) {capF : ℕ} (hcap : M.F + 4 ≤ capF) :
    let D := List.replicate capF 0
    let a0 := mapT0Table M.toMap ++ D.drop M.F
    ((((a0.set M.F (M.F + 1)).set (M.F + 1) M.F).set (M.F + 2) (M.F + 3)).set (M.F + 3) (M.F + 2)) =
      mapT0Table (M.addEdge x y).toMap ++ D.drop (M.F + 4) :=
  set_quad_tail_eq (mapT0Table_length _) (mapT0Table_length _) hcap
    (fun k hk => by simp [mapT0Table, BaseMap.addEdge, Map.addEdge, Map.extT0, Map.oldFlag, hk])
    (by simp [mapT0Table, BaseMap.addEdge, Map.addEdge, Map.extT0, Map.newFlag1])
    (by simp [mapT0Table, BaseMap.addEdge, Map.addEdge, Map.extT0, Map.newFlag0])
    (by simp [mapT0Table, BaseMap.addEdge, Map.addEdge, Map.extT0, Map.newFlag3])
    (by simp [mapT0Table, BaseMap.addEdge, Map.addEdge, Map.extT0, Map.newFlag2])

private lemma addEdge_t2_writes (M : BaseMap) (x y : Fin M.F) {capF : ℕ} (hcap : M.F + 4 ≤ capF) :
    let D := List.replicate capF 0
    let a0 := mapT2Table M.toMap ++ D.drop M.F
    ((((a0.set M.F (M.F + 2)).set (M.F + 1) (M.F + 3)).set (M.F + 2) M.F).set (M.F + 3) (M.F + 1)) =
      mapT2Table (M.addEdge x y).toMap ++ D.drop (M.F + 4) :=
  set_quad_tail_eq (mapT2Table_length _) (mapT2Table_length _) hcap
    (fun k hk => by simp [mapT2Table, BaseMap.addEdge, Map.addEdge, Map.extT2, Map.oldFlag, hk])
    (by simp [mapT2Table, BaseMap.addEdge, Map.addEdge, Map.extT2, Map.newFlag2])
    (by simp [mapT2Table, BaseMap.addEdge, Map.addEdge, Map.extT2, Map.newFlag3])
    (by simp [mapT2Table, BaseMap.addEdge, Map.addEdge, Map.extT2, Map.newFlag0])
    (by simp [mapT2Table, BaseMap.addEdge, Map.addEdge, Map.extT2, Map.newFlag1])

private lemma addEdge_lab_writes (M : BaseMap) (x y : Fin M.F) {capF : ℕ} (hcap : M.F + 4 ≤ capF) :
    let D := List.replicate capF 0
    let a0 := nodeMapLabTable M.toNodeMap ++ D.drop M.F
    let lx := (M.lab x).getD 0
    let ly := (M.lab y).getD 0
    ((((a0.set M.F lx).set (M.F + 1) ly).set (M.F + 2) lx).set (M.F + 3) ly) =
      nodeMapLabTable (M.addEdge x y).toNodeMap ++ D.drop (M.F + 4) :=
  set_quad_tail_eq (nodeMapLabTable_length _) (nodeMapLabTable_length _) hcap
    (fun k hk => by simp [nodeMapLabTable, BaseMap.addEdge, hk])
    (by simp [nodeMapLabTable, BaseMap.addEdge])
    (by simp [nodeMapLabTable, BaseMap.addEdge])
    (by simp [nodeMapLabTable, BaseMap.addEdge])
    (by simp [nodeMapLabTable, BaseMap.addEdge])

private lemma addEdge_t1_writes (M : BaseMap) (x y : Fin M.F) {capF : ℕ} (hcap : M.F + 4 ≤ capF) :
    let D := List.replicate capF 0
    let a0 := mapT1Table M.toMap ++ D.drop M.F
    let tx := (M.t1 x).1
    let ty := (M.t1 y).1
    let a1 := (((a0.set ty (M.F + 1)).set y.1 (M.F + 3)).set tx (M.F + 2)).set x.1 M.F
    ((((a1.set M.F x.1).set (M.F + 1) ty).set (M.F + 2) tx).set (M.F + 3) y.1) =
      mapT1Table (M.addEdge x y).toMap ++ D.drop (M.F + 4) := by
  intro D a0 tx ty a1
  have ha0_len : a0.length = capF := by simp [a0, mapT1Table_length, D]; wr_omega
  have ha1_len : a1.length = capF := by simp [a1, ha0_len]
  apply List.ext_getElem
  · simp [ha1_len, mapT1Table_length, D]; wr_omega
  · intro k hk1 hk2
    have hk_cap : k < capF := by simpa [ha1_len] using hk1
    have hF4 : (M.addEdge x y).F = M.F + 4 := rfl
    by_cases h3 : k = M.F + 3
    · subst h3
      rw [List.getElem_set_self (by simp [ha1_len]; wr_omega),
          List.getElem_append_left (by rw [mapT1Table_length, hF4]; wr_omega)]
      simp [mapT1Table, BaseMap.addEdge, Map.addEdge, Map.oldFlag]
    · rw [List.getElem_set_ne (Ne.symm h3) (by simp [ha1_len]; wr_omega)]
      by_cases h2 : k = M.F + 2
      · subst h2
        rw [List.getElem_set_self (by simp [ha1_len]; wr_omega),
            List.getElem_append_left (by rw [mapT1Table_length, hF4]; wr_omega)]
        simp [mapT1Table, BaseMap.addEdge, Map.addEdge, Map.oldFlag, tx]
      · rw [List.getElem_set_ne (Ne.symm h2) (by simp [ha1_len]; wr_omega)]
        by_cases h1 : k = M.F + 1
        · subst h1
          rw [List.getElem_set_self (by simp [ha1_len]; wr_omega),
              List.getElem_append_left (by rw [mapT1Table_length, hF4]; wr_omega)]
          simp [mapT1Table, BaseMap.addEdge, Map.addEdge, Map.oldFlag, ty]
        · rw [List.getElem_set_ne (Ne.symm h1) (by simp [ha1_len]; wr_omega)]
          by_cases h0 : k = M.F
          · subst h0
            rw [List.getElem_set_self (by simp [ha1_len]; wr_omega),
                List.getElem_append_left (by rw [mapT1Table_length, hF4]; wr_omega)]
            simp [mapT1Table, BaseMap.addEdge, Map.addEdge, Map.oldFlag]
          · rw [List.getElem_set_ne (Ne.symm h0) (by simp [ha1_len]; wr_omega)]
            by_cases hlt : k < M.F
            · rw [List.getElem_append_left (by rw [mapT1Table_length, hF4]; wr_omega)]
              simp only [mapT1Table, List.getElem_map, List.getElem_finRange, BaseMap.addEdge, Map.addEdge, Fin.val_cast]
              rw [dite_eq_left hlt]
              simp only [Fin.ext_iff]
              dsimp only [a1]
              by_cases hkx : k = x.1
              · subst hkx; simp only [↓reduceIte]; rw [List.getElem_set_self (by simp [ha0_len]; wr_omega)]; rfl
              · simp only [hkx, ↓reduceIte]
                rw [List.getElem_set_ne (Ne.symm hkx) (by simp [ha0_len]; wr_omega)]
                by_cases hktx : k = tx
                · subst hktx; simp only [tx, ↓reduceIte]; rw [List.getElem_set_self (by simp [ha0_len]; wr_omega)]; rfl
                · simp only [show k ≠ (M.t1 x).1 from hktx, ↓reduceIte]
                  rw [List.getElem_set_ne (Ne.symm hktx) (by simp [ha0_len]; wr_omega)]
                  by_cases hky : k = y.1
                  · subst hky; simp only [↓reduceIte]; rw [List.getElem_set_self (by simp [ha0_len]; wr_omega)]; rfl
                  · simp only [hky, ↓reduceIte]
                    rw [List.getElem_set_ne (Ne.symm hky) (by simp [ha0_len]; wr_omega)]
                    by_cases hkty : k = ty
                    · subst hkty; simp only [ty, ↓reduceIte]; rw [List.getElem_set_self (by simp [ha0_len]; wr_omega)]; rfl
                    · simp only [show k ≠ (M.t1 y).1 from hkty, ↓reduceIte]
                      rw [List.getElem_set_ne (Ne.symm hkty) (by simp [ha0_len]; wr_omega),
                          List.getElem_append_left (by rw [mapT1Table_length]; exact hlt)]
                      simp [mapT1Table, Map.oldFlag]
            · have hne1 : k ≠ x.1 := by wr_omega
              have hne2 : k ≠ tx := by have := (M.t1 x).2; wr_omega
              have hne3 : k ≠ y.1 := by wr_omega
              have hne4 : k ≠ ty := by have := (M.t1 y).2; wr_omega
              dsimp only [a1]
              rw [List.getElem_set_ne (Ne.symm hne1) (by simp [ha0_len]; wr_omega),
                  List.getElem_set_ne (Ne.symm hne2) (by simp [ha0_len]; wr_omega),
                  List.getElem_set_ne (Ne.symm hne3) (by simp [ha0_len]; wr_omega),
                  List.getElem_set_ne (Ne.symm hne4) (by simp [ha0_len]; wr_omega),
                  List.getElem_append_right (by rw [mapT1Table_length]; wr_omega),
                  List.getElem_append_right (by rw [mapT1Table_length, hF4]; wr_omega)]
              simp [D]

/-! ## 2. `writeQuad` and `addMapEdge`: `O(1)` In-Place `BaseMap.addEdge` -/

/-- Write four consecutive words `[v0, v1, v2, v3]` into `arr[idx .. idx + 3]`. -/
wram_def writeQuad (arr, idx, v0, v1, v2, v3) {
  mem[arr + idx] := v0
  mem[arr + idx + 1] := v1
  mem[arr + idx + 2] := v2
  mem[arr + idx + 3] := v3
  return 0
}

/-- Specification of `writeQuad`. -/
def writeQuadSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (A, idx, v0, v1, v2, v3) args =>
    ⨆ (pA : ℕ),
      ⌜args = [pA, idx, v0, v1, v2, v3] ∧
        idx + 4 ≤ A.length ∧
        v0 < 2 ^ w ∧ v1 < 2 ^ w ∧ v2 < 2 ^ w ∧ v3 < 2 ^ w ∧
        pA + A.length < 2 ^ w⌝ *
      Assn.list pA A
  post := fun (A, idx, v0, v1, v2, v3) args ret =>
    ⨆ (pA : ℕ),
      ⌜args = [pA, idx, v0, v1, v2, v3] ∧ ret = 0⌝ *
      Assn.list pA ((((A.set idx v0).set (idx + 1) v1).set (idx + 2) v2).set (idx + 3) v3)

def writeQuadCost : ℕ := 35

theorem writeQuad_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some writeQuad) :
    Meets w p f ((writeQuadSpec w).withCost fun _ _ => writeQuadCost) := by
  sep_enter ⟨A, idx, v0, v1, v2, v3⟩ with hle hv0 hv1 hv2 hv3 hpA
  dsimp only [writeQuadCost]
  have h1 : (A.set idx v0).length = A.length := List.length_set
  have h2 : ((A.set idx v0).set (idx + 1) v1).length = A.length := by simp only [List.length_set]
  have h3 : (((A.set idx v0).set (idx + 1) v1).set (idx + 2) v2).length = A.length := by
    simp only [List.length_set]
  sep_step; sep_step; sep_step; sep_step; sep_step

/-- Perform `BaseMap.addEdge M x y` in place on `(t0, t1, t2, lab)` and return `curF + 4`. -/
wram_def addMapEdge (writeQuadP : ℕ) (t0Ptr, t1Ptr, t2Ptr, labPtr, curF, x, y) {
  tx := mem[t1Ptr + x]
  ty := mem[t1Ptr + y]
  lx := mem[labPtr + x]
  ly := mem[labPtr + y]
  f1 := curF + 1
  f2 := curF + 2
  f3 := curF + 3
  tmp := writeQuadP(t0Ptr, curF, f1, curF, f3, f2)
  tmp := writeQuadP(t2Ptr, curF, f2, f3, curF, f1)
  mem[t1Ptr + ty] := f1
  mem[t1Ptr + y] := f3
  mem[t1Ptr + tx] := f2
  mem[t1Ptr + x] := curF
  tmp := writeQuadP(t1Ptr, curF, x, ty, tx, y)
  tmp := writeQuadP(labPtr, curF, lx, ly, lx, ly)
  res := curF + 4
  return res
}

/-- Specification of `addMapEdge` (unconditional in `M, x, y`). -/
def addMapEdgeSpec (w : ℕ) : Spec (Σ (M : BaseMap), Fin M.F × Fin M.F × ℕ) where
  pre := fun ⟨M, x, y, capF⟩ args =>
    let D := List.replicate capF 0
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, M.F, x.1, y.1] ∧
        M.F + 4 ≤ capF ∧
        pT0 + capF < 2 ^ w ∧ pT1 + capF < 2 ^ w ∧ pT2 + capF < 2 ^ w ∧ pLab + capF < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table M.toMap ++ D.drop M.F) *
      Assn.list pT1 (mapT1Table M.toMap ++ D.drop M.F) *
      Assn.list pT2 (mapT2Table M.toMap ++ D.drop M.F) *
      Assn.list pLab (nodeMapLabTable M.toNodeMap ++ D.drop M.F)
  post := fun ⟨M, x, y, capF⟩ args ret =>
    let M' := M.addEdge x y
    let D := List.replicate capF 0
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, M.F, x.1, y.1] ∧ ret = M'.F⌝ *
      Assn.list pT0 (mapT0Table M'.toMap ++ D.drop M'.F) *
      Assn.list pT1 (mapT1Table M'.toMap ++ D.drop M'.F) *
      Assn.list pT2 (mapT2Table M'.toMap ++ D.drop M'.F) *
      Assn.list pLab (nodeMapLabTable M'.toNodeMap ++ D.drop M'.F)

def addMapEdgeCost : ℕ := 4 * writeQuadCost + 110

theorem addMapEdge_meets {w : ℕ} {p : Program} {f writeQuadP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (addMapEdge writeQuadP))
    (hWQ : Meets w p writeQuadP ((writeQuadSpec w).withCost fun _ _ => writeQuadCost)) :
    Meets w p f ((addMapEdgeSpec w).withCost fun _ _ => addMapEdgeCost) := by
  sep_enter ⟨M, x, y, capF⟩ with hcap hpT0 hpT1 hpT2 hpLab
  dsimp only [addMapEdgeCost]
  have hL0 : (mapT0Table M.toMap ++ (List.replicate capF 0).drop M.F).length = capF := by
    simp [mapT0Table_length]; wr_omega
  have hL1 : (mapT1Table M.toMap ++ (List.replicate capF 0).drop M.F).length = capF := by
    simp [mapT1Table_length]; wr_omega
  have hL2 : (mapT2Table M.toMap ++ (List.replicate capF 0).drop M.F).length = capF := by
    simp [mapT2Table_length]; wr_omega
  have hLL : (nodeMapLabTable M.toNodeMap ++ (List.replicate capF 0).drop M.F).length = capF := by
    simp [nodeMapLabTable_length]; wr_omega
  have htx : (mapT1Table M.toMap ++ (List.replicate capF 0).drop M.F)[x.1]'(by rw [hL1]; wr_omega) = (M.t1 x).1 := by
    rw [List.getElem_append_left (by rw [mapT1Table_length]; exact x.2)]; simp [mapT1Table]
  have hty : (mapT1Table M.toMap ++ (List.replicate capF 0).drop M.F)[y.1]'(by rw [hL1]; wr_omega) = (M.t1 y).1 := by
    rw [List.getElem_append_left (by rw [mapT1Table_length]; exact y.2)]; simp [mapT1Table]
  have hlx : (nodeMapLabTable M.toNodeMap ++ (List.replicate capF 0).drop M.F)[x.1]'(by rw [hLL]; wr_omega) = (M.lab x).getD 0 := by
    rw [List.getElem_append_left (by rw [nodeMapLabTable_length]; exact x.2)]; simp [nodeMapLabTable]
  have hly : (nodeMapLabTable M.toNodeMap ++ (List.replicate capF 0).drop M.F)[y.1]'(by rw [hLL]; wr_omega) = (M.lab y).getD 0 := by
    rw [List.getElem_append_left (by rw [nodeMapLabTable_length]; exact y.2)]; simp [nodeMapLabTable]
  have htx_lt : (M.t1 x).1 < M.F := (M.t1 x).2
  have hty_lt : (M.t1 y).1 < M.F := (M.t1 y).2
  have hx_lt : x.1 < M.F := x.2
  have hy_lt : y.1 < M.F := y.2
  sep_step; subst tx; rw [htx]
  sep_step; subst ty; rw [hty]
  sep_step; subst lx; rw [hlx]
  sep_step; subst ly; rw [hly]
  sep_step; try subst f1
  sep_step; try subst f2
  sep_step; try subst f3
  sep_step from (mapT0Table M.toMap ++ (List.replicate capF 0).drop M.F, M.F, M.F + 1, M.F, M.F + 3, M.F + 2)
  rw [addEdge_t0_writes M x y hcap]
  sep_step from (mapT2Table M.toMap ++ (List.replicate capF 0).drop M.F, M.F, M.F + 2, M.F + 3, M.F, M.F + 1)
  rw [addEdge_t2_writes M x y hcap]
  have ht1_1 : ((mapT1Table M.toMap ++ (List.replicate capF 0).drop M.F).set (M.t1 y).1 (M.F + 1)).length = capF := by
    simp only [List.length_set, hL1]
  have ht1_2 : (((mapT1Table M.toMap ++ (List.replicate capF 0).drop M.F).set (M.t1 y).1 (M.F + 1)).set y.1 (M.F + 3)).length = capF := by
    simp only [List.length_set, hL1]
  have ht1_3 : ((((mapT1Table M.toMap ++ (List.replicate capF 0).drop M.F).set (M.t1 y).1 (M.F + 1)).set y.1 (M.F + 3)).set (M.t1 x).1 (M.F + 2)).length = capF := by
    simp only [List.length_set, hL1]
  have ht1_4 : (((((mapT1Table M.toMap ++ (List.replicate capF 0).drop M.F).set (M.t1 y).1 (M.F + 1)).set y.1 (M.F + 3)).set (M.t1 x).1 (M.F + 2)).set x.1 M.F).length = capF := by
    simp only [List.length_set, hL1]
  sep_step; sep_step; sep_step; sep_step -- t1[ty, y, tx, x]
  sep_step from (((((mapT1Table M.toMap ++ (List.replicate capF 0).drop M.F).set (M.t1 y).1 (M.F + 1)).set y.1 (M.F + 3)).set (M.t1 x).1 (M.F + 2)).set x.1 M.F,
    M.F, x.1, (M.t1 y).1, (M.t1 x).1, y.1)
  rw [addEdge_t1_writes M x y hcap]
  sep_step from (nodeMapLabTable M.toNodeMap ++ (List.replicate capF 0).drop M.F, M.F,
    (M.lab x).getD 0, (M.lab y).getD 0, (M.lab x).getD 0, (M.lab y).getD 0)
  rw [addEdge_lab_writes M x y hcap]
  sep_step; sep_step -- res := curF + 4; return res

/-! ## 3. `refineCell3`, `refineOneCell`, and `refineOrdCells` -/

/-- Perform the three `addMapEdge` steps of `diskRefineCell` for a 3-terminal cell on face `fc`. -/
wram_def refineCell3 (addEdgeP : ℕ) (t0Ptr, t1Ptr, t2Ptr, labPtr, curF, fc) {
  a0 := mem[t0Ptr + fc]
  x1 := mem[t1Ptr + a0]
  a1 := mem[t0Ptr + x1]
  x2 := mem[t1Ptr + a1]
  y0 := curF + 2
  curF := addEdgeP(t0Ptr, t1Ptr, t2Ptr, labPtr, curF, fc, x1)
  curF := addEdgeP(t0Ptr, t1Ptr, t2Ptr, labPtr, curF, x1, x2)
  curF := addEdgeP(t0Ptr, t1Ptr, t2Ptr, labPtr, curF, x2, y0)
  return curF
}

/-- Specification of `refineCell3`. -/
def refineCell3Spec (w : ℕ) : Spec (BaseMap × Cell × ℕ) where
  pre := fun (M, c, capF) args =>
    let D := List.replicate capF 0
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, M.F, c.face] ∧
        c.ports.length = 3 ∧ c.face < M.F ∧
        M.F + 12 ≤ capF ∧
        pT0 + capF < 2 ^ w ∧ pT1 + capF < 2 ^ w ∧ pT2 + capF < 2 ^ w ∧ pLab + capF < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table M.toMap ++ D.drop M.F) *
      Assn.list pT1 (mapT1Table M.toMap ++ D.drop M.F) *
      Assn.list pT2 (mapT2Table M.toMap ++ D.drop M.F) *
      Assn.list pLab (nodeMapLabTable M.toNodeMap ++ D.drop M.F)
  post := fun (M, c, capF) args ret =>
    let M' := diskRefineCell M c
    let D := List.replicate capF 0
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, M.F, c.face] ∧ ret = M'.F⌝ *
      Assn.list pT0 (mapT0Table M'.toMap ++ D.drop M'.F) *
      Assn.list pT1 (mapT1Table M'.toMap ++ D.drop M'.F) *
      Assn.list pT2 (mapT2Table M'.toMap ++ D.drop M'.F) *
      Assn.list pLab (nodeMapLabTable M'.toNodeMap ++ D.drop M'.F)

def refineCell3Cost : ℕ := 3 * addMapEdgeCost + 80

theorem refineCell3_meets {w : ℕ} {p : Program} {f addEdgeP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (refineCell3 addEdgeP))
    (hAdd : Meets w p addEdgeP ((addMapEdgeSpec w).withCost fun _ _ => addMapEdgeCost)) :
    Meets w p f ((refineCell3Spec w).withCost fun _ _ => refineCell3Cost) := by
  sep_enter ⟨M, c, capF⟩ with h3 hfc hcap hpT0 hpT1 hpT2 hpLab
  dsimp only [refineCell3Cost]
  have hL0 : (mapT0Table M.toMap ++ (List.replicate capF 0).drop M.F).length = capF := by
    simp [mapT0Table_length]; wr_omega
  have hL1 : (mapT1Table M.toMap ++ (List.replicate capF 0).drop M.F).length = capF := by
    simp [mapT1Table_length]; wr_omega
  let x₀ : Fin M.F := ⟨c.face, hfc⟩
  let x₁ : Fin M.F := M.faceStep x₀
  let x₂ : Fin M.F := M.faceStep x₁
  have ha0 : (mapT0Table M.toMap ++ (List.replicate capF 0).drop M.F)[c.face]'(by rw [hL0]; wr_omega) = (M.t0 x₀).1 := by
    rw [List.getElem_append_left (by rw [mapT0Table_length]; exact hfc)]; simp [mapT0Table, x₀]
  have hx1 : (mapT1Table M.toMap ++ (List.replicate capF 0).drop M.F)[(M.t0 x₀).1]'(by rw [hL1]; have := (M.t0 x₀).2; wr_omega) = x₁.1 := by
    rw [List.getElem_append_left (by rw [mapT1Table_length]; exact (M.t0 x₀).2)]; simp [mapT1Table, x₁, Map.faceStep]
  have ha1 : (mapT0Table M.toMap ++ (List.replicate capF 0).drop M.F)[x₁.1]'(by rw [hL0]; have := x₁.2; wr_omega) = (M.t0 x₁).1 := by
    rw [List.getElem_append_left (by rw [mapT0Table_length]; exact x₁.2)]; simp [mapT0Table]
  have hx2 : (mapT1Table M.toMap ++ (List.replicate capF 0).drop M.F)[(M.t0 x₁).1]'(by rw [hL1]; have := (M.t0 x₁).2; wr_omega) = x₂.1 := by
    rw [List.getElem_append_left (by rw [mapT1Table_length]; exact (M.t0 x₁).2)]; simp [mapT1Table, x₂, Map.faceStep]
  have hx1_lt : x₁.1 < M.F := x₁.2
  have hx2_lt : x₂.1 < M.F := x₂.2
  have ht0_0 : (M.t0 x₀).1 < M.F := (M.t0 x₀).2
  have ht0_1 : (M.t0 x₁).1 < M.F := (M.t0 x₁).2
  let M₁ := M.addEdge x₀ x₁
  have hM1F : M₁.F = M.F + 4 := rfl
  let y₁ : Fin M₁.F := M.toMap.oldFlag x₁
  let y₂ : Fin M₁.F := M.toMap.oldFlag x₂
  let y₀ : Fin M₁.F := M.toMap.newFlag2
  let M₂ := M₁.addEdge y₁ y₂
  have hM2F : M₂.F = M.F + 8 := rfl
  let z₂ : Fin M₂.F := M₁.toMap.oldFlag y₂
  let z₀ : Fin M₂.F := M₁.toMap.oldFlag y₀
  have hcell_eq : diskRefineCell M c = M₂.addEdge z₂ z₀ := by
    unfold diskRefineCell
    rw [dite_eq_right (by wr_omega), dite_eq_left ⟨h3, hfc⟩]
  sep_step; subst a0; rw [ha0]
  sep_step; subst x1; rw [hx1]
  sep_step; subst a1; rw [ha1]
  sep_step; subst x2; rw [hx2]
  sep_step; try subst y0
  sep_step from (⟨M, x₀, x₁, capF⟩ : Σ M : BaseMap, Fin M.F × Fin M.F × ℕ)
  try subst curF
  sep_step from (⟨M₁, y₁, y₂, capF⟩ : Σ M : BaseMap, Fin M.F × Fin M.F × ℕ)
  try subst curF
  sep_step from (⟨M₂, z₂, z₀, capF⟩ : Σ M : BaseMap, Fin M.F × Fin M.F × ℕ)
  try subst curF
  have ht0_eq : mapT0Table (M₂.toMap.addEdge z₂ z₀) = mapT0Table (diskRefineCell M c).toMap :=
    congrArg (fun m : BaseMap => mapT0Table m.toMap) hcell_eq.symm
  have ht1_eq : mapT1Table (M₂.toMap.addEdge z₂ z₀) = mapT1Table (diskRefineCell M c).toMap :=
    congrArg (fun m : BaseMap => mapT1Table m.toMap) hcell_eq.symm
  have ht2_eq : mapT2Table (M₂.toMap.addEdge z₂ z₀) = mapT2Table (diskRefineCell M c).toMap :=
    congrArg (fun m : BaseMap => mapT2Table m.toMap) hcell_eq.symm
  have hlab_eq : nodeMapLabTable (M₂.addEdge z₂ z₀).toNodeMap = nodeMapLabTable (diskRefineCell M c).toNodeMap :=
    congrArg (fun m : BaseMap => nodeMapLabTable m.toNodeMap) hcell_eq.symm
  have hcell_F : M₂.F + 4 = (diskRefineCell M c).F :=
    congrArg (fun m : BaseMap => m.F) hcell_eq.symm
  rw [ht0_eq, ht1_eq, ht2_eq, hlab_eq, hcell_F]
  sep_step -- return curF

/-- Refine cell `i` in `diskRefineFold`, recording `cBase[i]` and `cShrunk[i]` and returning the
updated flag count `curF'`. -/
wram_def refineOneCell (addEdgeP ref3P : ℕ)
    (t0Ptr, t1Ptr, t2Ptr, labPtr, curF, i, center, cPOff, cFace, cBase, cShrunk) {
  mem[cBase + i] := curF
  fc := mem[cFace + i]
  sh := fc
  if i == center {
    kp := 0
  } else {
    p0 := mem[cPOff + i]
    p1 := mem[cPOff + i + 1]
    kp := p1 - p0
    if kp == 2 {
      a0 := mem[t0Ptr + fc]
      x1 := mem[t1Ptr + a0]
      sh := curF
      curF := addEdgeP(t0Ptr, t1Ptr, t2Ptr, labPtr, curF, fc, x1)
    } else {
      if kp == 3 {
        sh := curF + 2
        curF := ref3P(t0Ptr, t1Ptr, t2Ptr, labPtr, curF, fc)
      }
    }
  }
  mem[cShrunk + i] := sh
  return curF
}

/-- Bundled state for `refineOneCell`. -/
structure RefineCellState where
  M₀ : BaseMap
  cells : List Cell
  center : ℕ
  capF : ℕ
  i : ℕ

/-- Prefix of `cBase` after refining the first `k` cells. -/
def cBasePref (M₀ : BaseMap) (cells : List Cell) (center k : ℕ) : List ℕ :=
  (List.range k).map (diskRefineBase M₀ cells center)

/-- Prefix of `cShrunk` after refining the first `k` cells. -/
def cShrunkPref (M₀ : BaseMap) (cells : List Cell) (center k : ℕ) : List ℕ :=
  (List.range k).map (diskRefineShrunk M₀ cells center)

lemma cBasePref_length (M₀ : BaseMap) (cells : List Cell) (center k : ℕ) :
    (cBasePref M₀ cells center k).length = k := by simp [cBasePref]

lemma cShrunkPref_length (M₀ : BaseMap) (cells : List Cell) (center k : ℕ) :
    (cShrunkPref M₀ cells center k).length = k := by simp [cShrunkPref]

/-- Specification of `refineOneCell`. -/
def refineOneCellSpec (w : ℕ) : Spec RefineCellState where
  pre := fun s args =>
    let Mk := diskRefineFold s.M₀ s.cells s.center s.i
    let nC := s.cells.length
    let fP := fun k => (s.cells.getD k emptyCell).ports
    let D := List.replicate s.capF 0
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pPO : ℕ) (pF : ℕ) (pBase : ℕ) (pSh : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, Mk.F, s.i, s.center, pPO, pF, pBase, pSh] ∧
        s.i < nC ∧
        (∀ hi : s.i < s.cells.length, (s.cells[s.i]'hi).face < Mk.F) ∧
        Mk.F + 12 ≤ s.capF ∧
        s.center < 2 ^ w ∧
        pT0 + s.capF < 2 ^ w ∧ pT1 + s.capF < 2 ^ w ∧ pT2 + s.capF < 2 ^ w ∧ pLab + s.capF < 2 ^ w ∧
        pPO + nC + 1 < 2 ^ w ∧ pF + nC < 2 ^ w ∧ pBase + nC < 2 ^ w ∧ pSh + nC < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table Mk.toMap ++ D.drop Mk.F) *
      Assn.list pT1 (mapT1Table Mk.toMap ++ D.drop Mk.F) *
      Assn.list pT2 (mapT2Table Mk.toMap ++ D.drop Mk.F) *
      Assn.list pLab (nodeMapLabTable Mk.toNodeMap ++ D.drop Mk.F) *
      Assn.list pPO (offsets nC fP) *
      Assn.list pF (s.cells.map Cell.face) *
      Assn.list pBase (cBasePref s.M₀ s.cells s.center s.i ++ (List.replicate nC 0).drop s.i) *
      Assn.list pSh (cShrunkPref s.M₀ s.cells s.center s.i ++ (List.replicate nC 0).drop s.i)
  post := fun s args ret =>
    let Mk := diskRefineFold s.M₀ s.cells s.center s.i
    let Mk1 := diskRefineFold s.M₀ s.cells s.center (s.i + 1)
    let nC := s.cells.length
    let fP := fun k => (s.cells.getD k emptyCell).ports
    let D := List.replicate s.capF 0
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pPO : ℕ) (pF : ℕ) (pBase : ℕ) (pSh : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, Mk.F, s.i, s.center, pPO, pF, pBase, pSh] ∧ ret = Mk1.F⌝ *
      Assn.list pT0 (mapT0Table Mk1.toMap ++ D.drop Mk1.F) *
      Assn.list pT1 (mapT1Table Mk1.toMap ++ D.drop Mk1.F) *
      Assn.list pT2 (mapT2Table Mk1.toMap ++ D.drop Mk1.F) *
      Assn.list pLab (nodeMapLabTable Mk1.toNodeMap ++ D.drop Mk1.F) *
      Assn.list pPO (offsets nC fP) *
      Assn.list pF (s.cells.map Cell.face) *
      Assn.list pBase (cBasePref s.M₀ s.cells s.center (s.i + 1) ++ (List.replicate nC 0).drop (s.i + 1)) *
      Assn.list pSh (cShrunkPref s.M₀ s.cells s.center (s.i + 1) ++ (List.replicate nC 0).drop (s.i + 1))

def refineOneCellCost : ℕ := refineCell3Cost + 120

theorem refineOneCell_meets {w : ℕ} {p : Program} {f addEdgeP ref3P : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (refineOneCell addEdgeP ref3P))
    (hAdd : Meets w p addEdgeP ((addMapEdgeSpec w).withCost fun _ _ => addMapEdgeCost))
    (hRef3 : Meets w p ref3P ((refineCell3Spec w).withCost fun _ _ => refineCell3Cost)) :
    Meets w p f ((refineOneCellSpec w).withCost fun _ _ => refineOneCellCost) := by
  sep_enter s with hi hfc_all hcap hcw hpT0 hpT1 hpT2 hpLab hpPO hpF hpBase hpSh
  rcases s with ⟨M₀, cells, center, capF, i⟩
  dsimp only [refineOneCellCost] at *
  have hfc : (cells[i]'hi).face < (diskRefineFold M₀ cells center i).F := hfc_all hi
  let Mk := diskRefineFold M₀ cells center i
  let Mk1 := diskRefineFold M₀ cells center (i + 1)
  let nC := cells.length
  let ci := cells[i]'hi
  let fP : ℕ → List ℕ := fun k => (cells.getD k emptyCell).ports
  have hL0 : (mapT0Table (diskRefineFold M₀ cells center i).toMap ++
      (List.replicate capF 0).drop (diskRefineFold M₀ cells center i).F).length = capF := by
    simp [mapT0Table_length]; wr_omega
  have hL1 : (mapT1Table (diskRefineFold M₀ cells center i).toMap ++
      (List.replicate capF 0).drop (diskRefineFold M₀ cells center i).F).length = capF := by
    simp [mapT1Table_length]; wr_omega
  have hBase_l : (cBasePref M₀ cells center i ++ (List.replicate cells.length 0).drop i).length = cells.length := by
    simp [cBasePref_length]; wr_omega
  have hSh_l : (cShrunkPref M₀ cells center i ++ (List.replicate cells.length 0).drop i).length = cells.length := by
    simp [cShrunkPref_length]; wr_omega
  have hF_g : (cells.map Cell.face)[i]'(by simp [hi]) = ci.face := by simp [ci]
  have hsetBase : (cBasePref M₀ cells center i ++ (List.replicate cells.length 0).drop i).set i
      (diskRefineFold M₀ cells center i).F =
      cBasePref M₀ cells center (i + 1) ++ (List.replicate cells.length 0).drop (i + 1) := by
    have h1 := list_set_pref_at' (D := List.replicate cells.length 0) (pref := cBasePref M₀ cells center i)
      (i := i) (v := (diskRefineFold M₀ cells center i).F) (cBasePref_length M₀ cells center i) (by simp; wr_omega)
    rw [h1]; congr 1; simp [cBasePref, List.range_succ, diskRefineBase]
  have hsetSh : ∀ v, v = diskRefineShrunk M₀ cells center i →
      (cShrunkPref M₀ cells center i ++ (List.replicate cells.length 0).drop i).set i v =
        cShrunkPref M₀ cells center (i + 1) ++ (List.replicate cells.length 0).drop (i + 1) := by
    intro v hv; subst hv
    have h1 := list_set_pref_at' (D := List.replicate cells.length 0) (pref := cShrunkPref M₀ cells center i)
      (i := i) (v := diskRefineShrunk M₀ cells center i) (cShrunkPref_length M₀ cells center i) (by simp; wr_omega)
    rw [h1]; congr 1; simp [cShrunkPref, List.range_succ]
  have hPO_len : (offsets cells.length fun k => (cells.getD k emptyCell).ports).length = cells.length + 1 := by
    simp [offsets]
  have hPO_i : (offsets cells.length fun k => (cells.getD k emptyCell).ports)[i]'(by simp [offsets]; wr_omega) =
      start fP i := by simp [offsets, fP]
  have hPO_i1 : (offsets cells.length fun k => (cells.getD k emptyCell).ports)[i + 1]'(by simp [offsets]; wr_omega) =
      start fP (i + 1) := by simp [offsets, fP]
  have hkp_eq : start fP (i + 1) - start fP i = ci.ports.length := by
    rw [start_succ, Nat.add_sub_cancel_left]
    dsimp only [fP, ci]; rw [List.getD_eq_getElem _ _ hi]
  have hMkF : Mk.F = (diskRefineFold M₀ cells center i).F := rfl
  sep_step; rw [hsetBase]
  sep_step; subst fc; rw [hF_g]
  sep_step -- sh := fc
  sep_step -- if i == center
  · have hMk1_eq : diskRefineFold M₀ cells center (i + 1) = diskRefineFold M₀ cells center i := by
      conv_lhs => unfold diskRefineFold
      dsimp only; rw [dite_eq_left hi, ite_eq_left hcond]
    have hsh_eq : ci.face = diskRefineShrunk M₀ cells center i := by
      unfold diskRefineShrunk; rw [dite_eq_left hi, ite_eq_left hcond]
    sep_step -- kp := 0
    have h0 := congrArg (fun m : BaseMap => mapT0Table m.toMap) hMk1_eq.symm
    have h1 := congrArg (fun m : BaseMap => mapT1Table m.toMap) hMk1_eq.symm
    have h2 := congrArg (fun m : BaseMap => mapT2Table m.toMap) hMk1_eq.symm
    have hL := congrArg (fun m : BaseMap => nodeMapLabTable m.toNodeMap) hMk1_eq.symm
    have hF := congrArg (fun m : BaseMap => m.F) hMk1_eq.symm
    sep_step; rw [hsetSh _ hsh_eq, h0, h1, h2, hL, hF]
    sep_step -- return curF
  · have hne : i ≠ center := hcond; clear hcond
    sep_step -- reassociate
    sep_step; subst p0; rw [hPO_i]
    sep_step -- reassociate
    sep_step; subst p1; rw [hPO_i1]
    sep_step -- reassociate
    sep_step; subst kp; rw [hkp_eq]
    sep_step -- if kp == 2
    · have hkp2 : (cells[i]'hi).ports.length = 2 := hcond; clear hcond
      let x₀ : Fin Mk.F := ⟨ci.face, hfc⟩
      let x₁ : Fin Mk.F := Mk.faceStep x₀
      have hfc' : ci.face < (diskRefineFold M₀ cells center i).F := hfc
      have ha0 : (mapT0Table (diskRefineFold M₀ cells center i).toMap ++
          (List.replicate capF 0).drop (diskRefineFold M₀ cells center i).F)[ci.face]'(by rw [hL0]; wr_omega) =
          (Mk.t0 x₀).1 := by
        rw [List.getElem_append_left (by rw [mapT0Table_length]; exact hfc')]; simp [mapT0Table, x₀, Mk]
      have hx1 : (mapT1Table (diskRefineFold M₀ cells center i).toMap ++
          (List.replicate capF 0).drop (diskRefineFold M₀ cells center i).F)[(Mk.t0 x₀).1]'(by rw [hL1]; have := (Mk.t0 x₀).2; wr_omega) =
          x₁.1 := by
        rw [List.getElem_append_left (by rw [mapT1Table_length]; exact (Mk.t0 x₀).2)]; simp [mapT1Table, x₁, Map.faceStep, Mk]
      have ht0_lt : (Mk.t0 x₀).1 < Mk.F := (Mk.t0 x₀).2
      have hMk1_eq : diskRefineFold M₀ cells center (i + 1) = Mk.addEdge x₀ x₁ := by
        conv_lhs => unfold diskRefineFold
        dsimp only; rw [dite_eq_left hi, ite_eq_right hne]
        unfold diskRefineCell; rw [dite_eq_left ⟨hkp2, hfc⟩]
      have hsh_eq : (diskRefineFold M₀ cells center i).F = diskRefineShrunk M₀ cells center i := by
        unfold diskRefineShrunk; rw [dite_eq_left hi, ite_eq_right hne, ite_eq_left hkp2]; rfl
      sep_step -- reassociate
      sep_step; subst a0; rw [ha0]
      sep_step -- reassociate
      sep_step; subst x1; rw [hx1]
      sep_step -- reassociate
      sep_step; try subst sh -- sh := curF
      sep_step from (⟨Mk, x₀, x₁, capF⟩ : Σ M : BaseMap, Fin M.F × Fin M.F × ℕ)
      try subst curF
      have h0 : mapT0Table (Mk.toMap.addEdge x₀ x₁) =
          mapT0Table (diskRefineFold M₀ cells center (i + 1)).toMap :=
        congrArg (fun m : BaseMap => mapT0Table m.toMap) hMk1_eq.symm
      have h1 : mapT1Table (Mk.toMap.addEdge x₀ x₁) =
          mapT1Table (diskRefineFold M₀ cells center (i + 1)).toMap :=
        congrArg (fun m : BaseMap => mapT1Table m.toMap) hMk1_eq.symm
      have h2 : mapT2Table (Mk.toMap.addEdge x₀ x₁) =
          mapT2Table (diskRefineFold M₀ cells center (i + 1)).toMap :=
        congrArg (fun m : BaseMap => mapT2Table m.toMap) hMk1_eq.symm
      have hL : nodeMapLabTable (Mk.addEdge x₀ x₁).toNodeMap =
          nodeMapLabTable (diskRefineFold M₀ cells center (i + 1)).toNodeMap :=
        congrArg (fun m : BaseMap => nodeMapLabTable m.toNodeMap) hMk1_eq.symm
      have hF : Mk.F + 4 = (diskRefineFold M₀ cells center (i + 1)).F :=
        congrArg (fun m : BaseMap => m.F) hMk1_eq.symm
      sep_step; rw [hsetSh _ hsh_eq, h0, h1, h2, hL, hF]
      sep_step -- return curF
      dsimp only [refineCell3Cost, addMapEdgeCost, writeQuadCost]; clear * -; wr_omega
    · have hkp2 : (cells[i]'hi).ports.length ≠ 2 := hcond; clear hcond
      sep_step -- if kp == 3
      · have hkp3 : (cells[i]'hi).ports.length = 3 := hcond; clear hcond
        have hMk1_eq : diskRefineFold M₀ cells center (i + 1) = diskRefineCell Mk ci := by
          conv_lhs => unfold diskRefineFold
          dsimp only; rw [dite_eq_left hi, ite_eq_right hne]
        have hsh_eq : (diskRefineFold M₀ cells center i).F + 2 = diskRefineShrunk M₀ cells center i := by
          unfold diskRefineShrunk; rw [dite_eq_left hi, ite_eq_right hne, ite_eq_right hkp2, ite_eq_left hkp3]; rfl
        sep_step -- reassociate kp == 3 block
        sep_step; try subst sh -- sh := curF + 2
        sep_step from (Mk, ci, capF)
        try subst curF
        have h0 := congrArg (fun m : BaseMap => mapT0Table m.toMap) hMk1_eq.symm
        have h1 := congrArg (fun m : BaseMap => mapT1Table m.toMap) hMk1_eq.symm
        have h2 := congrArg (fun m : BaseMap => mapT2Table m.toMap) hMk1_eq.symm
        have hL := congrArg (fun m : BaseMap => nodeMapLabTable m.toNodeMap) hMk1_eq.symm
        have hF := congrArg (fun m : BaseMap => m.F) hMk1_eq.symm
        sep_step; rw [hsetSh _ hsh_eq, h0, h1, h2, hL, hF]
        sep_step -- return curF
      · have hkp3 : (cells[i]'hi).ports.length ≠ 3 := hcond; clear hcond
        have hMk1_eq : diskRefineFold M₀ cells center (i + 1) = diskRefineFold M₀ cells center i := by
          conv_lhs => unfold diskRefineFold
          dsimp only; rw [dite_eq_left hi, ite_eq_right hne]
          unfold diskRefineCell; rw [dite_eq_right (by wr_omega), dite_eq_right (by wr_omega)]
        have hsh_eq : ci.face = diskRefineShrunk M₀ cells center i := by
          unfold diskRefineShrunk; rw [dite_eq_left hi, ite_eq_right hne, ite_eq_right hkp2, ite_eq_right hkp3]
        have h0 := congrArg (fun m : BaseMap => mapT0Table m.toMap) hMk1_eq.symm
        have h1 := congrArg (fun m : BaseMap => mapT1Table m.toMap) hMk1_eq.symm
        have h2 := congrArg (fun m : BaseMap => mapT2Table m.toMap) hMk1_eq.symm
        have hL := congrArg (fun m : BaseMap => nodeMapLabTable m.toNodeMap) hMk1_eq.symm
        have hF := congrArg (fun m : BaseMap => m.F) hMk1_eq.symm
        sep_step -- nop
        sep_step; rw [hsetSh _ hsh_eq, h0, h1, h2, hL, hF]
        sep_step -- return curF

/-- Loop `i = 0 .. nC - 1` calling `refineOneP`, returning `(diskRefineFold M₀ cells center nC).F`. -/
wram_def refineOrdCells (refineOneP : ℕ)
    (t0Ptr, t1Ptr, t2Ptr, labPtr, f0, nC, center, cPOff, cFace, cBase, cShrunk) {
  curF := f0
  for i in 0 .. nC {
    curF := refineOneP(t0Ptr, t1Ptr, t2Ptr, labPtr, curF, i, center, cPOff, cFace, cBase, cShrunk)
    tmp := 0
  }
  return curF
}

/-- Specification of `refineOrdCells`. -/
def refineOrdCellsSpec (w : ℕ) : Spec (BaseMap × List Cell × ℕ × ℕ) where
  pre := fun (M₀, cells, center, capF) args =>
    let nC := cells.length
    let fP := fun k => (cells.getD k emptyCell).ports
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pPO : ℕ) (pF : ℕ) (pBase : ℕ) (pSh : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, M₀.F, nC, center, pPO, pF, pBase, pSh] ∧
        (∀ c ∈ cells, c.face < M₀.F) ∧
        M₀.F + 12 * nC ≤ capF ∧
        center < 2 ^ w ∧
        pT0 + capF < 2 ^ w ∧ pT1 + capF < 2 ^ w ∧ pT2 + capF < 2 ^ w ∧ pLab + capF < 2 ^ w ∧
        pPO + nC + 1 < 2 ^ w ∧ pF + nC < 2 ^ w ∧ pBase + nC < 2 ^ w ∧ pSh + nC < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table M₀.toMap) * Assn.free (pT0 + M₀.F) (capF - M₀.F) *
      Assn.list pT1 (mapT1Table M₀.toMap) * Assn.free (pT1 + M₀.F) (capF - M₀.F) *
      Assn.list pT2 (mapT2Table M₀.toMap) * Assn.free (pT2 + M₀.F) (capF - M₀.F) *
      Assn.list pLab (nodeMapLabTable M₀.toNodeMap) * Assn.free (pLab + M₀.F) (capF - M₀.F) *
      Assn.list pPO (offsets nC fP) *
      Assn.list pF (cells.map Cell.face) *
      Assn.free pBase nC * Assn.free pSh nC
  post := fun (M₀, cells, center, capF) args ret =>
    let Mf := diskRefineFold M₀ cells center cells.length
    let nC := cells.length
    let fP := fun k => (cells.getD k emptyCell).ports
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pPO : ℕ) (pF : ℕ) (pBase : ℕ) (pSh : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, M₀.F, nC, center, pPO, pF, pBase, pSh] ∧ ret = Mf.F⌝ *
      Assn.list pT0 (mapT0Table Mf.toMap) * Assn.free (pT0 + Mf.F) (capF - Mf.F) *
      Assn.list pT1 (mapT1Table Mf.toMap) * Assn.free (pT1 + Mf.F) (capF - Mf.F) *
      Assn.list pT2 (mapT2Table Mf.toMap) * Assn.free (pT2 + Mf.F) (capF - Mf.F) *
      Assn.list pLab (nodeMapLabTable Mf.toNodeMap) * Assn.free (pLab + Mf.F) (capF - Mf.F) *
      Assn.list pPO (offsets nC fP) *
      Assn.list pF (cells.map Cell.face) *
      Assn.list pBase (cBasePref M₀ cells center nC) *
      Assn.list pSh (cShrunkPref M₀ cells center nC)

def refineOrdCellsCost (nC : ℕ) : ℕ := (refineOneCellCost + 40) * nC + 40

theorem refineOrdCells_meets {w : ℕ} {p : Program} {f refineOneP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (refineOrdCells refineOneP))
    (hOne : Meets w p refineOneP ((refineOneCellSpec w).withCost fun _ _ => refineOneCellCost)) :
    Meets w p f ((refineOrdCellsSpec w).withCost fun x _ => refineOrdCellsCost x.2.1.length) := by
  sep_enter ⟨M₀, cells, center, capF⟩ with hfaces hcap hcw hpT0 hpT1 hpT2 hpLab hpPO hpF hpBase hpSh
  dsimp only [refineOrdCellsCost]
  let nC := cells.length
  let fP : ℕ → List ℕ := fun k => (cells.getD k emptyCell).ports
  let D := List.replicate capF 0
  have hm0 : Assn.list pT0 (mapT0Table M₀.toMap) * Assn.free (pT0 + M₀.F) (capF - M₀.F) =
      Assn.list pT0 (mapT0Table M₀.toMap ++ D.drop M₀.F) := by
    rw [Assn.list_append, mapT0Table_length]; simp [Assn.free, D]
  have hm1 : Assn.list pT1 (mapT1Table M₀.toMap) * Assn.free (pT1 + M₀.F) (capF - M₀.F) =
      Assn.list pT1 (mapT1Table M₀.toMap ++ D.drop M₀.F) := by
    rw [Assn.list_append, mapT1Table_length]; simp [Assn.free, D]
  have hm2 : Assn.list pT2 (mapT2Table M₀.toMap) * Assn.free (pT2 + M₀.F) (capF - M₀.F) =
      Assn.list pT2 (mapT2Table M₀.toMap ++ D.drop M₀.F) := by
    rw [Assn.list_append, mapT2Table_length]; simp [Assn.free, D]
  have hmL : Assn.list pLab (nodeMapLabTable M₀.toNodeMap) * Assn.free (pLab + M₀.F) (capF - M₀.F) =
      Assn.list pLab (nodeMapLabTable M₀.toNodeMap ++ D.drop M₀.F) := by
    rw [Assn.list_append, nodeMapLabTable_length]; simp [Assn.free, D]
  have hfB : Assn.free pBase nC = Assn.list pBase (cBasePref M₀ cells center 0 ++ (List.replicate nC 0).drop 0) := by
    simp [Assn.free, cBasePref]
  have hfS : Assn.free pSh nC = Assn.list pSh (cShrunkPref M₀ cells center 0 ++ (List.replicate nC 0).drop 0) := by
    simp [Assn.free, cShrunkPref]
  sep_apply hm0; sep_apply hm1; sep_apply hm2; sep_apply hmL; sep_apply hfB; sep_apply hfS
  sep_step -- curF := f0
  have hcurF0 : curF = (diskRefineFold M₀ cells center 0).F := by assumption
  sep_for (fun i =>
    let Mk := diskRefineFold M₀ cells center i
    ⟨[pT0, pT1, pT2, pLab, M₀.F, nC, center, pPO, pF, pBase, pSh, Mk.F, i, 0],
     i ≤ nC,
     (refineOneCellCost + 25) * (nC - i) + 15,
     [Assn.list pT0 (mapT0Table Mk.toMap ++ D.drop Mk.F),
      Assn.list pT1 (mapT1Table Mk.toMap ++ D.drop Mk.F),
      Assn.list pT2 (mapT2Table Mk.toMap ++ D.drop Mk.F),
      Assn.list pLab (nodeMapLabTable Mk.toNodeMap ++ D.drop Mk.F),
      Assn.list pPO (offsets nC fP),
      Assn.list pF (cells.map Cell.face),
      Assn.list pBase (cBasePref M₀ cells center i ++ (List.replicate nC 0).drop i),
      Assn.list pSh (cShrunkPref M₀ cells center i ++ (List.replicate nC 0).drop i)]⟩)
  · have hi : i < nC := by wr_omega
    have hF_bounds := diskRefineFold_F_le M₀ cells center i
    have hfc_i : (cells[i]'hi).face < (diskRefineFold M₀ cells center i).F :=
      Nat.lt_of_lt_of_le (hfaces _ (List.getElem_mem hi)) hF_bounds.1
    have hcap_i : (diskRefineFold M₀ cells center i).F + 12 ≤ capF := by
      have : 12 * i + 12 ≤ 12 * nC := by wr_omega
      wr_omega
    sep_step from (⟨M₀, cells, center, capF, i⟩ : RefineCellState)
    sep_step -- tmp := 0
    · dsimp only [refineOneCellCost, refineCell3Cost, addMapEdgeCost, writeQuadCost, nC]; clear * - hi; wr_omega
  · let Mf := diskRefineFold M₀ cells center nC
    have hsp0 : Assn.list pT0 (mapT0Table Mf.toMap ++ D.drop Mf.F) =
        Assn.list pT0 (mapT0Table Mf.toMap) * Assn.free (pT0 + Mf.F) (capF - Mf.F) := by
      rw [Assn.list_append, mapT0Table_length]; simp [Assn.free, D]
    have hsp1 : Assn.list pT1 (mapT1Table Mf.toMap ++ D.drop Mf.F) =
        Assn.list pT1 (mapT1Table Mf.toMap) * Assn.free (pT1 + Mf.F) (capF - Mf.F) := by
      rw [Assn.list_append, mapT1Table_length]; simp [Assn.free, D]
    have hsp2 : Assn.list pT2 (mapT2Table Mf.toMap ++ D.drop Mf.F) =
        Assn.list pT2 (mapT2Table Mf.toMap) * Assn.free (pT2 + Mf.F) (capF - Mf.F) := by
      rw [Assn.list_append, mapT2Table_length]; simp [Assn.free, D]
    have hspL : Assn.list pLab (nodeMapLabTable Mf.toNodeMap ++ D.drop Mf.F) =
        Assn.list pLab (nodeMapLabTable Mf.toNodeMap) * Assn.free (pLab + Mf.F) (capF - Mf.F) := by
      rw [Assn.list_append, nodeMapLabTable_length]; simp [Assn.free, D]
    have hB_fin : cBasePref M₀ cells center nC ++ (List.replicate nC 0).drop nC =
        cBasePref M₀ cells center nC := by simp
    have hS_fin : cShrunkPref M₀ cells center nC ++ (List.replicate nC 0).drop nC =
        cShrunkPref M₀ cells center nC := by simp
    sep_apply hsp0; sep_apply hsp1; sep_apply hsp2; sep_apply hspL
    rw [hB_fin, hS_fin]
    sep_step -- return curF
  · dsimp only [refineOneCellCost, refineCell3Cost, addMapEdgeCost, writeQuadCost, nC]; clear * -; wr_omega

end MinorDecomp.Wall
