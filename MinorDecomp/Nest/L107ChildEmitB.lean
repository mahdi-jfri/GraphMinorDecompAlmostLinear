module

public import MinorDecomp.Nest.L107ChildEmitA
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Child Cylinder Emitters — Part B (`L107ChildEmitB`)

Self-contained, kind-generic Word-RAM emitters used by `l107ChildCylWords`:
1. `l107EmitShrunkFaces`: emits `faceA` and `faceB` (`1 + nSurv` words each).
2. `l107EmitSurvCells`: emits all relabeled surviving non-vortex cells into `R_c.encode`.
3. `l107EmitMappedRange`: emits a contiguous range of `encParts` parts mapped through a lookup table
   (handles both child cycle vertex lists and child cycle edge lists).
4. `l107EmitRaySlices`: emits `nG` sub-slices `[join[k] .. end[k]]` (or `- 1`) of host gap radial
   paths mapped through a lookup table (handles both child radial path vertex lists and child radial
   path edge lists).
5. `l107EmitFixedChunks`: emits `cnt` fixed-width chunks from a flat array into `encParts`
   (handles the `q` child inner-graph edge masks).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 0. `partEnds` and pure list helpers -/

@[expose] public section

/-- The `ps.length` end-offsets of `ps` starting at `cur₀` (equal to `(partStarts cur₀ ps).tail`). -/
def partEnds (cur₀ : ℕ) (ps : List (List ℕ)) : List ℕ :=
  (partStarts cur₀ ps).tail

end

public section

theorem partEnds_nil (cur₀ : ℕ) : partEnds cur₀ [] = [] := rfl

theorem partEnds_length (cur₀ : ℕ) (ps : List (List ℕ)) :
    (partEnds cur₀ ps).length = ps.length := by
  simp [partEnds, partStarts_length]

theorem cons_partEnds (cur₀ : ℕ) (ps : List (List ℕ)) :
    cur₀ :: partEnds cur₀ ps = partStarts cur₀ ps := by
  cases ps <;> rfl

theorem partEnds_snoc (cur₀ : ℕ) (ps : List (List ℕ)) (y : List ℕ) :
    partEnds cur₀ (ps ++ [y]) =
      partEnds cur₀ ps ++ [cur₀ + (ps.map List.length).sum + y.length] := by
  unfold partEnds
  rw [partStarts_snoc]
  cases ps <;> simp [partStarts]

theorem partEnds_append (cur₀ : ℕ) (xs ys : List (List ℕ)) :
    partEnds cur₀ (xs ++ ys) =
      partEnds cur₀ xs ++ partEnds (cur₀ + (xs.map List.length).sum) ys := by
  induction ys using List.reverseRecOn with
  | nil => simp [partEnds_nil]
  | append_singleton ys y ih =>
    rw [← List.append_assoc, partEnds_snoc, partEnds_snoc, ih, List.append_assoc]
    simp only [List.map_append, List.sum_append, Nat.add_assoc]

end

private lemma list_set_pref_at_eb {α : Type*} {A D : List α} {k : ℕ} {v : α}
    (hA : A.length = k) (hk : k < D.length) :
    (A ++ D.drop k).set k v = (A ++ [v]) ++ D.drop (k + 1) := by
  have hdrop : D.drop k = D[k]'hk :: D.drop (k + 1) := List.drop_eq_getElem_cons hk
  rw [hdrop, List.set_append, ite_eq_right (by wr_omega), hA, Nat.sub_self, List.set_cons_zero,
    List.append_assoc, List.singleton_append]

private lemma filter_range_succ_eb (p : ℕ → Bool) (j : ℕ) :
    (List.range (j + 1)).filter p =
      (List.range j).filter p ++ if p j then [j] else [] := by
  rw [List.range_succ, List.filter_append]
  simp only [List.filter_cons, List.filter_nil]

/-! ## 1. `l107EmitShrunkFaces` -/

@[expose] public section

/-- Emit `faceA` and `faceB` (`1 + nSurv` words each) at `dstA` and `dstB`. -/
wram_def l107EmitShrunkFaces (sphP, nCells, survKsP, isIntP, nSurv, otnP, Fc, ctrF, dstA, dstB) {
  mem[dstA] := ctrF
  mem[dstB] := ctrF
  bp := 0
  for j in 0 .. nSurv {
    ii := mem[isIntP + j]
    if ii == 1 {
      k := mem[survKsP + j]
      refS := mem[sphP + 4 + nCells + k]
      fA := mem[sphP + refS]
      fB := mem[sphP + refS + 1]
      aNew := mem[otnP + fA]
      bNew := mem[otnP + fB]
      mem[dstA + j + 1] := aNew
      mem[dstB + j + 1] := bNew
    } else {
      aNew := Fc + 4 * bp
      bNew := aNew + 2
      mem[dstA + j + 1] := aNew
      mem[dstB + j + 1] := bNew
      bp := bp + 1
    }
  }
  return 0
}

def l107EmitShrunkFacesCost (nSurv : ℕ) : ℕ := 150 * nSurv + 50

/-- Pure closed-form `(faceA, faceB)` lists emitted by `l107EmitShrunkFaces`. -/
def l107ShrunkFacesLists (sphW : List ℕ) (nCells : ℕ) (survKs isIntW otn : List ℕ)
    (Fc ctrF : ℕ) : List ℕ × List ℕ :=
  let bdryCnt := fun j => ((List.range j).filter fun i => isIntW.getD i 0 != 1).length
  let fA := ctrF :: (List.range survKs.length).map fun j =>
    if isIntW.getD j 0 = 1 then
      let k := survKs.getD j 0
      otn.getD (sphW.getD (sphW.getD (4 + nCells + k) 0) 0) 0
    else Fc + 4 * bdryCnt j
  let fB := ctrF :: (List.range survKs.length).map fun j =>
    if isIntW.getD j 0 = 1 then
      let k := survKs.getD j 0
      otn.getD (sphW.getD (sphW.getD (4 + nCells + k) 0 + 1) 0) 0
    else Fc + 4 * bdryCnt j + 2
  (fA, fB)

structure L107EmitShrunkInput where
  sphW : List ℕ
  nCells : ℕ
  survKs : List ℕ
  isIntW : List ℕ
  otn : List ℕ
  Fc : ℕ
  ctrF : ℕ

def l107EmitShrunkFacesSpec (w : ℕ) : Spec L107EmitShrunkInput where
  pre := fun s args =>
    let nSurv := s.survKs.length
    ⨆ (sphP : ℕ) (survKsP : ℕ) (isIntP : ℕ) (otnP : ℕ) (dstA : ℕ) (dstB : ℕ),
      ⌜args = [sphP, s.nCells, survKsP, isIntP, nSurv, otnP, s.Fc, s.ctrF, dstA, dstB] ∧
        1 < 2 ^ w ∧ s.isIntW.length = nSurv ∧
        s.Fc + 4 * nSurv + 2 < 2 ^ w ∧
        (∀ j < nSurv, s.isIntW.getD j 0 = 1 →
          let k := s.survKs.getD j 0
          4 + s.nCells + k < s.sphW.length ∧
          s.sphW.getD (4 + s.nCells + k) 0 + 1 < s.sphW.length ∧
          s.sphW.getD (s.sphW.getD (4 + s.nCells + k) 0) 0 < s.otn.length ∧
          s.sphW.getD (s.sphW.getD (4 + s.nCells + k) 0 + 1) 0 < s.otn.length) ∧
        sphP + s.sphW.length < 2 ^ w ∧ survKsP + nSurv < 2 ^ w ∧ isIntP + nSurv < 2 ^ w ∧
        otnP + s.otn.length < 2 ^ w ∧
        dstA + (1 + nSurv) < 2 ^ w ∧ dstB + (1 + nSurv) < 2 ^ w⌝ *
      Assn.list sphP s.sphW * Assn.list survKsP s.survKs * Assn.list isIntP s.isIntW *
      Assn.list otnP s.otn * Assn.free dstA (1 + nSurv) * Assn.free dstB (1 + nSurv)
  post := fun s args ret =>
    let out := l107ShrunkFacesLists s.sphW s.nCells s.survKs s.isIntW s.otn s.Fc s.ctrF
    ⨆ (sphP : ℕ) (survKsP : ℕ) (isIntP : ℕ) (otnP : ℕ) (dstA : ℕ) (dstB : ℕ),
      ⌜args = [sphP, s.nCells, survKsP, isIntP, s.survKs.length, otnP, s.Fc, s.ctrF, dstA, dstB] ∧
        ret = 0⌝ *
      Assn.list sphP s.sphW * Assn.list survKsP s.survKs * Assn.list isIntP s.isIntW *
      Assn.list otnP s.otn * Assn.list dstA out.1 * Assn.list dstB out.2

end

public theorem l107EmitShrunkFaces_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l107EmitShrunkFaces) :
    Meets w p f ((l107EmitShrunkFacesSpec w).withCost fun s _ =>
      l107EmitShrunkFacesCost s.survKs.length) := by
  sep_enter s with hw1 hisL hFcB hdom hsphP hskP hisP hotnP hdstA hdstB
  rcases s with ⟨sphW, nCells, survKs, isIntW, otn, Fc, ctrF⟩
  dsimp only [l107EmitShrunkFacesCost, l107ShrunkFacesLists] at *
  let nSurv := survKs.length
  let bdryCnt := fun j => ((List.range j).filter fun i => isIntW.getD i 0 != 1).length
  let gA := fun j =>
    if isIntW.getD j 0 = 1 then
      otn.getD (sphW.getD (sphW.getD (4 + nCells + survKs.getD j 0) 0) 0) 0
    else Fc + 4 * bdryCnt j
  let gB := fun j =>
    if isIntW.getD j 0 = 1 then
      otn.getD (sphW.getD (sphW.getD (4 + nCells + survKs.getD j 0) 0 + 1) 0) 0
    else Fc + 4 * bdryCnt j + 2
  let D := List.replicate nSurv 0
  have hDlen : D.length = nSurv := List.length_replicate
  have hbc_le : ∀ j ≤ nSurv, bdryCnt j ≤ j := fun j _ => by
    simpa [bdryCnt] using List.length_filter_le (fun i => isIntW.getD i 0 != 1) (List.range j)
  have hspA : Assn.free dstA (1 + nSurv) =
      (dstA ↦ 0) * Assn.list (dstA + 1) ((List.range 0).map gA ++ D.drop 0) := by
    rw [l107_free_split dstA 1 nSurv]; simp [Assn.free, D]
  have hspB : Assn.free dstB (1 + nSurv) =
      (dstB ↦ 0) * Assn.list (dstB + 1) ((List.range 0).map gB ++ D.drop 0) := by
    rw [l107_free_split dstB 1 nSurv]; simp [Assn.free, D]
  sep_apply hspA; sep_apply hspB
  sep_step; sep_step; sep_step
  sep_for (fun j (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[sphP, nCells, survKsP, isIntP, nSurv, otnP, Fc, ctrF, dstA, dstB,
      bdryCnt j, j, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1,
      st.2.2.2.2.2.1, st.2.2.2.2.2.2],
     j ≤ nSurv,
     135 * (nSurv - j) + 12,
     [Assn.list sphP sphW, Assn.list survKsP survKs, Assn.list isIntP isIntW,
      Assn.list otnP otn, dstA ↦ ctrF, dstB ↦ ctrF,
      Assn.list (dstA + 1) ((List.range j).map gA ++ D.drop j),
      Assn.list (dstB + 1) ((List.range j).map gB ++ D.drop j)]⟩) with st
  · have hj : j < nSurv := by wr_omega
    have hbc_j : bdryCnt j ≤ j := hbc_le j (by wr_omega)
    sep_step
    sep_step
    · have h1 : isIntW.getD j 0 = 1 := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
      have hbc_succ : bdryCnt (j + 1) = bdryCnt j := by
        have hbn : (isIntW.getD j 0 != 1) = false := bne_eq_false_iff_eq.mpr h1
        dsimp only [bdryCnt]; rw [filter_range_succ_eb, hbn]; simp
      obtain ⟨h1', h2', h3', h4'⟩ := hdom j hj h1
      have hk_eq : survKs[j]'hj = survKs.getD j 0 := (List.getD_eq_getElem _ _ hj).symm
      have hi1 : nCells + survKs[j]'hj + 4 < sphW.length := by wr_omega
      have hA1 : sphW[nCells + survKs[j]'hj + 4]'hi1 =
          sphW.getD (4 + nCells + survKs.getD j 0) 0 := by
        rw [← List.getD_eq_getElem sphW 0 hi1, hk_eq]; congr 1; wr_omega
      have hi2 : sphW[nCells + survKs[j]'hj + 4]'hi1 + 1 < sphW.length := hA1.symm ▸ h2'
      have hA2a : sphW[sphW[nCells + survKs[j]'hj + 4]'hi1]'(by wr_omega) =
          sphW.getD (sphW.getD (4 + nCells + survKs.getD j 0) 0) 0 := by
        rw [← List.getD_eq_getElem sphW 0 (by wr_omega), hA1]
      have hA2b : sphW[sphW[nCells + survKs[j]'hj + 4]'hi1 + 1]'hi2 =
          sphW.getD (sphW.getD (4 + nCells + survKs.getD j 0) 0 + 1) 0 := by
        rw [← List.getD_eq_getElem sphW 0 hi2, hA1]
      have hi3 : sphW[sphW[nCells + survKs[j]'hj + 4]'hi1]'(by wr_omega) < otn.length :=
        hA2a.symm ▸ h3'
      have hi4 : sphW[sphW[nCells + survKs[j]'hj + 4]'hi1 + 1]'hi2 < otn.length :=
        hA2b.symm ▸ h4'
      have ha_eq : otn[sphW[sphW[nCells + survKs[j]'hj + 4]'hi1]'(by wr_omega)]'hi3 = gA j := by
        simp only [gA, h1, ↓reduceIte]; rw [← List.getD_eq_getElem otn 0 hi3, hA2a]
      have hb_eq : otn[sphW[sphW[nCells + survKs[j]'hj + 4]'hi1 + 1]'hi2]'hi4 = gB j := by
        simp only [gB, h1, ↓reduceIte]; rw [← List.getD_eq_getElem otn 0 hi4, hA2b]
      have hsetA : ((List.range j).map gA ++ D.drop j).set j (gA j) =
          (List.range (j + 1)).map gA ++ D.drop (j + 1) := by
        rw [list_set_pref_at_eb (by simp) (by rw [hDlen]; exact hj),
          List.range_succ, List.map_append, List.map_singleton]
      have hsetB : ((List.range j).map gB ++ D.drop j).set j (gB j) =
          (List.range (j + 1)).map gB ++ D.drop (j + 1) := by
        rw [list_set_pref_at_eb (by simp) (by rw [hDlen]; exact hj),
          List.range_succ, List.map_append, List.map_singleton]
      sep_step
      sep_step; (try subst refS)
      sep_step; (try subst fA)
      sep_step; (try subst fB)
      sep_step; (try subst aNew)
      sep_step; (try subst bNew)
      sep_step; rw [ha_eq, hsetA]
      sep_step; rw [hb_eq, hsetB]
    · have hne1 : isIntW.getD j 0 ≠ 1 := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
      have hbc_succ : bdryCnt (j + 1) = bdryCnt j + 1 := by
        have hbn : (isIntW.getD j 0 != 1) = true := bne_iff_ne.mpr hne1
        dsimp only [bdryCnt]; rw [filter_range_succ_eb, hbn]; simp
      have ha_eq : Fc + 4 * bdryCnt j = gA j := by simp only [gA, ite_eq_right hne1]
      have hb_eq : gA j + 2 = gB j := by simp only [gA, gB, ite_eq_right hne1]
      have hsetA : ((List.range j).map gA ++ D.drop j).set j (gA j) =
          (List.range (j + 1)).map gA ++ D.drop (j + 1) := by
        rw [list_set_pref_at_eb (by simp) (by rw [hDlen]; exact hj),
          List.range_succ, List.map_append, List.map_singleton]
      have hsetB : ((List.range j).map gB ++ D.drop j).set j (gB j) =
          (List.range (j + 1)).map gB ++ D.drop (j + 1) := by
        rw [list_set_pref_at_eb (by simp) (by rw [hDlen]; exact hj),
          List.range_succ, List.map_append, List.map_singleton]
      sep_step; (try subst aNew)
      sep_step; (try subst bNew)
      sep_step; rw [ha_eq, hsetA]
      sep_step; rw [hb_eq, hsetB]
      sep_step
  · have hAjoin : (dstA ↦ ctrF) * Assn.list (dstA + 1) ((List.range nSurv).map gA ++ D.drop nSurv) =
        Assn.list dstA (ctrF :: (List.range nSurv).map gA) := by
      simp [D, Assn.list_cons]
    have hBjoin : (dstB ↦ ctrF) * Assn.list (dstB + 1) ((List.range nSurv).map gB ++ D.drop nSurv) =
        Assn.list dstB (ctrF :: (List.range nSurv).map gB) := by
      simp [D, Assn.list_cons]
    sep_apply hAjoin; sep_apply hBjoin
    sep_step

/-! ## 2. `l107EmitSurvCells` -/

@[expose] public section

/-- Emit all `nSurv` relabeled surviving non-vortex cells from `sphP` into `dst`, returning total
words written. -/
wram_def l107EmitSurvCells (emitCellP : ℕ)
    (sphP, nCells, survKsP, nSurv, otnP, vInvP, eInvP, dst) {
  cur := 0
  for j in 0 .. nSurv {
    k := mem[survKsP + j]
    cS := mem[sphP + 4 + k]
    refS := mem[sphP + 4 + nCells + k]
    fA := mem[sphP + refS]
    fNew := mem[otnP + fA]
    len := emitCellP(sphP + cS, vInvP, eInvP, fNew, dst + cur)
    cur := cur + len
  }
  return cur
}

def l107EmitSurvCellsCost (outLen nSurv : ℕ) : ℕ := 80 * outLen + 220 * nSurv + 50

structure L107EmitSurvCellsInput where
  sphParts : List (List ℕ)
  nCells : ℕ
  cells : List Cell
  survKs : List ℕ
  otn : List ℕ
  vInv : List ℕ
  eInv : List ℕ
  dstCap : ℕ

/-- Expected flattened encoding of the relabeled surviving cells. -/
def l107SurvCellsOut (sphParts : List (List ℕ)) (nCells : ℕ) (cells : List Cell)
    (survKs otn vInv eInv : List ℕ) : List ℕ :=
  survKs.flatMap fun k =>
    let c := cells.getD k ⟨[], [], [], 0⟩
    let fA := (sphParts.getD (3 + nCells + k) []).getD 0 0
    (Cell.mk (c.ports.map fun v => vInv.getD v 0)
             (c.verts.map fun v => vInv.getD v 0)
             (c.edges.map fun e => eInv.getD e 0)
             (otn.getD fA 0)).encode

def l107EmitSurvCellsSpec (w : ℕ) : Spec L107EmitSurvCellsInput where
  pre := fun s args =>
    let sphW := encParts s.sphParts
    let out := l107SurvCellsOut s.sphParts s.nCells s.cells s.survKs s.otn s.vInv s.eInv
    ⨆ (sphP : ℕ) (survKsP : ℕ) (otnP : ℕ) (vInvP : ℕ) (eInvP : ℕ) (dst : ℕ),
      ⌜args = [sphP, s.nCells, survKsP, s.survKs.length, otnP, vInvP, eInvP, dst] ∧
        1 < 2 ^ w ∧ out.length ≤ s.dstCap ∧
        (∀ k ∈ s.survKs,
          k < s.nCells ∧ k < s.cells.length ∧
          3 + s.nCells + k < s.sphParts.length ∧
          s.sphParts.getD (3 + k) [] = (s.cells.getD k ⟨[], [], [], 0⟩).encode ∧
          0 < (s.sphParts.getD (3 + s.nCells + k) []).length ∧
          (s.sphParts.getD (3 + s.nCells + k) []).getD 0 0 < s.otn.length ∧
          (∀ v ∈ (s.cells.getD k ⟨[], [], [], 0⟩).ports, v < s.vInv.length) ∧
          (∀ v ∈ (s.cells.getD k ⟨[], [], [], 0⟩).verts, v < s.vInv.length) ∧
          (∀ e ∈ (s.cells.getD k ⟨[], [], [], 0⟩).edges, e < s.eInv.length)) ∧
        sphP + sphW.length < 2 ^ w ∧ survKsP + s.survKs.length < 2 ^ w ∧
        otnP + s.otn.length < 2 ^ w ∧ vInvP + s.vInv.length < 2 ^ w ∧
        eInvP + s.eInv.length < 2 ^ w ∧ dst + s.dstCap < 2 ^ w⌝ *
      Assn.list sphP sphW * Assn.list survKsP s.survKs * Assn.list otnP s.otn *
      Assn.list vInvP s.vInv * Assn.list eInvP s.eInv * Assn.free dst s.dstCap
  post := fun s args ret =>
    let sphW := encParts s.sphParts
    let out := l107SurvCellsOut s.sphParts s.nCells s.cells s.survKs s.otn s.vInv s.eInv
    ⨆ (sphP : ℕ) (survKsP : ℕ) (otnP : ℕ) (vInvP : ℕ) (eInvP : ℕ) (dst : ℕ),
      ⌜args = [sphP, s.nCells, survKsP, s.survKs.length, otnP, vInvP, eInvP, dst] ∧
        ret = out.length⌝ *
      Assn.list sphP sphW * Assn.list survKsP s.survKs * Assn.list otnP s.otn *
      Assn.list vInvP s.vInv * Assn.list eInvP s.eInv *
      Assn.list dst out * Assn.free (dst + out.length) (s.dstCap - out.length)

end

private lemma relabel_cell_encode_len (c : Cell) (vInv eInv : List ℕ) (fNew : ℕ) :
    (Cell.mk (c.ports.map fun v => vInv.getD v 0)
             (c.verts.map fun v => vInv.getD v 0)
             (c.edges.map fun e => eInv.getD e 0) fNew).encode.length = c.encode.length := by
  simp [Cell.encode, encList]

public theorem l107EmitSurvCells_meets {w : ℕ} {p : Program} {f emitCellP : ℕ}
    (hp : p.procs[f]? = some (l107EmitSurvCells emitCellP))
    (hemit : Meets w p emitCellP ((l107EmitOneCellSpec w).withCost fun s _ => l107EmitOneCellCost s.c)) :
    Meets w p f ((l107EmitSurvCellsSpec w).withCost fun s _ =>
      l107EmitSurvCellsCost
        (l107SurvCellsOut s.sphParts s.nCells s.cells s.survKs s.otn s.vInv s.eInv).length
        s.survKs.length) := by
  sep_enter s with hw1 houtCap hdom hsphP hskP hotnP hvP heP hdst
  rcases s with ⟨sphParts, nCells, cells, survKs, otn, vInv, eInv, dstCap⟩
  dsimp only [l107EmitSurvCellsCost, l107EmitOneCellCost] at *
  let sphW := encParts sphParts
  let fCell := fun k =>
    let c := cells.getD k ⟨[], [], [], 0⟩
    let fA := (sphParts.getD (3 + nCells + k) []).getD 0 0
    (Cell.mk (c.ports.map fun v => vInv.getD v 0)
             (c.verts.map fun v => vInv.getD v 0)
             (c.edges.map fun e => eInv.getD e 0) (otn.getD fA 0)).encode
  let pref := fun j => (survKs.take j).flatMap fCell
  have hpref_len_le : ∀ j ≤ survKs.length, (pref j).length ≤ (pref survKs.length).length := by
    intro j hj
    have hsp : survKs = survKs.take j ++ survKs.drop j := (List.take_append_drop j survKs).symm
    conv_rhs => dsimp only [pref]; rw [List.take_length, hsp, List.flatMap_append]
    simp only [List.length_append]; dsimp only [pref]; wr_omega
  have hout_eq : pref survKs.length = l107SurvCellsOut sphParts nCells cells survKs otn vInv eInv := by
    simp [pref, fCell, l107SurvCellsOut]
  have houtCap' : (pref survKs.length).length ≤ dstCap := by rw [hout_eq]; exact houtCap
  have hpref0 : (pref 0).length = 0 := rfl
  rw [← hout_eq]
  have hinit : Assn.free dst dstCap =
      Assn.list dst (pref 0) * Assn.free (dst + (pref 0).length) (dstCap - (pref 0).length) := by
    simp [pref]
  sep_apply hinit
  sep_step
  sep_for (fun j (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[sphP, nCells, survKsP, survKs.length, otnP, vInvP, eInvP, dst,
      (pref j).length, j, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
     j ≤ survKs.length,
     80 * ((pref survKs.length).length - (pref j).length) + 205 * (survKs.length - j) + 12,
     [Assn.list sphP sphW, Assn.list survKsP survKs, Assn.list otnP otn,
      Assn.list vInvP vInv, Assn.list eInvP eInv,
      Assn.list dst (pref j),
      Assn.free (dst + (pref j).length) (dstCap - (pref j).length)]⟩) with st
  · have hj : j < survKs.length := by wr_omega
    let k := survKs[j]'hj
    obtain ⟨hk_nC, hk_c, href_lt, hc_part, href_pos, hfA_lt, hpD, hvD, heD⟩ :=
      hdom k (List.getElem_mem hj)
    have hc_lt : 3 + k < sphParts.length := by wr_omega
    have hcS_idx : k + 4 < sphW.length := by
      have := parts_length_le_encParts sphParts; dsimp only [sphW]; wr_omega
    have hrefS_idx : nCells + k + 4 < sphW.length := by
      have := parts_length_le_encParts sphParts; dsimp only [sphW]; wr_omega
    have hcS_val : sphW[k + 4]'hcS_idx = partStart sphParts (3 + k) := by
      rw [← List.getD_eq_getElem sphW 0 hcS_idx]
      have h1 : k + 4 = (3 + k) + 1 := by wr_omega
      rw [h1]; exact encParts_getD_start sphParts (by wr_omega)
    have hrefS_val : sphW[nCells + k + 4]'hrefS_idx = partStart sphParts (3 + nCells + k) := by
      rw [← List.getD_eq_getElem sphW 0 hrefS_idx]
      have h1 : nCells + k + 4 = (3 + nCells + k) + 1 := by wr_omega
      rw [h1]; exact encParts_getD_start sphParts (by wr_omega)
    have href0_lt : partStart sphParts (3 + nCells + k) < sphW.length := by
      have := partStart_add_le sphParts href_lt; dsimp only [sphW]; wr_omega
    have href0_val : sphW[partStart sphParts (3 + nCells + k)]'href0_lt =
        (sphParts.getD (3 + nCells + k) []).getD 0 0 := by
      rw [← List.getD_eq_getElem sphW 0 href0_lt]
      simpa using encParts_getD_part sphParts href_lt href_pos
    let ck := cells.getD k ⟨[], [], [], 0⟩
    have hpref_succ : pref (j + 1) = pref j ++ fCell k := by
      dsimp only [pref]; rw [List.take_succ_eq_append_getElem hj, List.flatMap_append,
        List.flatMap_singleton]
    have hfCell_len : (fCell k).length = ck.encode.length := relabel_cell_encode_len ck vInv eInv _
    have hpref_le1 : (pref (j + 1)).length ≤ (pref survKs.length).length :=
      hpref_len_le (j + 1) (by wr_omega)
    have hpref_add : (pref (j + 1)).length = (pref j).length + ck.encode.length := by
      rw [hpref_succ, List.length_append, hfCell_len]
    have hfocus := assn_list_encParts_focus sphP sphParts hc_lt
    rw [hc_part] at hfocus
    have hfree_sp : Assn.free (dst + (pref j).length) (dstCap - (pref j).length) =
        Assn.free (dst + (pref j).length) ck.encode.length *
        Assn.free (dst + (pref j).length + ck.encode.length) (dstCap - (pref (j + 1)).length) := by
      have hcap_ge : ck.encode.length ≤ dstCap - (pref j).length := by wr_omega
      rw [← l107_free_split (dst + (pref j).length) ck.encode.length (dstCap - (pref (j + 1)).length)]
      congr 1; wr_omega
    sep_step
    sep_step; (try subst cS); rw [hcS_val]
    sep_step; (try subst refS); rw [hrefS_val]
    sep_step; (try subst fA); rw [href0_val]
    sep_step; (try subst fNew)
    sep_apply hfocus
    sep_apply hfree_sp
    have hc_bound : sphP + partStart sphParts (3 + k) + ck.encode.length < 2 ^ w := by
      have h1 := partStart_add_le sphParts hc_lt
      rw [hc_part] at h1
      change partStart sphParts (3 + k) + ck.encode.length ≤ (encParts sphParts).length at h1
      wr_omega
    sep_step from (⟨ck, vInv, eInv, otn[(sphParts.getD (3 + nCells + k) []).getD 0 0]'hfA_lt⟩ :
      L107EmitOneCellInput)
    sep_apply hfocus.symm
    have hmerge : Assn.list dst (pref j) *
        Assn.list (dst + (pref j).length)
          (Cell.mk (ck.ports.map fun v => vInv.getD v 0)
                   (ck.verts.map fun v => vInv.getD v 0)
                   (ck.edges.map fun e => eInv.getD e 0)
                   (otn[(sphParts.getD (3 + nCells + k) []).getD 0 0]'hfA_lt)).encode =
        Assn.list dst (pref (j + 1)) := by
      rw [hpref_succ, Assn.list_append]
      congr 1; simp only [fCell, ck, List.getD_eq_getElem otn 0 hfA_lt]
    sep_apply hmerge
    have hfree_eq : Assn.free (dst + (pref j).length + ck.encode.length) (dstCap - (pref (j + 1)).length) =
        Assn.free (dst + (pref (j + 1)).length) (dstCap - (pref (j + 1)).length) := by
      congr 1; wr_omega
    sep_apply hfree_eq
    sep_step
  · rw [hout_eq]
    sep_step

/-! ## 3. `l107EmitMappedRange` (cycles verts & edges) -/

@[expose] public section

/-- Emit `cnt` consecutive parts `p0 .. p0 + cnt - 1` of `srcP` (`encParts`), mapping each word
through `tblP`, appending to the `encParts` payload at `outP + cur` and recording end offsets at
`hdrP + i`. Returns the updated `cur`. -/
wram_def l107EmitMappedRange (liftP : ℕ) (srcP, p0, cnt, tblP, outP, hdrP, cur0) {
  cur := cur0
  for i in 0 .. cnt {
    s := mem[srcP + 1 + p0 + i]
    e := mem[srcP + 2 + p0 + i]
    len := e - s
    tmp := liftP(srcP + s, len, tblP, outP + cur)
    cur := cur + len
    mem[hdrP + i] := cur
  }
  return cur
}

def l107EmitMappedRangeCost (flatLen cnt : ℕ) : ℕ := 55 * flatLen + 100 * cnt + 40

structure L107EmitMappedRangeInput where
  srcParts : List (List ℕ)
  p0 : ℕ
  cnt : ℕ
  tbl : List ℕ
  cur0 : ℕ
  cap : ℕ

/-- Expected list of `cnt` mapped parts emitted by `l107EmitMappedRange`. -/
def l107MappedRangeParts (srcParts : List (List ℕ)) (p0 cnt : ℕ) (tbl : List ℕ) : List (List ℕ) :=
  List.ofFn fun i : Fin cnt => (srcParts.getD (p0 + i.1) []).map fun x => tbl.getD x 0

def l107EmitMappedRangeSpec (w : ℕ) : Spec L107EmitMappedRangeInput where
  pre := fun s args =>
    let srcW := encParts s.srcParts
    let ps := l107MappedRangeParts s.srcParts s.p0 s.cnt s.tbl
    ⨆ (srcP : ℕ) (tblP : ℕ) (outP : ℕ) (hdrP : ℕ),
      ⌜args = [srcP, s.p0, s.cnt, tblP, outP, hdrP, s.cur0] ∧ 1 < 2 ^ w ∧
        s.p0 + s.cnt ≤ s.srcParts.length ∧ ps.flatten.length ≤ s.cap ∧
        (∀ i < s.cnt, ∀ x ∈ s.srcParts.getD (s.p0 + i) [], x < s.tbl.length) ∧
        srcP + srcW.length < 2 ^ w ∧ tblP + s.tbl.length < 2 ^ w ∧
        outP + s.cur0 + s.cap < 2 ^ w ∧ hdrP + s.cnt < 2 ^ w⌝ *
      Assn.list srcP srcW * Assn.list tblP s.tbl *
      Assn.free (outP + s.cur0) s.cap * Assn.free hdrP s.cnt
  post := fun s args ret =>
    let srcW := encParts s.srcParts
    let ps := l107MappedRangeParts s.srcParts s.p0 s.cnt s.tbl
    ⨆ (srcP : ℕ) (tblP : ℕ) (outP : ℕ) (hdrP : ℕ),
      ⌜args = [srcP, s.p0, s.cnt, tblP, outP, hdrP, s.cur0] ∧
        ret = s.cur0 + ps.flatten.length⌝ *
      Assn.list srcP srcW * Assn.list tblP s.tbl *
      Assn.list (outP + s.cur0) ps.flatten *
      Assn.free (outP + s.cur0 + ps.flatten.length) (s.cap - ps.flatten.length) *
      Assn.list hdrP (partEnds s.cur0 ps)

end

public theorem l107EmitMappedRange_meets {w : ℕ} {p : Program} {f liftP : ℕ}
    (hp : p.procs[f]? = some (l107EmitMappedRange liftP))
    (hlift : Meets w p liftP ((l107LiftCycleSpec w).withCost fun x _ => l107LiftCycleCost x.1.length)) :
    Meets w p f ((l107EmitMappedRangeSpec w).withCost fun s _ =>
      l107EmitMappedRangeCost (l107MappedRangeParts s.srcParts s.p0 s.cnt s.tbl).flatten.length s.cnt) := by
  sep_enter s with hw1 hpEnd hcap hdom hsrcP htblP houtP hhdrP
  rcases s with ⟨srcParts, p0, cnt, tbl, cur0, cap⟩
  dsimp only [l107EmitMappedRangeCost, l107LiftCycleCost] at *
  let srcW := encParts srcParts
  let ps := l107MappedRangeParts srcParts p0 cnt tbl
  have hpsL : ps.length = cnt := List.length_ofFn
  let pref := fun i => (ps.take i).flatten
  have hpref_le : ∀ i ≤ cnt, (pref i).length ≤ ps.flatten.length := by
    intro i hi
    have hsp : ps = ps.take i ++ ps.drop i := (List.take_append_drop i ps).symm
    conv_rhs => rw [hsp, List.flatten_append]
    simp only [List.length_append]; dsimp only [pref]; wr_omega
  let D := List.replicate cnt 0
  have hDlen : D.length = cnt := List.length_replicate
  have hcap' : ps.flatten.length ≤ cap := hcap
  have hpref0 : (pref 0).length = 0 := by simp [pref]
  have hps_eq : (l107MappedRangeParts srcParts p0 cnt tbl).flatten.length = ps.flatten.length := rfl
  rw [hps_eq]
  have hinitO : Assn.free (outP + cur0) cap =
      Assn.list (outP + cur0) (pref 0) * Assn.free (outP + cur0 + (pref 0).length) (cap - (pref 0).length) := by
    have h0 : pref 0 = [] := by simp [pref]
    rw [h0, List.length_nil, Nat.add_zero, Nat.sub_zero, Assn.list_nil, one_mul]
  have hinitH : Assn.free hdrP cnt = Assn.list hdrP (partEnds cur0 (ps.take 0) ++ D.drop 0) := by
    simp [Assn.free, partEnds_nil, D]
  sep_apply hinitO; sep_apply hinitH
  sep_step
  sep_for (fun i (st : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[srcP, p0, cnt, tblP, outP, hdrP, cur0, cur0 + (pref i).length, i,
      st.1, st.2.1, st.2.2.1, st.2.2.2],
     i ≤ cnt,
     55 * (ps.flatten.length - (pref i).length) + 86 * (cnt - i) + 12,
     [Assn.list srcP srcW, Assn.list tblP tbl,
      Assn.list (outP + cur0) (pref i),
      Assn.free (outP + cur0 + (pref i).length) (cap - (pref i).length),
      Assn.list hdrP (partEnds cur0 (ps.take i) ++ D.drop i)]⟩) with st
  · have hi : i < cnt := by wr_omega
    have hpi : p0 + i < srcParts.length := by wr_omega
    let part := srcParts.getD (p0 + i) []
    have hs_idx : p0 + i + 1 < srcW.length := by
      have := parts_length_le_encParts srcParts; dsimp only [srcW]; wr_omega
    have he_idx : p0 + i + 2 < srcW.length := by
      have := parts_length_le_encParts srcParts; dsimp only [srcW]; wr_omega
    have hs_val : srcW[p0 + i + 1]'hs_idx = partStart srcParts (p0 + i) := by
      rw [← List.getD_eq_getElem srcW 0 hs_idx]; exact encParts_getD_start srcParts (by wr_omega)
    have he_val : srcW[p0 + i + 2]'he_idx = partStart srcParts (p0 + i + 1) := by
      rw [← List.getD_eq_getElem srcW 0 he_idx]
      have h1 : p0 + i + 2 = (p0 + i + 1) + 1 := by wr_omega
      rw [h1]; exact encParts_getD_start srcParts (by wr_omega)
    have hlen_sub : partStart srcParts (p0 + i + 1) - partStart srcParts (p0 + i) = part.length :=
      encParts_partStart_sub srcParts hpi
    have hpsi : ps[i]'(hpsL.symm ▸ hi) = part.map fun x => tbl.getD x 0 := by
      simp [ps, l107MappedRangeParts, part]
    have htake_succ : ps.take (i + 1) = ps.take i ++ [part.map fun x => tbl.getD x 0] := by
      rw [List.take_succ_eq_append_getElem (hpsL.symm ▸ hi), hpsi]
    have hpref_succ : pref (i + 1) = pref i ++ part.map fun x => tbl.getD x 0 := by
      simp [pref, htake_succ, List.flatten_append]
    have hpref_add : (pref (i + 1)).length = (pref i).length + part.length := by
      rw [hpref_succ, List.length_append, List.length_map]
    have hpref_le1 : (pref (i + 1)).length ≤ ps.flatten.length := hpref_le (i + 1) (by wr_omega)
    have hfocus := assn_list_encParts_focus srcP srcParts hpi
    have hfree_sp : Assn.free (outP + cur0 + (pref i).length) (cap - (pref i).length) =
        Assn.free (outP + (cur0 + (pref i).length)) part.length *
        Assn.free (outP + cur0 + (pref (i + 1)).length) (cap - (pref (i + 1)).length) := by
      have h1 : outP + cur0 + (pref i).length = outP + (cur0 + (pref i).length) := by wr_omega
      have h2 : outP + (cur0 + (pref i).length) + part.length =
          outP + cur0 + (pref (i + 1)).length := by wr_omega
      rw [h1, ← h2, ← l107_free_split (outP + (cur0 + (pref i).length)) part.length (cap - (pref (i + 1)).length)]
      congr 1; wr_omega
    have hhdrL : (partEnds cur0 (ps.take i) ++ D.drop i).length = cnt := by
      rw [List.length_append, partEnds_length, List.length_take, hpsL, List.length_drop, hDlen]; wr_omega
    have hsetH : (partEnds cur0 (ps.take i) ++ D.drop i).set i (cur0 + (pref (i + 1)).length) =
        partEnds cur0 (ps.take (i + 1)) ++ D.drop (i + 1) := by
      rw [list_set_pref_at_eb (by rw [partEnds_length, List.length_take, hpsL]; wr_omega)
          (by rw [hDlen]; exact hi),
        htake_succ, partEnds_snoc]
      congr 2; congr 1
      have hfl : ((ps.take i).map List.length).sum = (pref i).length := by
        dsimp only [pref]; rw [List.length_flatten]
      rw [hpref_add, List.length_map, hfl]; wr_omega
    sep_step; (try subst s); rw [hs_val]
    sep_step; (try subst e); rw [he_val]
    sep_step; (try subst len); rw [hlen_sub]
    sep_apply hfocus
    sep_apply hfree_sp
    have hsrc_b : srcP + partStart srcParts (p0 + i) + part.length < 2 ^ w := by
      have h1 := partStart_add_le srcParts hpi
      change partStart srcParts (p0 + i) + part.length ≤ (encParts srcParts).length at h1
      wr_omega
    have hpart_dom : ∀ x ∈ part, x < tbl.length := hdom i hi
    sep_step from (part, tbl)
    sep_apply hfocus.symm
    have hmerge : Assn.list (outP + cur0) (pref i) *
        Assn.list (outP + (cur0 + (pref i).length)) (part.map fun x => tbl.getD x 0) =
        Assn.list (outP + cur0) (pref (i + 1)) := by
      rw [hpref_succ, Assn.list_append, show outP + cur0 + (pref i).length =
        outP + (cur0 + (pref i).length) by wr_omega]
    sep_apply hmerge
    sep_step
    sep_step
    · subst cur
      rw [show cur0 + (pref i).length + part.length = cur0 + (pref (i + 1)).length by wr_omega]
      exact hsetH
  · have htake_all : ps.take cnt = ps := List.take_of_length_le (le_of_eq hpsL)
    simp only [pref, htake_all, D, List.drop_replicate, Nat.sub_self, List.replicate_zero,
      List.append_nil]
    rw [← hps_eq]
    sep_step


end MinorDecomp
