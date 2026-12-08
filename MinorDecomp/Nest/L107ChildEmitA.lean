module

public import MinorDecomp.Nest.L107ChildPrepSpecs
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Child Cylinder Emitters — Part A (`L107ChildEmitA`)

Self-contained, kind-generic Word-RAM emitters used by `l107ChildCylWords`:
1. `l107EmitGraph`: emits `S_c.graph.encode = vLen :: eLen :: flatMap [vInv u, vInv v]`.
2. `l107ExtractTraceLabels`: reads `lab[cyc[i]] - 1` along a trace `cyc` (for `B.topList` and
   `B.l107PeelCtrPorts` when `m > 0`).
3. `l107EmitNodeMap`: emits `F :: t0 ++ t1 ++ t2 ++ lb` (`NodeMap.encode`).
4. `l107EmitOneCell`: reads one encoded `Cell` and emits its relabeled `Cell.encode` with new face.
5. `l107PrepRefine`: scans surviving cells and extracts boundary `(face, u, v)` arrays for
   `l107ChildRefineBdry`.
6. `l107EmitShrunkFaces`: emits `faceA` and `faceB` arrays (`1 + nSurv` words each).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 0. Pure list-update helpers -/

private lemma list_set_pref_at_ea {α : Type*} {A D : List α} {k : ℕ} {v : α}
    (hA : A.length = k) (hk : k < D.length) :
    (A ++ D.drop k).set k v = (A ++ [v]) ++ D.drop (k + 1) := by
  have hdrop : D.drop k = D[k]'hk :: D.drop (k + 1) := List.drop_eq_getElem_cons hk
  rw [hdrop, List.set_append, ite_eq_right (by wr_omega), hA, Nat.sub_self, List.set_cons_zero,
    List.append_assoc, List.singleton_append]

private lemma list_flatMap_pair_len {α : Type*} (l : List (α × α)) :
    (l.flatMap fun p => [p.1, p.2]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih]; wr_omega

private lemma list_set_pair_pref_at {α : Type*} {A D : List α} {k : ℕ} {u v : α}
    (hA : A.length = k) (hk : k + 1 < D.length) :
    ((A ++ D.drop k).set k u).set (k + 1) v = (A ++ [u, v]) ++ D.drop (k + 2) := by
  rw [list_set_pref_at_ea hA (by wr_omega)]
  have hA1 : (A ++ [u]).length = k + 1 := by simp [hA]
  rw [list_set_pref_at_ea hA1 hk]
  simp [List.append_assoc, Nat.add_assoc]

/-! ## 1. `l107EmitGraph` -/

@[expose] public section

/-- Emit `(l107ChildGraph G vList eList).encode` at `dst` (`2 + 2 * eLen` words). -/
wram_def l107EmitGraph (gEdgesP, eListP, eLen, vLen, vInvP, dst) {
  mem[dst] := vLen
  mem[dst + 1] := eLen
  for i in 0 .. eLen {
    e := mem[eListP + i]
    u := mem[gEdgesP + 2 * e]
    v := mem[gEdgesP + 2 * e + 1]
    u2 := mem[vInvP + u]
    v2 := mem[vInvP + v]
    mem[dst + 2 + 2 * i] := u2
    mem[dst + 2 + 2 * i + 1] := v2
  }
  return 0
}

def l107EmitGraphCost (eLen : ℕ) : ℕ := 95 * eLen + 45

structure L107EmitGraphInput where
  gEdges : List (ℕ × ℕ)
  eList : List ℕ
  vLen : ℕ
  vInv : List ℕ

def l107EmitGraphSpec (w : ℕ) : Spec L107EmitGraphInput where
  pre := fun s args =>
    let gFlat := s.gEdges.flatMap fun p => [p.1, p.2]
    ⨆ (gEdgesP : ℕ) (eListP : ℕ) (vInvP : ℕ) (dst : ℕ),
      ⌜args = [gEdgesP, eListP, s.eList.length, s.vLen, vInvP, dst] ∧ 1 < 2 ^ w ∧
        (∀ e ∈ s.eList, e < s.gEdges.length ∧
          (s.gEdges.getD e (0, 0)).1 < s.vInv.length ∧
          (s.gEdges.getD e (0, 0)).2 < s.vInv.length) ∧
        gEdgesP + gFlat.length < 2 ^ w ∧ eListP + s.eList.length < 2 ^ w ∧
        vInvP + s.vInv.length < 2 ^ w ∧ dst + (2 + 2 * s.eList.length) < 2 ^ w⌝ *
      Assn.list gEdgesP gFlat * Assn.list eListP s.eList * Assn.list vInvP s.vInv *
      Assn.free dst (2 + 2 * s.eList.length)
  post := fun s args ret =>
    let gFlat := s.gEdges.flatMap fun p => [p.1, p.2]
    let edgesOut := s.eList.map fun e =>
      (s.vInv.getD (s.gEdges.getD e (0, 0)).1 0, s.vInv.getD (s.gEdges.getD e (0, 0)).2 0)
    ⨆ (gEdgesP : ℕ) (eListP : ℕ) (vInvP : ℕ) (dst : ℕ),
      ⌜args = [gEdgesP, eListP, s.eList.length, s.vLen, vInvP, dst] ∧ ret = 0⌝ *
      Assn.list gEdgesP gFlat * Assn.list eListP s.eList * Assn.list vInvP s.vInv *
      Assn.list dst (s.vLen :: encPairs edgesOut)

end

private lemma flatMap_pair_getElem_even (es : List (ℕ × ℕ)) {e : ℕ} (he : e < es.length) :
    (es.flatMap fun p => [p.1, p.2])[2 * e]'(by rw [list_flatMap_pair_len]; wr_omega) =
      (es.getD e (0, 0)).1 := by
  induction es generalizing e with
  | nil => simp at he
  | cons p ps ih =>
    cases e with
    | zero => simp
    | succ e =>
      have he' : e < ps.length := by simpa using he
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getD_cons_succ]
      have hidx : 2 * (e + 1) = (2 * e) + 2 := by wr_omega
      simp only [hidx, List.getElem_cons_succ]
      exact ih he'

private lemma flatMap_pair_getElem_odd (es : List (ℕ × ℕ)) {e : ℕ} (he : e < es.length) :
    (es.flatMap fun p => [p.1, p.2])[2 * e + 1]'(by rw [list_flatMap_pair_len]; wr_omega) =
      (es.getD e (0, 0)).2 := by
  induction es generalizing e with
  | nil => simp at he
  | cons p ps ih =>
    cases e with
    | zero => simp
    | succ e =>
      have he' : e < ps.length := by simpa using he
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getD_cons_succ]
      have hidx : 2 * (e + 1) + 1 = (2 * e + 1) + 2 := by wr_omega
      simp only [hidx, List.getElem_cons_succ]
      exact ih he'

public theorem l107EmitGraph_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l107EmitGraph) :
    Meets w p f ((l107EmitGraphSpec w).withCost fun s _ => l107EmitGraphCost s.eList.length) := by
  sep_enter s with hw1 hdom hgP heP hvP hdst
  rcases s with ⟨gEdges, eList, vLen, vInv⟩
  dsimp only [l107EmitGraphCost] at *
  let gFlat := gEdges.flatMap fun p => [p.1, p.2]
  have hgFlatL : gFlat.length = 2 * gEdges.length := list_flatMap_pair_len gEdges
  let edgesOut := eList.map fun e =>
    (vInv.getD (gEdges.getD e (0, 0)).1 0, vInv.getD (gEdges.getD e (0, 0)).2 0)
  have heOutL : edgesOut.length = eList.length := List.length_map _
  let D := List.replicate (2 * eList.length) 0
  have hDlen : D.length = 2 * eList.length := List.length_replicate
  have hsplit0 : Assn.free dst (2 + 2 * eList.length) =
      (dst ↦ 0) * (dst + 1 ↦ 0) * Assn.list (dst + 2)
        ((edgesOut.take 0).flatMap (fun p => [p.1, p.2]) ++ D.drop 0) := by
    have h2 : 2 + 2 * eList.length = 1 + (1 + 2 * eList.length) := by wr_omega
    rw [h2, l107_free_split dst 1 (1 + 2 * eList.length),
      l107_free_split (dst + 1) 1 (2 * eList.length)]
    simp only [Assn.free, List.replicate_one, Assn.list_singleton, List.take_zero,
      List.flatMap_nil, List.drop_zero, List.nil_append, D, Nat.add_assoc, ← mul_assoc]
  sep_apply hsplit0
  sep_step
  sep_step
  sep_for (fun i (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[gEdgesP, eListP, eList.length, vLen, vInvP, dst, i, st.1, st.2.1, st.2.2.1,
      st.2.2.2.1, st.2.2.2.2],
     i ≤ eList.length,
     82 * (eList.length - i) + 12,
     [Assn.list gEdgesP gFlat, Assn.list eListP eList, Assn.list vInvP vInv,
      dst ↦ vLen, dst + 1 ↦ eList.length,
      Assn.list (dst + 2) ((edgesOut.take i).flatMap (fun p => [p.1, p.2]) ++ D.drop (2 * i))]⟩) with st
  · have hi : i < eList.length := by wr_omega
    obtain ⟨he_lt, hu_lt, hv_lt⟩ := hdom _ (List.getElem_mem hi)
    have hgu : gFlat[2 * eList[i]'hi]'(by rw [hgFlatL]; wr_omega) = (gEdges.getD (eList[i]'hi) (0, 0)).1 :=
      flatMap_pair_getElem_even gEdges he_lt
    have hgv : gFlat[2 * eList[i]'hi + 1]'(by rw [hgFlatL]; wr_omega) = (gEdges.getD (eList[i]'hi) (0, 0)).2 :=
      flatMap_pair_getElem_odd gEdges he_lt
    have hprefL : ((edgesOut.take i).flatMap fun p => [p.1, p.2]).length = 2 * i := by
      rw [list_flatMap_pair_len, List.length_take, heOutL, Nat.min_eq_left (by wr_omega)]
    have htake1 : (edgesOut.take (i + 1)).flatMap (fun p => [p.1, p.2]) =
        (edgesOut.take i).flatMap (fun p => [p.1, p.2]) ++
        [vInv[gFlat[2 * eList[i]'hi]'(by rw [hgFlatL]; wr_omega)]'(by rw [hgu]; exact hu_lt),
         vInv[gFlat[2 * eList[i]'hi + 1]'(by rw [hgFlatL]; wr_omega)]'(by rw [hgv]; exact hv_lt)] := by
      rw [List.take_succ_eq_append_getElem (heOutL.symm ▸ hi), List.flatMap_append,
        List.flatMap_singleton]
      congr 1
      simp only [edgesOut, List.getElem_map]
      rw [← List.getD_eq_getElem vInv 0 (by rw [hgu]; exact hu_lt),
          ← List.getD_eq_getElem vInv 0 (by rw [hgv]; exact hv_lt), hgu, hgv]
    have hset : (((edgesOut.take i).flatMap (fun p => [p.1, p.2]) ++ D.drop (2 * i)).set (2 * i)
        (vInv[gFlat[2 * eList[i]'hi]'(by rw [hgFlatL]; wr_omega)]'(by rw [hgu]; exact hu_lt))).set
        (2 * i + 1)
        (vInv[gFlat[2 * eList[i]'hi + 1]'(by rw [hgFlatL]; wr_omega)]'(by rw [hgv]; exact hv_lt)) =
        (edgesOut.take (i + 1)).flatMap (fun p => [p.1, p.2]) ++ D.drop (2 * (i + 1)) := by
      rw [list_set_pair_pref_at hprefL (by rw [hDlen]; wr_omega), htake1,
        show 2 * i + 2 = 2 * (i + 1) by wr_omega]
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
  · have hdone : (dst ↦ vLen) * (dst + 1 ↦ eList.length) *
        Assn.list (dst + 2)
          ((edgesOut.take eList.length).flatMap (fun p => [p.1, p.2]) ++ D.drop (2 * eList.length)) =
        Assn.list dst (vLen :: encPairs edgesOut) := by
      rw [List.take_of_length_le (le_of_eq heOutL),
        show D.drop (2 * eList.length) = [] by simp [D], List.append_nil]
      simp only [encPairs, heOutL, Assn.list_cons]
      rw [show dst + 1 + 1 = dst + 2 by wr_omega, mul_assoc]
    sep_apply hdone
    sep_step

/-! ## 2. `l107ExtractTraceLabels` -/

@[expose] public section

/-- Read `lab[cyc[i]] - 1` for each `i < cycLen`, writing to `dst`. -/
wram_def l107ExtractTraceLabels (cycP, cycLen, labP, dst) {
  for i in 0 .. cycLen {
    z := mem[cycP + i]
    c := mem[labP + z]
    mem[dst + i] := c - 1
  }
  return 0
}

def l107ExtractTraceLabelsCost (len : ℕ) : ℕ := 55 * len + 30

def l107ExtractTraceLabelsSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (cyc, lab) args => ⨆ (cycP : ℕ) (labP : ℕ) (dst : ℕ),
    ⌜args = [cycP, cyc.length, labP, dst] ∧ 1 < 2 ^ w ∧
      (∀ z ∈ cyc, z < lab.length) ∧
      cycP + cyc.length < 2 ^ w ∧ labP + lab.length < 2 ^ w ∧ dst + cyc.length < 2 ^ w⌝ *
    Assn.list cycP cyc * Assn.list labP lab * Assn.free dst cyc.length
  post := fun (cyc, lab) args ret => ⨆ (cycP : ℕ) (labP : ℕ) (dst : ℕ),
    ⌜args = [cycP, cyc.length, labP, dst] ∧ ret = 0⌝ *
    Assn.list cycP cyc * Assn.list labP lab *
    Assn.list dst (cyc.map fun z => lab.getD z 0 - 1)

end

public theorem l107ExtractTraceLabels_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l107ExtractTraceLabels) :
    Meets w p f ((l107ExtractTraceLabelsSpec w).withCost fun x _ =>
      l107ExtractTraceLabelsCost x.1.length) := by
  sep_enter ⟨cyc, lab⟩ with hw1 hdom hcycP hlabP hdst
  dsimp only [l107ExtractTraceLabelsCost]
  let out := cyc.map fun z => lab.getD z 0 - 1
  have houtL : out.length = cyc.length := List.length_map _
  let D := List.replicate cyc.length 0
  have hDlen : D.length = cyc.length := List.length_replicate
  have hinitD : Assn.free dst cyc.length = Assn.list dst (out.take 0 ++ D.drop 0) := by
    simp [Assn.free, D]
  sep_apply hinitD
  sep_for (fun i (st : ℕ × ℕ) =>
    ⟨[cycP, cyc.length, labP, dst, i, st.1, st.2],
     i ≤ cyc.length,
     44 * (cyc.length - i) + 12,
     [Assn.list cycP cyc, Assn.list labP lab,
      Assn.list dst (out.take i ++ D.drop i)]⟩) with st
  · have hi : i < cyc.length := by wr_omega
    have hz_lt : cyc[i]'hi < lab.length := hdom _ (List.getElem_mem hi)
    have hout_i : out[i]'(houtL.symm ▸ hi) = lab[cyc[i]'hi]'hz_lt - 1 := by
      simp only [out, List.getElem_map, List.getD_eq_getElem lab 0 hz_lt]
    have hset : (out.take i ++ D.drop i).set i (lab[cyc[i]'hi]'hz_lt - 1) =
        out.take (i + 1) ++ D.drop (i + 1) := by
      rw [list_set_pref_at_ea (by simp [houtL]; wr_omega) (by rw [hDlen]; exact hi), ← hout_i,
        List.take_succ_eq_append_getElem (houtL.symm ▸ hi)]
    sep_step
    sep_step
    sep_step
  · simp only [D, List.drop_replicate, Nat.sub_self, List.replicate_zero, List.append_nil,
      List.take_of_length_le (le_of_eq houtL)]
    sep_step

/-! ## 3. `l107EmitNodeMap` -/

@[expose] public section

/-- Emit `F :: t0 ++ t1 ++ t2 ++ lb` (`4 * F + 1` words) at `dst` using `WordRAM.Std.copy`. -/
wram_def l107EmitNodeMap (copyP : ℕ) (F, t0P, t1P, t2P, lbP, dst) {
  mem[dst] := F
  tmp := copyP(t0P, dst + 1, F)
  tmp := copyP(t1P, dst + 1 + F, F)
  tmp := copyP(t2P, dst + 1 + F + F, F)
  tmp := copyP(lbP, dst + 1 + F + F + F, F)
  return 0
}

def l107EmitNodeMapCost (F : ℕ) : ℕ := 80 * F + 100

structure L107EmitNodeMapInput where
  t0 : List ℕ
  t1 : List ℕ
  t2 : List ℕ
  lb : List ℕ

def l107EmitNodeMapSpec (w : ℕ) : Spec L107EmitNodeMapInput where
  pre := fun s args =>
    let F := s.t0.length
    ⨆ (t0P : ℕ) (t1P : ℕ) (t2P : ℕ) (lbP : ℕ) (dst : ℕ),
      ⌜args = [F, t0P, t1P, t2P, lbP, dst] ∧ 1 < 2 ^ w ∧
        s.t1.length = F ∧ s.t2.length = F ∧ s.lb.length = F ∧
        dst + (4 * F + 1) < 2 ^ w⌝ *
      Assn.list t0P s.t0 * Assn.list t1P s.t1 * Assn.list t2P s.t2 * Assn.list lbP s.lb *
      Assn.free dst (4 * F + 1)
  post := fun s args ret =>
    let F := s.t0.length
    ⨆ (t0P : ℕ) (t1P : ℕ) (t2P : ℕ) (lbP : ℕ) (dst : ℕ),
      ⌜args = [F, t0P, t1P, t2P, lbP, dst] ∧ ret = 0⌝ *
      Assn.list t0P s.t0 * Assn.list t1P s.t1 * Assn.list t2P s.t2 * Assn.list lbP s.lb *
      Assn.list dst (F :: s.t0 ++ s.t1 ++ s.t2 ++ s.lb)

end

public theorem l107EmitNodeMap_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (l107EmitNodeMap copyP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f ((l107EmitNodeMapSpec w).withCost fun s _ => l107EmitNodeMapCost s.t0.length) := by
  sep_enter s with hw1 ht1L ht2L hlbL hdst
  rcases s with ⟨t0, t1, t2, lb⟩
  dsimp only [l107EmitNodeMapCost] at *
  let F := t0.length
  have hsplit : Assn.free dst (4 * F + 1) =
      (dst ↦ 0) * Assn.list (dst + 1) (List.replicate F 0) *
      Assn.list (dst + 1 + F) (List.replicate F 0) *
      Assn.list (dst + 1 + F + F) (List.replicate F 0) *
      Assn.list (dst + 1 + F + F + F) (List.replicate F 0) := by
    have h4 : 4 * F + 1 = 1 + (F + (F + (F + F))) := by wr_omega
    rw [h4, l107_free_split dst 1, l107_free_split (dst + 1) F,
      l107_free_split (dst + 1 + F) F, l107_free_split (dst + 1 + F + F) F]
    simp only [Assn.free, List.replicate_one, Assn.list_singleton, mul_assoc]
  sep_apply hsplit
  sep_step
  sep_step from (t0, List.replicate F 0)
  sep_step from (t1, List.replicate F 0)
  sep_step from (t2, List.replicate F 0)
  sep_step from (lb, List.replicate F 0)
  have hjoin : (dst ↦ F) * Assn.list (dst + 1) t0 * Assn.list (dst + 1 + F) t1 *
      Assn.list (dst + 1 + F + F) t2 * Assn.list (dst + 1 + F + F + F) lb =
      Assn.list dst (F :: t0 ++ t1 ++ t2 ++ lb) := by
    simp only [List.cons_append, Assn.list_cons, Assn.list_append, List.length_append,
      ht1L, ht2L, mul_assoc]
    have h1 : dst + 1 + F = dst + 1 + t0.length := rfl
    have h2 : dst + 1 + (t0.length + F) = dst + 1 + F + F := by wr_omega
    have h3 : dst + 1 + (t0.length + F + F) = dst + 1 + F + F + F := by wr_omega
    rw [h1, h2, h3]
  sep_apply hjoin
  sep_step

/-! ## 4. `l107EmitOneCell` -/

@[expose] public section

/-- Read an encoded `Cell` at `cellP` and emit its relabeled `Cell.encode` with `faceVal` at `dst`,
returning the number of words written (`c.encode.length`). -/
wram_def l107EmitOneCell (liftP : ℕ) (cellP, vInvP, eInvP, faceVal, dst) {
  pLen := mem[cellP]
  mem[dst] := pLen
  tmp := liftP(cellP + 1, pLen, vInvP, dst + 1)
  offV := 1 + pLen
  vLen := mem[cellP + offV]
  mem[dst + offV] := vLen
  tmp := liftP(cellP + offV + 1, vLen, vInvP, dst + offV + 1)
  offE := offV + 1 + vLen
  eLen := mem[cellP + offE]
  mem[dst + offE] := eLen
  tmp := liftP(cellP + offE + 1, eLen, eInvP, dst + offE + 1)
  offF := offE + 1 + eLen
  mem[dst + offF] := faceVal
  return offF + 1
}

def l107EmitOneCellCost (c : Cell) : ℕ := 70 * c.encode.length + 120

structure L107EmitOneCellInput where
  c : Cell
  vInv : List ℕ
  eInv : List ℕ
  faceVal : ℕ

def l107EmitOneCellSpec (w : ℕ) : Spec L107EmitOneCellInput where
  pre := fun s args =>
    let len := s.c.encode.length
    ⨆ (cellP : ℕ) (vInvP : ℕ) (eInvP : ℕ) (dst : ℕ),
      ⌜args = [cellP, vInvP, eInvP, s.faceVal, dst] ∧ 1 < 2 ^ w ∧
        (∀ v ∈ s.c.ports, v < s.vInv.length) ∧
        (∀ v ∈ s.c.verts, v < s.vInv.length) ∧
        (∀ e ∈ s.c.edges, e < s.eInv.length) ∧
        cellP + len < 2 ^ w ∧ vInvP + s.vInv.length < 2 ^ w ∧
        eInvP + s.eInv.length < 2 ^ w ∧ dst + len < 2 ^ w⌝ *
      Assn.list cellP s.c.encode * Assn.list vInvP s.vInv * Assn.list eInvP s.eInv *
      Assn.free dst len
  post := fun s args ret =>
    let c' : Cell := ⟨s.c.ports.map fun v => s.vInv.getD v 0,
      s.c.verts.map fun v => s.vInv.getD v 0,
      s.c.edges.map fun e => s.eInv.getD e 0, s.faceVal⟩
    ⨆ (cellP : ℕ) (vInvP : ℕ) (eInvP : ℕ) (dst : ℕ),
      ⌜args = [cellP, vInvP, eInvP, s.faceVal, dst] ∧ ret = s.c.encode.length⌝ *
      Assn.list cellP s.c.encode * Assn.list vInvP s.vInv * Assn.list eInvP s.eInv *
      Assn.list dst c'.encode

end

private lemma cell_encode_split_assn (p : ℕ) (c : Cell) :
    Assn.list p c.encode =
      (p ↦ c.ports.length) * Assn.list (p + 1) c.ports *
      (p + (1 + c.ports.length) ↦ c.verts.length) *
        Assn.list (p + (1 + c.ports.length) + 1) c.verts *
      (p + (1 + c.ports.length + 1 + c.verts.length) ↦ c.edges.length) *
        Assn.list (p + (1 + c.ports.length + 1 + c.verts.length) + 1) c.edges *
      (p + (1 + c.ports.length + 1 + c.verts.length + 1 + c.edges.length) ↦ c.face) := by
  unfold Cell.encode encList
  simp only [Assn.list_append, Assn.list_cons, Assn.list_nil, List.length_append,
    List.length_cons, mul_assoc, mul_one]
  have h1 : p + (c.ports.length + 1) = p + (1 + c.ports.length) := by wr_omega
  have h2 : p + (c.ports.length + 1 + (c.verts.length + 1)) =
      p + (1 + c.ports.length + 1 + c.verts.length) := by wr_omega
  have h3 : p + (c.ports.length + 1 + (c.verts.length + 1) + (c.edges.length + 1)) =
      p + (1 + c.ports.length + 1 + c.verts.length + 1 + c.edges.length) := by wr_omega
  rw [h1, h2, h3]

public theorem l107EmitOneCell_meets {w : ℕ} {p : Program} {f liftP : ℕ}
    (hp : p.procs[f]? = some (l107EmitOneCell liftP))
    (hlift : Meets w p liftP ((l107LiftCycleSpec w).withCost fun x _ => l107LiftCycleCost x.1.length)) :
    Meets w p f ((l107EmitOneCellSpec w).withCost fun s _ => l107EmitOneCellCost s.c) := by
  sep_enter s with hw1 hpD hvD heD hcellP hvP heP hdst
  rcases s with ⟨c, vInv, eInv, faceVal⟩
  dsimp only [l107EmitOneCellCost, l107LiftCycleCost] at *
  have hlen : c.encode.length = 4 + c.ports.length + c.verts.length + c.edges.length := by
    simp [Cell.encode, encList]; wr_omega
  have hsrc : Assn.list cellP c.encode = _ := cell_encode_split_assn cellP c
  have hdst_sp : Assn.free dst c.encode.length =
      (dst ↦ 0) * Assn.free (dst + 1) c.ports.length *
      (dst + (1 + c.ports.length) ↦ 0) *
        Assn.free (dst + (1 + c.ports.length) + 1) c.verts.length *
      (dst + (1 + c.ports.length + 1 + c.verts.length) ↦ 0) *
        Assn.free (dst + (1 + c.ports.length + 1 + c.verts.length) + 1) c.edges.length *
      (dst + (1 + c.ports.length + 1 + c.verts.length + 1 + c.edges.length) ↦ 0) := by
    have hsum : c.encode.length =
        1 + (c.ports.length + (1 + (c.verts.length + (1 + (c.edges.length + 1))))) := by wr_omega
    rw [hsum, l107_free_split dst 1, l107_free_split (dst + 1) c.ports.length,
      l107_free_split (dst + 1 + c.ports.length) 1,
      l107_free_split (dst + 1 + c.ports.length + 1) c.verts.length,
      l107_free_split (dst + 1 + c.ports.length + 1 + c.verts.length) 1,
      l107_free_split (dst + 1 + c.ports.length + 1 + c.verts.length + 1) c.edges.length]
    simp only [Assn.free, List.replicate_one, Assn.list_singleton, mul_assoc]
    have h1 : dst + 1 + c.ports.length = dst + (1 + c.ports.length) := by wr_omega
    have h2 : dst + (1 + c.ports.length) + 1 + c.verts.length =
        dst + (1 + c.ports.length + 1 + c.verts.length) := by wr_omega
    have h3 : dst + (1 + c.ports.length + 1 + c.verts.length) + 1 + c.edges.length =
        dst + (1 + c.ports.length + 1 + c.verts.length + 1 + c.edges.length) := by wr_omega
    rw [h1, h2, h3]
  sep_apply hsrc
  sep_apply hdst_sp
  sep_step
  sep_step
  sep_step from (c.ports, vInv)
  sep_step
  sep_step
  sep_step
  sep_step from (c.verts, vInv)
  sep_step
  sep_step
  sep_step
  sep_step from (c.edges, eInv)
  sep_step
  sep_step
  let c' : Cell := ⟨c.ports.map fun v => vInv.getD v 0,
    c.verts.map fun v => vInv.getD v 0,
    c.edges.map fun e => eInv.getD e 0, faceVal⟩
  have hdst_join := (cell_encode_split_assn dst c').symm
  simp only [c', List.length_map] at hdst_join
  sep_apply hsrc.symm
  sep_apply hdst_join
  sep_step

/-! ## 5. `l107PrepRefine` -/

@[expose] public section

/-- Scan surviving cells `0 .. nSurv - 1` and collect boundary 2-terminal `(face, u, v)` triples
into `(pFaces, pU, pV)`, returning `nBdry`. -/
wram_def l107PrepRefine (sphP, nCells, survKsP, isIntP, nSurv, otnP, vInvP, pFaces, pU, pV) {
  cnt := 0
  for j in 0 .. nSurv {
    ii := mem[isIntP + j]
    if ii == 0 {
      k := mem[survKsP + j]
      refS := mem[sphP + 4 + nCells + k]
      fA := mem[sphP + refS]
      fNew := mem[otnP + fA]
      mem[pFaces + cnt] := fNew
      cS := mem[sphP + 4 + k]
      u0 := mem[sphP + cS + 1]
      v0 := mem[sphP + cS + 2]
      u1 := mem[vInvP + u0]
      v1 := mem[vInvP + v0]
      mem[pU + cnt] := u1
      mem[pV + cnt] := v1
      cnt := cnt + 1
    }
  }
  return cnt
}

def l107PrepRefineCost (nSurv : ℕ) : ℕ := 160 * nSurv + 40

/-- Logical input for `l107PrepRefine` using plain lists (zero `BandSphere` unfolding). -/
structure L107PrepRefineInput where
  sphW : List ℕ
  nCells : ℕ
  survKs : List ℕ
  isIntW : List ℕ
  otn : List ℕ
  vInv : List ℕ
  facesOut : List ℕ
  uOut : List ℕ
  vOut : List ℕ

/-- Prefix-collection specification relating `(survKs, isIntW)` to `(facesOut, uOut, vOut)`. -/
def l107PrepRefineLists (sphW : List ℕ) (nCells : ℕ) (survKs isIntW otn vInv : List ℕ) :
    List ℕ × List ℕ × List ℕ :=
  let js := (List.range survKs.length).filter fun j => isIntW.getD j 0 == 0
  let faces := js.map fun j =>
    let k := survKs.getD j 0
    otn.getD (sphW.getD (sphW.getD (4 + nCells + k) 0) 0) 0
  let us := js.map fun j =>
    let k := survKs.getD j 0
    vInv.getD (sphW.getD (sphW.getD (4 + k) 0 + 1) 0) 0
  let vs := js.map fun j =>
    let k := survKs.getD j 0
    vInv.getD (sphW.getD (sphW.getD (4 + k) 0 + 2) 0) 0
  (faces, us, vs)

def l107PrepRefineSpec (w : ℕ) : Spec L107PrepRefineInput where
  pre := fun s args =>
    let nSurv := s.survKs.length
    let out := l107PrepRefineLists s.sphW s.nCells s.survKs s.isIntW s.otn s.vInv
    ⨆ (sphP : ℕ) (survKsP : ℕ) (isIntP : ℕ) (otnP : ℕ) (vInvP : ℕ)
      (pFaces : ℕ) (pU : ℕ) (pV : ℕ),
      ⌜args = [sphP, s.nCells, survKsP, isIntP, nSurv, otnP, vInvP, pFaces, pU, pV] ∧
        1 < 2 ^ w ∧ s.isIntW.length = nSurv ∧
        s.facesOut = out.1 ∧ s.uOut = out.2.1 ∧ s.vOut = out.2.2 ∧
        (∀ j < nSurv, s.isIntW.getD j 0 = 0 →
          let k := s.survKs.getD j 0
          4 + s.nCells + k < s.sphW.length ∧
          s.sphW.getD (4 + s.nCells + k) 0 < s.sphW.length ∧
          s.sphW.getD (s.sphW.getD (4 + s.nCells + k) 0) 0 < s.otn.length ∧
          4 + k < s.sphW.length ∧
          s.sphW.getD (4 + k) 0 + 2 < s.sphW.length ∧
          s.sphW.getD (s.sphW.getD (4 + k) 0 + 1) 0 < s.vInv.length ∧
          s.sphW.getD (s.sphW.getD (4 + k) 0 + 2) 0 < s.vInv.length) ∧
        sphP + s.sphW.length < 2 ^ w ∧ survKsP + nSurv < 2 ^ w ∧ isIntP + nSurv < 2 ^ w ∧
        otnP + s.otn.length < 2 ^ w ∧ vInvP + s.vInv.length < 2 ^ w ∧
        pFaces + nSurv < 2 ^ w ∧ pU + nSurv < 2 ^ w ∧ pV + nSurv < 2 ^ w⌝ *
      Assn.list sphP s.sphW * Assn.list survKsP s.survKs * Assn.list isIntP s.isIntW *
      Assn.list otnP s.otn * Assn.list vInvP s.vInv *
      Assn.free pFaces nSurv * Assn.free pU nSurv * Assn.free pV nSurv
  post := fun s args ret =>
    let nSurv := s.survKs.length
    ⨆ (sphP : ℕ) (survKsP : ℕ) (isIntP : ℕ) (otnP : ℕ) (vInvP : ℕ)
      (pFaces : ℕ) (pU : ℕ) (pV : ℕ),
      ⌜args = [sphP, s.nCells, survKsP, isIntP, nSurv, otnP, vInvP, pFaces, pU, pV] ∧
        ret = s.facesOut.length⌝ *
      Assn.list sphP s.sphW * Assn.list survKsP s.survKs * Assn.list isIntP s.isIntW *
      Assn.list otnP s.otn * Assn.list vInvP s.vInv *
      Assn.list pFaces s.facesOut * Assn.free (pFaces + s.facesOut.length) (nSurv - s.facesOut.length) *
      Assn.list pU s.uOut * Assn.free (pU + s.uOut.length) (nSurv - s.uOut.length) *
      Assn.list pV s.vOut * Assn.free (pV + s.vOut.length) (nSurv - s.vOut.length)

end

private lemma filter_range_succ (p : ℕ → Bool) (j : ℕ) :
    (List.range (j + 1)).filter p =
      (List.range j).filter p ++ if p j then [j] else [] := by
  rw [List.range_succ, List.filter_append]
  simp only [List.filter_cons, List.filter_nil]

public theorem l107PrepRefine_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l107PrepRefine) :
    Meets w p f ((l107PrepRefineSpec w).withCost fun s _ => l107PrepRefineCost s.survKs.length) := by
  sep_enter s with hw1 hisL hfEq huEq hvEq hdom hsphP hskP hisP hotnP hvP hpF hpU hpV
  rcases s with ⟨sphW, nCells, survKs, isIntW, otn, vInv, facesOut, uOut, vOut⟩
  dsimp only [l107PrepRefineCost, l107PrepRefineLists] at *
  let nSurv := survKs.length
  let pF := fun j => isIntW.getD j 0 == 0
  let fFace := fun j => otn.getD (sphW.getD (sphW.getD (4 + nCells + survKs.getD j 0) 0) 0) 0
  let fU := fun j => vInv.getD (sphW.getD (sphW.getD (4 + survKs.getD j 0) 0 + 1) 0) 0
  let fV := fun j => vInv.getD (sphW.getD (sphW.getD (4 + survKs.getD j 0) 0 + 2) 0) 0
  let jsOf := fun j => (List.range j).filter pF
  let D := List.replicate nSurv 0
  have hDlen : D.length = nSurv := List.length_replicate
  have hjs_le : ∀ j ≤ nSurv, (jsOf j).length ≤ j := fun j _ => by
    simpa [jsOf] using List.length_filter_le pF (List.range j)
  have hinitF : Assn.free pFaces nSurv = Assn.list pFaces ((jsOf 0).map fFace ++ D.drop 0) := by
    simp [Assn.free, jsOf, D]
  have hinitU : Assn.free pU nSurv = Assn.list pU ((jsOf 0).map fU ++ D.drop 0) := by
    simp [Assn.free, jsOf, D]
  have hinitV : Assn.free pV nSurv = Assn.list pV ((jsOf 0).map fV ++ D.drop 0) := by
    simp [Assn.free, jsOf, D]
  sep_apply hinitF; sep_apply hinitU; sep_apply hinitV
  sep_step
  sep_for (fun j (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[sphP, nCells, survKsP, isIntP, nSurv, otnP, vInvP, pFaces, pU, pV,
      (jsOf j).length, j, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1,
      st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.1,
      st.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2],
     j ≤ nSurv,
     145 * (nSurv - j) + 12,
     [Assn.list sphP sphW, Assn.list survKsP survKs, Assn.list isIntP isIntW,
      Assn.list otnP otn, Assn.list vInvP vInv,
      Assn.list pFaces ((jsOf j).map fFace ++ D.drop (jsOf j).length),
      Assn.list pU ((jsOf j).map fU ++ D.drop (jsOf j).length),
      Assn.list pV ((jsOf j).map fV ++ D.drop (jsOf j).length)]⟩) with st
  · have hj : j < nSurv := by wr_omega
    have hcnt_lt : (jsOf j).length < nSurv := Nat.lt_of_le_of_lt (hjs_le j (by wr_omega)) hj
    sep_step
    sep_step
    · have h0 : isIntW.getD j 0 = 0 := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
      have hpT : pF j = true := beq_iff_eq.mpr h0
      have hjs_succ : jsOf (j + 1) = jsOf j ++ [j] := by
        simp [jsOf, filter_range_succ, hpT]
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hdom j hj h0
      have hk_eq : survKs[j]'hj = survKs.getD j 0 := (List.getD_eq_getElem _ _ hj).symm
      have h1' : nCells + survKs[j]'hj + 4 < sphW.length := by wr_omega
      have hA1 : sphW[nCells + survKs[j]'hj + 4]'h1' = sphW.getD (4 + nCells + survKs.getD j 0) 0 := by
        rw [← List.getD_eq_getElem sphW 0 h1', hk_eq]; congr 1; wr_omega
      have h2' : sphW[nCells + survKs[j]'hj + 4]'h1' < sphW.length := hA1.symm ▸ h2
      have hA2 : sphW[sphW[nCells + survKs[j]'hj + 4]'h1']'h2' =
          sphW.getD (sphW.getD (4 + nCells + survKs.getD j 0) 0) 0 := by
        rw [← List.getD_eq_getElem sphW 0 h2', hA1]
      have h3' : sphW[sphW[nCells + survKs[j]'hj + 4]'h1']'h2' < otn.length := hA2.symm ▸ h3
      have h4' : survKs[j]'hj + 4 < sphW.length := by wr_omega
      have hB1 : sphW[survKs[j]'hj + 4]'h4' = sphW.getD (4 + survKs.getD j 0) 0 := by
        rw [← List.getD_eq_getElem sphW 0 h4', hk_eq]; congr 1; wr_omega
      have h5' : sphW[survKs[j]'hj + 4]'h4' + 2 < sphW.length := hB1.symm ▸ h5
      have hB2u : sphW[sphW[survKs[j]'hj + 4]'h4' + 1]'(by wr_omega) =
          sphW.getD (sphW.getD (4 + survKs.getD j 0) 0 + 1) 0 := by
        rw [← List.getD_eq_getElem sphW 0 (by wr_omega), hB1]
      have h6' : sphW[sphW[survKs[j]'hj + 4]'h4' + 1]'(by wr_omega) < vInv.length := hB2u.symm ▸ h6
      have hB2v : sphW[sphW[survKs[j]'hj + 4]'h4' + 2]'h5' =
          sphW.getD (sphW.getD (4 + survKs.getD j 0) 0 + 2) 0 := by
        rw [← List.getD_eq_getElem sphW 0 h5', hB1]
      have h7' : sphW[sphW[survKs[j]'hj + 4]'h4' + 2]'h5' < vInv.length := hB2v.symm ▸ h7
      have hfF : otn[sphW[sphW[nCells + survKs[j]'hj + 4]'h1']'h2']'h3' = fFace j := by
        dsimp only [fFace]; rw [← List.getD_eq_getElem otn 0 h3', hA2]
      have hfU : vInv[sphW[sphW[survKs[j]'hj + 4]'h4' + 1]'(by wr_omega)]'h6' = fU j := by
        dsimp only [fU]; rw [← List.getD_eq_getElem vInv 0 h6', hB2u]
      have hfV : vInv[sphW[sphW[survKs[j]'hj + 4]'h4' + 2]'h5']'h7' = fV j := by
        dsimp only [fV]; rw [← List.getD_eq_getElem vInv 0 h7', hB2v]
      have hsetF : ((jsOf j).map fFace ++ D.drop (jsOf j).length).set (jsOf j).length (fFace j) =
          (jsOf (j + 1)).map fFace ++ D.drop (jsOf (j + 1)).length := by
        rw [list_set_pref_at_ea (List.length_map _) (by rw [hDlen]; exact hcnt_lt),
          hjs_succ, List.map_append, List.map_singleton, List.length_append, List.length_singleton]
      have hsetU : ((jsOf j).map fU ++ D.drop (jsOf j).length).set (jsOf j).length (fU j) =
          (jsOf (j + 1)).map fU ++ D.drop (jsOf (j + 1)).length := by
        rw [list_set_pref_at_ea (List.length_map _) (by rw [hDlen]; exact hcnt_lt),
          hjs_succ, List.map_append, List.map_singleton, List.length_append, List.length_singleton]
      have hsetV : ((jsOf j).map fV ++ D.drop (jsOf j).length).set (jsOf j).length (fV j) =
          (jsOf (j + 1)).map fV ++ D.drop (jsOf (j + 1)).length := by
        rw [list_set_pref_at_ea (List.length_map _) (by rw [hDlen]; exact hcnt_lt),
          hjs_succ, List.map_append, List.map_singleton, List.length_append, List.length_singleton]
      sep_step
      sep_step; (try subst refS)
      sep_step; (try subst fA)
      sep_step; (try subst fNew)
      sep_step; rw [hfF, hsetF]
      sep_step; (try subst cS)
      sep_step; (try subst u0)
      sep_step; (try subst v0)
      sep_step; (try subst u1)
      sep_step; (try subst v1)
      sep_step; rw [hfU, hsetU]
      sep_step; rw [hfV, hsetV]
      sep_step
    · have hne0 : isIntW.getD j 0 ≠ 0 := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
      have hpF_f : pF j = false := beq_eq_false_iff_ne.mpr hne0
      have hjs_succ : jsOf (j + 1) = jsOf j := by simp [jsOf, filter_range_succ, hpF_f]
      rw [← hjs_succ]; sep_step
  · have hF_eq : (jsOf nSurv).map fFace = facesOut := by rw [hfEq]
    have hU_eq : (jsOf nSurv).map fU = uOut := by rw [huEq]
    have hV_eq : (jsOf nSurv).map fV = vOut := by rw [hvEq]
    have hFsplit : Assn.list pFaces ((jsOf nSurv).map fFace ++ D.drop (jsOf nSurv).length) =
        Assn.list pFaces facesOut * Assn.free (pFaces + facesOut.length) (nSurv - facesOut.length) := by
      rw [Assn.list_append, hF_eq]
      simp only [D, List.drop_replicate, Assn.free, ← hF_eq, List.length_map]
    have hUsplit : Assn.list pU ((jsOf nSurv).map fU ++ D.drop (jsOf nSurv).length) =
        Assn.list pU uOut * Assn.free (pU + uOut.length) (nSurv - uOut.length) := by
      rw [Assn.list_append, hU_eq]
      simp only [D, List.drop_replicate, Assn.free, ← hU_eq, List.length_map]
    have hVsplit : Assn.list pV ((jsOf nSurv).map fV ++ D.drop (jsOf nSurv).length) =
        Assn.list pV vOut * Assn.free (pV + vOut.length) (nSurv - vOut.length) := by
      rw [Assn.list_append, hV_eq]
      simp only [D, List.drop_replicate, Assn.free, ← hV_eq, List.length_map]
    have hret : (jsOf nSurv).length = facesOut.length := by rw [← hF_eq, List.length_map]
    sep_apply hFsplit; sep_apply hUsplit; sep_apply hVsplit
    sep_step

end MinorDecomp
