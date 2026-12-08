module

public import MinorDecomp.Wall.Lemma131MapTables
public import WordRAM.Sep.Spec
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Unpacking and Relabeling Disk Renditions for Lemma 13.1

Implements and verifies linear-time Word-RAM procedures that unpack `R_ind.encode` (from Claim
13.A's live `flatTestCore` slot) and relabel its flag labels, cell terminals, and cell vertex lists
via `origV = inducedOrigV G_del M_comp` into flat mutable arrays matching
`R0 = relabelRendToCompass origV R_ind`:

1. `unpackMapTables`: copies `t0, t1, t2`, decodes and relabels `lab` (`labCode (some u) = u + 1 ↦ origV[u]`),
   and populates the `isNode` indicator array on `0 .. G.n - 1` in `O(R_ind.map.F + 1)`.
2. `copyRelabelSlice` & `copyMarkCellEdges`: single-loop slice helpers for cell ports/verts and edges.
3. `unpackCells`: scans `R_ind.cells.flatMap Cell.encode` into CSR arrays `(cPOff, cPorts)`,
   `(cVOff, cVerts)`, `(cEOff, cEdges)`, face array `cFace`, and `edgeToCell` in `O(R_ind.encode.length + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp.Wall

private lemma list_set_pref {D pref : List ℕ} {v : ℕ} (hlt : pref.length < D.length) :
    (pref ++ D.drop pref.length).set pref.length v =
      (pref ++ [v]) ++ D.drop (pref.length + 1) := by
  rw [List.set_append, ite_eq_right (by wr_omega), Nat.sub_self, List.append_assoc, List.singleton_append]
  congr 1
  rw [← List.cons_getElem_drop_succ (h := hlt), List.set_cons_zero]

private lemma list_set_pref_at {D pref : List ℕ} {i v : ℕ}
    (hi : pref.length = i) (hlt : i < D.length) :
    (pref ++ D.drop i).set i v = (pref ++ [v]) ++ D.drop (i + 1) := by
  subst hi; exact list_set_pref hlt

/-- Default empty cell for out-of-bounds `List.getD`. -/
def emptyCell : Cell := ⟨[], [], [], 0⟩

/-! ## 1. Pure Indexing Lemmas on `Rendition.encode` and `NodeMap.encode` -/

lemma rendition_encode_map_getElem (R : Rendition) :
    let enc := R.encode
    let F := R.map.F
    enc.length = 1 + 4 * F + 2 + (R.cells.flatMap Cell.encode).length + 1 ∧
    enc[0]'(by rw [rendition_encode_length]; wr_omega) = F ∧
    (∀ z : Fin F,
      enc[1 + z.1]'(by rw [rendition_encode_length]; wr_omega) = (R.map.t0 z).1 ∧
      enc[1 + F + z.1]'(by rw [rendition_encode_length]; wr_omega) = (R.map.t1 z).1 ∧
      enc[1 + 2 * F + z.1]'(by rw [rendition_encode_length]; wr_omega) = (R.map.t2 z).1 ∧
      enc[1 + 3 * F + z.1]'(by rw [rendition_encode_length]; wr_omega) = labCode (R.map.lab z)) ∧
    enc[1 + 4 * F]'(by rw [rendition_encode_length]; wr_omega) = R.outer ∧
    enc[1 + 4 * F + 1]'(by rw [rendition_encode_length]; wr_omega) = R.cells.length ∧
    enc[1 + 4 * F + 2 + (R.cells.flatMap Cell.encode).length]'(by rw [rendition_encode_length]; wr_omega) =
      R.center := by
  intro enc F
  have hlen : enc.length = 1 + 4 * F + 2 + (R.cells.flatMap Cell.encode).length + 1 :=
    rendition_encode_length R
  have henc_def : enc =
      [F] ++ (List.ofFn fun x => (R.map.t0 x : ℕ)) ++ (List.ofFn fun x => (R.map.t1 x : ℕ)) ++
      (List.ofFn fun x => (R.map.t2 x : ℕ)) ++ (List.ofFn fun x => labCode (R.map.lab x)) ++
      [R.outer, R.cells.length] ++ R.cells.flatMap Cell.encode ++ [R.center] := by
    simp only [enc, Rendition.encode, NodeMap.encode, Map.encode, List.cons_append, List.nil_append,
      List.append_assoc, F]
  have l0 : ([F] : List ℕ).length = 1 := rfl
  have lt0 : (List.ofFn fun x : Fin F => (R.map.t0 x : ℕ)).length = F := List.length_ofFn
  have lt1 : (List.ofFn fun x : Fin F => (R.map.t1 x : ℕ)).length = F := List.length_ofFn
  have lt2 : (List.ofFn fun x : Fin F => (R.map.t2 x : ℕ)).length = F := List.length_ofFn
  have lla : (List.ofFn fun x : Fin F => labCode (R.map.lab x)).length = F := List.length_ofFn
  refine ⟨hlen, ?_, fun z => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [enc, Rendition.encode, NodeMap.encode, Map.encode, F]
  · simp only [henc_def, List.append_assoc]
    rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp [lt0]; exact z.2)]
    simp [F]
  · simp only [henc_def, List.append_assoc]
    rw [List.getElem_append_right (by simp; wr_omega),
        List.getElem_append_right (by simp [lt0]; wr_omega),
        List.getElem_append_left (by simp [lt1]; wr_omega)]
    simp [show 1 + F + z.1 - 1 - R.map.F = z.1 by dsimp only [F]; wr_omega]
  · simp only [henc_def, List.append_assoc]
    rw [List.getElem_append_right (by simp; wr_omega),
        List.getElem_append_right (by simp [lt0]; wr_omega),
        List.getElem_append_right (by simp [lt1]; wr_omega),
        List.getElem_append_left (by simp [lt2]; wr_omega)]
    simp [show 1 + 2 * F + z.1 - 1 - R.map.F - R.map.F = z.1 by dsimp only [F]; wr_omega]
  · simp only [henc_def, List.append_assoc]
    rw [List.getElem_append_right (by simp; wr_omega),
        List.getElem_append_right (by simp [lt0]; wr_omega),
        List.getElem_append_right (by simp [lt1]; wr_omega),
        List.getElem_append_right (by simp [lt2]; wr_omega),
        List.getElem_append_left (by simp [lla]; wr_omega)]
    simp [show 1 + 3 * F + z.1 - 1 - R.map.F - R.map.F - R.map.F = z.1 by dsimp only [F]; wr_omega]
  · simp only [enc, Rendition.encode, List.append_assoc]
    rw [List.getElem_append_right (by rw [nodeMap_encode_length])]
    simp [nodeMap_encode_length, F]
  · simp only [enc, Rendition.encode, List.append_assoc]
    rw [List.getElem_append_right (by rw [nodeMap_encode_length]; dsimp only [F]; wr_omega)]
    simp [nodeMap_encode_length, F]
  · simp only [enc, Rendition.encode]
    rw [List.getElem_append_right (by simp [nodeMap_encode_length, F]; wr_omega)]
    simp [nodeMap_encode_length, F]

/-! ## 2. `unpackMapTables`: Copy `t0, t1, t2`, Relabel `lab`, Mark `isNode` -/

/-- Prefix of `isNode` table after processing the first `k` flags of `M`. -/
def isNodeTablePrefix (M : NodeMap) (nG : ℕ) : ℕ → List ℕ
  | 0 => List.replicate nG 0
  | k + 1 =>
    let prev := isNodeTablePrefix M nG k
    if hk : k < M.F then prev.set ((M.lab ⟨k, hk⟩).getD 0) 1 else prev

lemma isNodeTablePrefix_length (M : NodeMap) (nG k : ℕ) :
    (isNodeTablePrefix M nG k).length = nG := by
  induction k with
  | zero => simp [isNodeTablePrefix]
  | succ k ih =>
    simp only [isNodeTablePrefix]
    split_ifs <;> simp [ih]

/-- Exact characterization of `isNodeTablePrefix M nG M.F`: nonzero at `v < nG` iff `M.IsNode v`. -/
lemma isNodeTablePrefix_spec (M : NodeMap) (nG : ℕ)
    (hall : ∀ z : Fin M.F, ∃ v < nG, M.lab z = some v) :
    ∀ k ≤ M.F, ∀ v < nG,
      (isNodeTablePrefix M nG k).getD v 0 ≠ 0 ↔ ∃ z : Fin M.F, z.1 < k ∧ M.lab z = some v := by
  intro k
  induction k with
  | zero =>
    intro _ v hv
    simp only [isNodeTablePrefix]
    rw [List.getD_eq_getElem _ _ (by simp [hv])]
    simp
  | succ k ih =>
    intro hk v hv
    have hkF : k < M.F := by wr_omega
    obtain ⟨vk, hvk_lt, hvk_eq⟩ := hall ⟨k, hkF⟩
    have hlen_k : (isNodeTablePrefix M nG k).length = nG := isNodeTablePrefix_length M nG k
    have hstep : isNodeTablePrefix M nG (k + 1) = (isNodeTablePrefix M nG k).set vk 1 := by
      simp only [isNodeTablePrefix, dif_pos hkF, hvk_eq, Option.getD_some]
    rw [hstep]
    by_cases heq : vk = v
    · subst heq
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen_k]; exact hv),
          List.getElem_set_self (by rw [List.length_set, hlen_k]; exact hv)]
      exact ⟨fun _ => ⟨⟨k, hkF⟩, Nat.lt_succ_self k, hvk_eq⟩, fun _ => Nat.one_ne_zero⟩
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen_k]; exact hv),
          List.getElem_set_ne heq (by rw [List.length_set, hlen_k]; exact hv),
          ← List.getD_eq_getElem _ _ (by rw [hlen_k]; exact hv),
          ih (by wr_omega) v hv]
      constructor
      · rintro ⟨z, hz, hl⟩; exact ⟨z, by wr_omega, hl⟩
      · rintro ⟨z, hz, hl⟩
        by_cases hzk : z.1 = k
        · have hz_eq : z = ⟨k, hkF⟩ := Fin.ext hzk
          rw [hz_eq, hvk_eq] at hl
          exact absurd (Option.some.inj hl) heq
        · exact ⟨z, by wr_omega, hl⟩

/-- Word-RAM procedure `unpackMapTables`: copies `t0, t1, t2` from `R_ind.encode` into flat arrays
of capacity `capF`, decodes and relabels `lab` via `origV`, marks `isNode[v] := 1`, and returns `F0`. -/
wram_def unpackMapTables (rPtr, ovPtr, t0Ptr, t1Ptr, t2Ptr, labPtr, isNodePtr) {
  f0 := mem[rPtr + 0]
  off1 := 1 + f0
  off2 := off1 + f0
  off3 := off2 + f0
  for z in 0 .. f0 {
    a0 := mem[rPtr + 1 + z]
    mem[t0Ptr + z] := a0
    a1 := mem[rPtr + off1 + z]
    mem[t1Ptr + z] := a1
    a2 := mem[rPtr + off2 + z]
    mem[t2Ptr + z] := a2
    code := mem[rPtr + off3 + z]
    u := code - 1
    v := mem[ovPtr + u]
    mem[labPtr + z] := v
    mem[isNodePtr + v] := 1
  }
  return f0
}

/-- Specification of `unpackMapTables`. -/
def unpackMapTablesSpec (w : ℕ) : Spec (Rendition × List ℕ × ℕ × ℕ) where
  pre := fun (R_ind, origV, capF, nG) args =>
    ⨆ (pR : ℕ) (pOV : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pIsN : ℕ),
      ⌜args = [pR, pOV, pT0, pT1, pT2, pLab, pIsN] ∧
        R_ind.map.F ≤ capF ∧
        (∀ z : Fin R_ind.map.F, ∃ u < origV.length, R_ind.map.lab z = some u) ∧
        (∀ u < origV.length, origV.getD u 0 < nG) ∧
        pR + R_ind.encode.length < 2 ^ w ∧
        pOV + origV.length < 2 ^ w ∧
        pT0 + capF < 2 ^ w ∧ pT1 + capF < 2 ^ w ∧ pT2 + capF < 2 ^ w ∧ pLab + capF < 2 ^ w ∧
        pIsN + nG < 2 ^ w⌝ *
      Assn.list pR R_ind.encode * Assn.list pOV origV *
      Assn.free pT0 capF * Assn.free pT1 capF * Assn.free pT2 capF * Assn.free pLab capF *
      Assn.free pIsN nG
  post := fun (R_ind, origV, capF, nG) args ret =>
    let R0 := relabelRendToCompass origV R_ind
    ⨆ (pR : ℕ) (pOV : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pIsN : ℕ),
      ⌜args = [pR, pOV, pT0, pT1, pT2, pLab, pIsN] ∧ ret = R_ind.map.F⌝ *
      Assn.list pR R_ind.encode * Assn.list pOV origV *
      Assn.list pT0 (mapT0Table R0.map.toMap) * Assn.free (pT0 + R0.map.F) (capF - R0.map.F) *
      Assn.list pT1 (mapT1Table R0.map.toMap) * Assn.free (pT1 + R0.map.F) (capF - R0.map.F) *
      Assn.list pT2 (mapT2Table R0.map.toMap) * Assn.free (pT2 + R0.map.F) (capF - R0.map.F) *
      Assn.list pLab (nodeMapLabTable R0.map) * Assn.free (pLab + R0.map.F) (capF - R0.map.F) *
      Assn.list pIsN (isNodeTablePrefix R0.map nG R0.map.F)

/-- Explicit linear step bound for `unpackMapTables`. -/
def unpackMapTablesCost (F : ℕ) : ℕ := 130 * F + 60

theorem unpackMapTables_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some unpackMapTables) :
    Meets w p f ((unpackMapTablesSpec w).withCost fun x _ => unpackMapTablesCost x.1.map.F) := by
  sep_enter ⟨R_ind, origV, capF, nG⟩ with hFcap hlabSome hovLt hpR hpOV hpT0 hpT1 hpT2 hpLab hpIsN
  dsimp only [unpackMapTablesCost]
  let F0 := R_ind.map.F
  have hF0_def : F0 = R_ind.map.F := rfl
  let R0 := relabelRendToCompass origV R_ind
  let D := List.replicate capF 0
  have hDlen : D.length = capF := List.length_replicate
  obtain ⟨hRlen, hF0_get, hmap_get, _, _, _⟩ := rendition_encode_map_getElem R_ind
  have hT0_l : (mapT0Table R0.map.toMap).length = F0 := mapT0Table_length _
  have hT1_l : (mapT1Table R0.map.toMap).length = F0 := mapT1Table_length _
  have hT2_l : (mapT2Table R0.map.toMap).length = F0 := mapT2Table_length _
  have hLab_l : (nodeMapLabTable R0.map).length = F0 := nodeMapLabTable_length _
  let prefT0 (k : ℕ) := (mapT0Table R0.map.toMap).take k ++ D.drop k
  let prefT1 (k : ℕ) := (mapT1Table R0.map.toMap).take k ++ D.drop k
  let prefT2 (k : ℕ) := (mapT2Table R0.map.toMap).take k ++ D.drop k
  let prefLab (k : ℕ) := (nodeMapLabTable R0.map).take k ++ D.drop k
  have hfT0 : Assn.free pT0 capF = Assn.list pT0 (prefT0 0) := by simp [Assn.free, prefT0, D]
  have hfT1 : Assn.free pT1 capF = Assn.list pT1 (prefT1 0) := by simp [Assn.free, prefT1, D]
  have hfT2 : Assn.free pT2 capF = Assn.list pT2 (prefT2 0) := by simp [Assn.free, prefT2, D]
  have hfLab : Assn.free pLab capF = Assn.list pLab (prefLab 0) := by simp [Assn.free, prefLab, D]
  have hfIsN : Assn.free pIsN nG = Assn.list pIsN (isNodeTablePrefix R0.map nG 0) := rfl
  sep_apply hfT0; sep_apply hfT1; sep_apply hfT2; sep_apply hfLab; sep_apply hfIsN
  sep_step; try subst f0; rw [hF0_get]
  sep_step; try subst off1
  sep_step; try subst off2
  sep_step; try subst off3
  sep_for (fun z (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pR, pOV, pT0, pT1, pT2, pLab, pIsN, F0, 1 + F0, 1 + F0 + F0, 1 + F0 + F0 + F0, z,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
     z ≤ F0,
     110 * (F0 - z) + 15,
     [Assn.list pR R_ind.encode, Assn.list pOV origV,
      Assn.list pT0 (prefT0 z), Assn.list pT1 (prefT1 z), Assn.list pT2 (prefT2 z),
      Assn.list pLab (prefLab z), Assn.list pIsN (isNodeTablePrefix R0.map nG z)]⟩) with st
  · have hz : z < F0 := by wr_omega
    obtain ⟨ht0_g, ht1_g, ht2_g, hlc_g⟩ := hmap_get ⟨z, hz⟩
    obtain ⟨uz, huz_lt, huz_eq⟩ := hlabSome ⟨z, hz⟩
    have hvz_lt : origV.getD uz 0 < nG := hovLt uz huz_lt
    have hpt0_l : (prefT0 z).length = capF := by simp [prefT0, hT0_l, hDlen]; wr_omega
    have hpt1_l : (prefT1 z).length = capF := by simp [prefT1, hT1_l, hDlen]; wr_omega
    have hpt2_l : (prefT2 z).length = capF := by simp [prefT2, hT2_l, hDlen]; wr_omega
    have hplab_l : (prefLab z).length = capF := by simp [prefLab, hLab_l, hDlen]; wr_omega
    have hisn_l : (isNodeTablePrefix R0.map nG z).length = nG := isNodeTablePrefix_length R0.map nG z
    have hR0_t0 : (mapT0Table R0.map.toMap)[z]'(by rw [hT0_l]; exact hz) = (R_ind.map.t0 ⟨z, hz⟩).1 := by
      simp [R0, relabelRendToCompass, NodeMap.relabelNodes, mapT0Table]
    have hR0_t1 : (mapT1Table R0.map.toMap)[z]'(by rw [hT1_l]; exact hz) = (R_ind.map.t1 ⟨z, hz⟩).1 := by
      simp [R0, relabelRendToCompass, NodeMap.relabelNodes, mapT1Table]
    have hR0_t2 : (mapT2Table R0.map.toMap)[z]'(by rw [hT2_l]; exact hz) = (R_ind.map.t2 ⟨z, hz⟩).1 := by
      simp [R0, relabelRendToCompass, NodeMap.relabelNodes, mapT2Table]
    have hR0_lab_opt : R0.map.lab ⟨z, hz⟩ = some (origV.getD uz 0) := by
      change (R_ind.map.lab ⟨z, hz⟩).map (fun k => origV.getD k 0) = _
      rw [huz_eq]; rfl
    have hR0_lab : (nodeMapLabTable R0.map)[z]'(by rw [hLab_l]; exact hz) = origV.getD uz 0 := by
      simp [nodeMapLabTable, hR0_lab_opt]
    have hsetT0 : (prefT0 z).set z (R_ind.map.t0 ⟨z, hz⟩).1 = prefT0 (z + 1) := by
      have h1 := list_set_pref_at (D := D) (pref := (mapT0Table R0.map.toMap).take z) (i := z)
        (v := (R_ind.map.t0 ⟨z, hz⟩).1) (by simp [hT0_l]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [h1]; congr 1; rw [← hR0_t0, List.take_succ_eq_append_getElem]
    have hsetT1 : (prefT1 z).set z (R_ind.map.t1 ⟨z, hz⟩).1 = prefT1 (z + 1) := by
      have h1 := list_set_pref_at (D := D) (pref := (mapT1Table R0.map.toMap).take z) (i := z)
        (v := (R_ind.map.t1 ⟨z, hz⟩).1) (by simp [hT1_l]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [h1]; congr 1; rw [← hR0_t1, List.take_succ_eq_append_getElem]
    have hsetT2 : (prefT2 z).set z (R_ind.map.t2 ⟨z, hz⟩).1 = prefT2 (z + 1) := by
      have h1 := list_set_pref_at (D := D) (pref := (mapT2Table R0.map.toMap).take z) (i := z)
        (v := (R_ind.map.t2 ⟨z, hz⟩).1) (by simp [hT2_l]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [h1]; congr 1; rw [← hR0_t2, List.take_succ_eq_append_getElem]
    have hsetLab : (prefLab z).set z (origV.getD uz 0) = prefLab (z + 1) := by
      have h1 := list_set_pref_at (D := D) (pref := (nodeMapLabTable R0.map).take z) (i := z)
        (v := origV.getD uz 0) (by simp [hLab_l]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [h1]; congr 1; rw [← hR0_lab, List.take_succ_eq_append_getElem]
    have hsetIsN : (isNodeTablePrefix R0.map nG z).set (origV.getD uz 0) 1 =
        isNodeTablePrefix R0.map nG (z + 1) := by
      have hz' : z < R0.map.F := hz
      simp only [isNodeTablePrefix, dite_eq_left hz', hR0_lab_opt, Option.getD_some]
    have he1 : R_ind.encode[z + 1]'(by wr_omega) = (R_ind.map.t0 ⟨z, hz⟩).1 := by
      convert ht0_g using 2; dsimp only; wr_omega
    have he2 : R_ind.encode[F0 + z + 1]'(by wr_omega) = (R_ind.map.t1 ⟨z, hz⟩).1 := by
      convert ht1_g using 2; dsimp only; wr_omega
    have he3 : R_ind.encode[F0 + F0 + z + 1]'(by wr_omega) = (R_ind.map.t2 ⟨z, hz⟩).1 := by
      convert ht2_g using 2; dsimp only; wr_omega
    have he4 : R_ind.encode[F0 + F0 + F0 + z + 1]'(by wr_omega) = uz + 1 := by
      have : R_ind.encode[F0 + F0 + F0 + z + 1]'(by wr_omega) = R_ind.encode[1 + 3 * F0 + z]'(by wr_omega) := by
        congr 1; wr_omega
      rw [this, hlc_g, huz_eq]; rfl
    have hov_g : origV[uz]'huz_lt = origV.getD uz 0 := (List.getD_eq_getElem _ _ huz_lt).symm
    sep_step; subst a0; rw [he1]
    sep_step; rw [hsetT0]
    sep_step; subst a1; rw [he2]
    sep_step; rw [hsetT1]
    sep_step; subst a2; rw [he3]
    sep_step; rw [hsetT2]
    sep_step; subst code; rw [he4]
    sep_step -- u := code - 1
    sep_step; rw [hov_g]
    sep_step; rw [hsetLab]
    sep_step
  · have hsp0 : Assn.list pT0 (prefT0 F0) =
        Assn.list pT0 (mapT0Table R0.map.toMap) * Assn.free (pT0 + R0.map.F) (capF - R0.map.F) := by
      simp only [prefT0, List.take_of_length_le hT0_l.le]
      rw [Assn.list_append, hT0_l, List.drop_replicate]; rfl
    have hsp1 : Assn.list pT1 (prefT1 F0) =
        Assn.list pT1 (mapT1Table R0.map.toMap) * Assn.free (pT1 + R0.map.F) (capF - R0.map.F) := by
      simp only [prefT1, List.take_of_length_le hT1_l.le]
      rw [Assn.list_append, hT1_l, List.drop_replicate]; rfl
    have hsp2 : Assn.list pT2 (prefT2 F0) =
        Assn.list pT2 (mapT2Table R0.map.toMap) * Assn.free (pT2 + R0.map.F) (capF - R0.map.F) := by
      simp only [prefT2, List.take_of_length_le hT2_l.le]
      rw [Assn.list_append, hT2_l, List.drop_replicate]; rfl
    have hspL : Assn.list pLab (prefLab F0) =
        Assn.list pLab (nodeMapLabTable R0.map) * Assn.free (pLab + R0.map.F) (capF - R0.map.F) := by
      simp only [prefLab, List.take_of_length_le hLab_l.le]
      rw [Assn.list_append, hLab_l, List.drop_replicate]; rfl
    sep_apply hsp0; sep_apply hsp1; sep_apply hsp2; sep_apply hspL
    sep_step -- return f0

/-! ## 3. Single-Loop Slice Helpers for Cell Unpacking -/

/-- Copy `len` words starting at `src + srcOff`, relabeling each `u ↦ origV[u]`, into `dst + dstOff`. -/
wram_def copyRelabelSlice (src, srcOff, len, ovPtr, dst, dstOff) {
  for t in 0 .. len {
    u := mem[src + srcOff + t]
    v := mem[ovPtr + u]
    mem[dst + dstOff + t] := v
  }
  return 0
}

/-- Specification of `copyRelabelSlice`. -/
def copyRelabelSliceSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (S, srcOff, len, origV, dst, dstOff) args =>
    ⨆ (pS : ℕ) (pOV : ℕ) (pD : ℕ),
      ⌜args = [pS, srcOff, len, pOV, pD, dstOff] ∧
        srcOff + len ≤ S.length ∧
        dstOff + len ≤ dst.length ∧
        (∀ t < len, S.getD (srcOff + t) 0 < origV.length) ∧
        pS + S.length < 2 ^ w ∧
        pOV + origV.length < 2 ^ w ∧
        pD + dst.length < 2 ^ w⌝ *
      Assn.list pS S * Assn.list pOV origV * Assn.list pD dst
  post := fun (S, srcOff, len, origV, dst, dstOff) args ret =>
    let rel := ((S.drop srcOff).take len).map fun u => origV.getD u 0
    ⨆ (pS : ℕ) (pOV : ℕ) (pD : ℕ),
      ⌜args = [pS, srcOff, len, pOV, pD, dstOff] ∧ ret = 0⌝ *
      Assn.list pS S * Assn.list pOV origV *
      Assn.list pD (dst.take dstOff ++ rel ++ dst.drop (dstOff + len))

def copyRelabelSliceCost (len : ℕ) : ℕ := 50 * len + 30

theorem copyRelabelSlice_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some copyRelabelSlice) :
    Meets w p f ((copyRelabelSliceSpec w).withCost fun x _ => copyRelabelSliceCost x.2.2.1) := by
  sep_enter ⟨S, srcOff, len, origV, dst, dstOff⟩ with hsle hdle hult hpS hpOV hpD
  dsimp only [copyRelabelSliceCost]
  let rel (k : ℕ) := ((S.drop srcOff).take k).map fun u => origV.getD u 0
  have hrel_l : ∀ k ≤ len, (rel k).length = k := fun k hk => by simp [rel]; wr_omega
  have hinit : dst = dst.take dstOff ++ rel 0 ++ dst.drop (dstOff + 0) := by
    simp [rel, List.take_append_drop]
  have hinitA : Assn.list pD dst = Assn.list pD (dst.take dstOff ++ rel 0 ++ dst.drop (dstOff + 0)) :=
    congrArg (Assn.list pD) hinit
  sep_apply hinitA
  sep_for (fun t (st : ℕ × ℕ) =>
    ⟨[pS, srcOff, len, pOV, pD, dstOff, t, st.1, st.2],
     t ≤ len,
     35 * (len - t) + 12,
     [Assn.list pS S, Assn.list pOV origV,
      Assn.list pD (dst.take dstOff ++ rel t ++ dst.drop (dstOff + t))]⟩) with st
  · have ht : t < len := by wr_omega
    have hu_lt : S.getD (srcOff + t) 0 < origV.length := hult t ht
    have hcur_l : (dst.take dstOff ++ rel t ++ dst.drop (dstOff + t)).length = dst.length := by
      simp [hrel_l t (by wr_omega)]; wr_omega
    have hS_g : S[srcOff + t]'(by wr_omega) = S.getD (srcOff + t) 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hOV_g : origV[S.getD (srcOff + t) 0]'hu_lt = origV.getD (S.getD (srcOff + t) 0) 0 :=
      (List.getD_eq_getElem _ _ hu_lt).symm
    have hset : (dst.take dstOff ++ rel t ++ dst.drop (dstOff + t)).set (dstOff + t)
        (origV.getD (S.getD (srcOff + t) 0) 0) =
        dst.take dstOff ++ rel (t + 1) ++ dst.drop (dstOff + (t + 1)) := by
      have hpl : (dst.take dstOff ++ rel t).length = dstOff + t := by
        simp [hrel_l t (by wr_omega)]; wr_omega
      have h1 := list_set_pref_at (D := dst) (pref := dst.take dstOff ++ rel t)
        (v := origV.getD (S.getD (srcOff + t) 0) 0) hpl (by wr_omega)
      rw [show dstOff + (t + 1) = dstOff + t + 1 by wr_omega, h1]
      congr 1; rw [List.append_assoc]; congr 1
      simp only [rel, ← List.map_singleton]
      rw [List.take_succ_eq_append_getElem (by simp; wr_omega)]
      simp [List.getElem_drop, hS_g]
    sep_step; subst u; rw [hS_g]
    sep_step; subst v; rw [hOV_g]
    sep_step
  · sep_step -- return 0

/-- Pure fold representing `edgeToCell` updates for a single cell's edge list. -/
def markEdgesFold (eToC es : List ℕ) (cellIdx : ℕ) : ℕ → List ℕ
  | 0 => eToC
  | k + 1 => (markEdgesFold eToC es cellIdx k).set (es.getD k 0) cellIdx

lemma markEdgesFold_length (eToC es : List ℕ) (cellIdx k : ℕ) :
    (markEdgesFold eToC es cellIdx k).length = eToC.length := by
  induction k with
  | zero => rfl
  | succ k ih => simp [markEdgesFold, ih]

/-- Copy `len` edge indices from `src + srcOff` into `dst + dstOff` and set `eToC[e] := cellIdx`. -/
wram_def copyMarkCellEdges (src, srcOff, len, cellIdx, dst, dstOff, eToC) {
  for t in 0 .. len {
    e := mem[src + srcOff + t]
    mem[dst + dstOff + t] := e
    mem[eToC + e] := cellIdx
  }
  return 0
}

/-- Specification of `copyMarkCellEdges`. -/
def copyMarkCellEdgesSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ × List ℕ) where
  pre := fun (S, srcOff, len, cellIdx, dst, dstOff, eToC) args =>
    ⨆ (pS : ℕ) (pD : ℕ) (pEC : ℕ),
      ⌜args = [pS, srcOff, len, cellIdx, pD, dstOff, pEC] ∧
        srcOff + len ≤ S.length ∧
        dstOff + len ≤ dst.length ∧
        cellIdx < 2 ^ w ∧
        (∀ t < len, S.getD (srcOff + t) 0 < eToC.length) ∧
        pS + S.length < 2 ^ w ∧
        pD + dst.length < 2 ^ w ∧
        pEC + eToC.length < 2 ^ w⌝ *
      Assn.list pS S * Assn.list pD dst * Assn.list pEC eToC
  post := fun (S, srcOff, len, cellIdx, dst, dstOff, eToC) args ret =>
    let slice := (S.drop srcOff).take len
    ⨆ (pS : ℕ) (pD : ℕ) (pEC : ℕ),
      ⌜args = [pS, srcOff, len, cellIdx, pD, dstOff, pEC] ∧ ret = 0⌝ *
      Assn.list pS S *
      Assn.list pD (dst.take dstOff ++ slice ++ dst.drop (dstOff + len)) *
      Assn.list pEC (markEdgesFold eToC slice cellIdx len)

def copyMarkCellEdgesCost (len : ℕ) : ℕ := 50 * len + 30

theorem copyMarkCellEdges_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some copyMarkCellEdges) :
    Meets w p f ((copyMarkCellEdgesSpec w).withCost fun x _ => copyMarkCellEdgesCost x.2.2.1) := by
  sep_enter ⟨S, srcOff, len, cellIdx, dst, dstOff, eToC⟩ with hsle hdle hcw helt hpS hpD hpEC
  dsimp only [copyMarkCellEdgesCost]
  let sl := (S.drop srcOff).take len
  let slPref (k : ℕ) := (S.drop srcOff).take k
  have hsl_l : ∀ k ≤ len, (slPref k).length = k := fun k hk => by simp [slPref]; wr_omega
  have hinit : Assn.list pD dst = Assn.list pD (dst.take dstOff ++ slPref 0 ++ dst.drop (dstOff + 0)) := by
    simp [slPref, List.take_append_drop]
  sep_apply hinit
  sep_for (fun t (e_t : ℕ) =>
    ⟨[pS, srcOff, len, cellIdx, pD, dstOff, pEC, t, e_t],
     t ≤ len,
     35 * (len - t) + 12,
     [Assn.list pS S,
      Assn.list pD (dst.take dstOff ++ slPref t ++ dst.drop (dstOff + t)),
      Assn.list pEC (markEdgesFold eToC sl cellIdx t)]⟩) with e_t
  · have ht : t < len := by wr_omega
    have he_lt : S.getD (srcOff + t) 0 < eToC.length := helt t ht
    have hcur_l : (dst.take dstOff ++ slPref t ++ dst.drop (dstOff + t)).length = dst.length := by
      simp [hsl_l t (by wr_omega)]; wr_omega
    have hec_l : (markEdgesFold eToC sl cellIdx t).length = eToC.length :=
      markEdgesFold_length eToC sl cellIdx t
    have hS_g : S[srcOff + t]'(by wr_omega) = S.getD (srcOff + t) 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hsl_get : sl.getD t 0 = S.getD (srcOff + t) 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [sl]; wr_omega)]
      simp [sl, List.getElem_drop, hS_g]
    have hsetD : (dst.take dstOff ++ slPref t ++ dst.drop (dstOff + t)).set (dstOff + t)
        (S.getD (srcOff + t) 0) =
        dst.take dstOff ++ slPref (t + 1) ++ dst.drop (dstOff + (t + 1)) := by
      have hpl : (dst.take dstOff ++ slPref t).length = dstOff + t := by
        simp [hsl_l t (by wr_omega)]; wr_omega
      have h1 := list_set_pref_at (D := dst) (pref := dst.take dstOff ++ slPref t)
        (v := S.getD (srcOff + t) 0) hpl (by wr_omega)
      rw [show dstOff + (t + 1) = dstOff + t + 1 by wr_omega, h1]
      congr 1; rw [List.append_assoc]; congr 1
      simp only [slPref]
      rw [List.take_succ_eq_append_getElem (by simp; wr_omega)]
      simp [List.getElem_drop, hS_g]
    have hsetEC : (markEdgesFold eToC sl cellIdx t).set (S.getD (srcOff + t) 0) cellIdx =
        markEdgesFold eToC sl cellIdx (t + 1) := by
      simp only [markEdgesFold, hsl_get]
    sep_step; subst e; rw [hS_g]
    sep_step; rw [hsetD]
    sep_step
  · sep_step -- return 0

/-! ## 4. `unpackCells`: Full Cell CSR + `cFace` + `edgeToCell` Extraction -/

end MinorDecomp.Wall
