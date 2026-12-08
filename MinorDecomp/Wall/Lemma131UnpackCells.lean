module

public import MinorDecomp.Wall.Lemma131UnpackMap
public import WordRAM.Sep.Spec
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Unpacking Cell CSR and `edgeToCell` Tables for Lemma 13.1

Implements and verifies `unpackOneCell` and `unpackCells`: scans `R_ind.cells.flatMap Cell.encode`
into CSR arrays `(cPOff, cPorts)`, `(cVOff, cVerts)`, `(cEOff, cEdges)`, face array `cFace`, and
`edgeToCell`, relabeling terminals and vertices via `origV = inducedOrigV G_del M_comp`, in
`O(R_ind.encode.length + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp.Wall

private lemma list_set_pref_at {D pref : List ℕ} {i v : ℕ}
    (hi : pref.length = i) (hlt : i < D.length) :
    (pref ++ D.drop i).set i v = (pref ++ [v]) ++ D.drop (i + 1) := by
  subst hi
  rw [List.set_append, ite_eq_right (by wr_omega), Nat.sub_self, List.append_assoc, List.singleton_append]
  congr 1
  rw [← List.cons_getElem_drop_succ (h := hlt), List.set_cons_zero]

/-! ## 1. Cell Offsets, `edgeToCellPrefix`, and `Rendition.encode` Slicing -/

/-- Exact byte offset inside `R.encode` where cell `i` begins. -/
def cellEncOffset (R : Rendition) (i : ℕ) : ℕ :=
  1 + 4 * R.map.F + 2 + ((R.cells.take i).flatMap Cell.encode).length

/-- Prefix `edgeToCell` table after processing the first `k` cells of `cells`. -/
def edgeToCellPrefix (cells : List Cell) (mC : ℕ) : ℕ → List ℕ
  | 0 => List.replicate mC 0
  | k + 1 =>
    let prev := edgeToCellPrefix cells mC k
    if hk : k < cells.length then
      markEdgesFold prev (cells[k]'hk).edges k (cells[k]'hk).edges.length
    else prev

lemma edgeToCellPrefix_length (cells : List Cell) (mC k : ℕ) :
    (edgeToCellPrefix cells mC k).length = mC := by
  induction k with
  | zero => simp [edgeToCellPrefix]
  | succ k ih =>
    simp only [edgeToCellPrefix]
    split_ifs <;> simp [markEdgesFold_length, ih]

private lemma markEdgesFold_getD_eq {eToC es : List ℕ} {cellIdx k : ℕ}
    (hk : k ≤ es.length) (he : ∀ t < k, es.getD t 0 < eToC.length) :
    ∀ x < eToC.length,
      (markEdgesFold eToC es cellIdx k).getD x 0 =
        if ∃ t < k, es.getD t 0 = x then cellIdx else eToC.getD x 0 := by
  induction k with
  | zero => intro x _; simp [markEdgesFold]
  | succ m ih =>
    intro x hx
    have hml : (markEdgesFold eToC es cellIdx m).length = eToC.length :=
      markEdgesFold_length eToC es cellIdx m
    have hlt_m : es.getD m 0 < eToC.length := he m (by wr_omega)
    simp only [markEdgesFold]
    by_cases hxm : es.getD m 0 = x
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hml]; exact hx),
          hxm, List.getElem_set_self (by rw [List.length_set, hml]; exact hx),
          ite_eq_left ⟨m, Nat.lt_succ_self m, hxm⟩]
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hml]; exact hx),
          List.getElem_set_ne hxm (by rw [List.length_set, hml]; exact hx),
          ← List.getD_eq_getElem _ _ (by rw [hml]; exact hx),
          ih (by wr_omega) (fun t ht => he t (by wr_omega)) x hx]
      by_cases hex : ∃ t < m, es.getD t 0 = x
      · rw [ite_eq_left hex, ite_eq_left (by rcases hex with ⟨t, ht, h⟩; exact ⟨t, by wr_omega, h⟩)]
      · rw [ite_eq_right hex, ite_eq_right]
        rintro ⟨t, ht, h⟩
        by_cases htm : t = m
        · subst htm; exact hxm h
        · exact hex ⟨t, by wr_omega, h⟩

/-- For pairwise edge-disjoint cells with all edges `< mC`, `edgeToCellPrefix` maps every edge
`e ∈ cells[i].edges` to its exact owning cell index `i`. -/
lemma edgeToCellPrefix_getD_eq {cells : List Cell} {mC : ℕ}
    (hlt : ∀ c ∈ cells, ∀ e ∈ c.edges, e < mC)
    (hdisj : ∀ i j : Fin cells.length, i ≠ j → ∀ e, e ∈ cells[i].edges → e ∉ cells[j].edges) :
    ∀ k ≤ cells.length, ∀ i (_hi : i < k) (hi' : i < cells.length), ∀ e ∈ (cells[i]'hi').edges,
      (edgeToCellPrefix cells mC k).getD e 0 = i := by
  intro k
  induction k with
  | zero => intro _ i hi; wr_omega
  | succ m ih =>
    intro hm i hi hi' e he
    have hm' : m < cells.length := by wr_omega
    have hlt_m : ∀ t < (cells[m]'hm').edges.length, (cells[m]'hm').edges.getD t 0 < mC := by
      intro t ht
      rw [List.getD_eq_getElem _ _ ht]
      exact hlt _ (List.getElem_mem hm') _ (List.getElem_mem ht)
    have hlen_m : (edgeToCellPrefix cells mC m).length = mC := edgeToCellPrefix_length cells mC m
    have he_lt : e < mC := hlt _ (List.getElem_mem hi') _ he
    simp only [edgeToCellPrefix, dite_eq_left hm']
    rw [markEdgesFold_getD_eq le_rfl (by simpa [hlen_m] using hlt_m) e (by rw [hlen_m]; exact he_lt)]
    by_cases him : i = m
    · subst him
      rcases List.mem_iff_getElem.mp he with ⟨t, ht, hte⟩
      rw [ite_eq_left ⟨t, ht, by rw [List.getD_eq_getElem _ _ ht]; exact hte⟩]
    · rw [ite_eq_right]
      · exact ih (by wr_omega) i (by wr_omega) hi' e he
      · rintro ⟨t, ht, hte⟩
        rw [List.getD_eq_getElem _ _ ht] at hte
        have hem : e ∈ (cells[m]'hm').edges := hte ▸ List.getElem_mem ht
        exact hdisj ⟨i, hi'⟩ ⟨m, hm'⟩ (fun h => him (congrArg Fin.val h)) e he hem

private lemma getD_drop_take (L : List ℕ) (a k t : ℕ) (hak : a + k ≤ L.length) (htk : t < k) :
    ((L.drop a).take k).getD t 0 = L.getD (a + t) 0 := by
  rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
      List.getElem_take, List.getElem_drop]

private lemma drop_take_append_mid (a b c : List ℕ) :
    ((a ++ b ++ c).drop a.length).take b.length = b := by
  rw [List.append_assoc, List.drop_append_of_le_length le_rfl]
  simp

private lemma getD_append_mid (a b c : List ℕ) (k : ℕ) (hk : k < b.length) :
    (a ++ b ++ c).getD (a.length + k) 0 = b[k]'hk := by
  rw [List.append_assoc, List.getD_eq_getElem _ _ (by simp; wr_omega),
      List.getElem_append_right (by wr_omega)]
  simp [show a.length + k - a.length = k by wr_omega, List.getElem_append_left hk]

private lemma rendition_encode_cell_slice (R : Rendition) (i : ℕ) (hi : i < R.cells.length) :
    let c := R.cells[i]'hi
    let pos0 := cellEncOffset R i
    let pos1 := pos0 + 1 + c.ports.length
    let pos2 := pos1 + 1 + c.verts.length
    let pos3 := pos2 + 1 + c.edges.length
    pos3 + 1 = cellEncOffset R (i + 1) ∧
    pos3 + 1 < R.encode.length ∧
    R.encode.getD pos0 0 = c.ports.length ∧
    (R.encode.drop (pos0 + 1)).take c.ports.length = c.ports ∧
    R.encode.getD pos1 0 = c.verts.length ∧
    (R.encode.drop (pos1 + 1)).take c.verts.length = c.verts ∧
    R.encode.getD pos2 0 = c.edges.length ∧
    (R.encode.drop (pos2 + 1)).take c.edges.length = c.edges ∧
    R.encode.getD pos3 0 = c.face := by
  intro c pos0 pos1 pos2 pos3
  have htake_succ : R.cells.take (i + 1) = R.cells.take i ++ [c] :=
    List.take_succ_eq_append_getElem hi
  have hfm_succ : ((R.cells.take (i + 1)).flatMap Cell.encode).length =
      ((R.cells.take i).flatMap Cell.encode).length + c.encode.length := by
    rw [htake_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]
  have hpos3_eq : pos3 + 1 = cellEncOffset R (i + 1) := by
    simp only [pos3, pos2, pos1, pos0, cellEncOffset, hfm_succ, cell_encode_length]; wr_omega
  have hfm_split : R.cells.flatMap Cell.encode =
      (R.cells.take i).flatMap Cell.encode ++ c.encode ++ (R.cells.drop (i + 1)).flatMap Cell.encode := by
    have h1 : R.cells = R.cells.take i ++ c :: R.cells.drop (i + 1) := by
      have := List.take_append_drop i R.cells
      rw [← List.cons_getElem_drop_succ (h := hi)] at this
      exact this.symm
    conv_lhs => rw [h1]
    simp [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  let pref := R.map.encode ++ [R.outer, R.cells.length] ++ (R.cells.take i).flatMap Cell.encode
  let suff := (R.cells.drop (i + 1)).flatMap Cell.encode ++ [R.center]
  have hpref_len : pref.length = pos0 := by
    simp [pref, nodeMap_encode_length, pos0, cellEncOffset]; wr_omega
  have hsplit : R.encode = pref ++ c.encode ++ suff := by
    simp [pref, suff, Rendition.encode, hfm_split, List.append_assoc]
  have hpos3_lt : pos3 + 1 < R.encode.length := by
    rw [hsplit]
    simp only [List.length_append, hpref_len, cell_encode_length, suff, List.length_cons, List.length_nil]
    simp only [pos3, pos2, pos1]
    wr_omega
  have hc_eq : c.encode =
      [c.ports.length] ++ c.ports ++ [c.verts.length] ++ c.verts ++
      [c.edges.length] ++ c.edges ++ [c.face] := by
    simp [Cell.encode, encList, List.append_assoc]
  have hsplit_eq : R.encode =
      pref ++ [c.ports.length] ++ c.ports ++ [c.verts.length] ++ c.verts ++
      [c.edges.length] ++ c.edges ++ [c.face] ++ suff := by
    rw [hsplit, hc_eq]; simp only [List.append_assoc]
  refine ⟨hpos3_eq, hpos3_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := getD_append_mid pref [c.ports.length]
      (c.ports ++ [c.verts.length] ++ c.verts ++ [c.edges.length] ++ c.edges ++ [c.face] ++ suff) 0 (by simp)
    rw [hpref_len, Nat.add_zero] at h
    rw [hsplit_eq]; simpa only [List.append_assoc, List.getElem_cons_zero] using h
  · have h := drop_take_append_mid (pref ++ [c.ports.length]) c.ports
      ([c.verts.length] ++ c.verts ++ [c.edges.length] ++ c.edges ++ [c.face] ++ suff)
    have hl : (pref ++ [c.ports.length]).length = pos0 + 1 := by simp [hpref_len]
    rw [hl] at h; rw [hsplit_eq]; simpa only [List.append_assoc] using h
  · have h := getD_append_mid (pref ++ [c.ports.length] ++ c.ports) [c.verts.length]
      (c.verts ++ [c.edges.length] ++ c.edges ++ [c.face] ++ suff) 0 (by simp)
    have hl : (pref ++ [c.ports.length] ++ c.ports).length = pos1 := by simp [hpref_len, pos1]; wr_omega
    rw [hl, Nat.add_zero] at h; rw [hsplit_eq]; simpa only [List.append_assoc, List.getElem_cons_zero] using h
  · have h := drop_take_append_mid (pref ++ [c.ports.length] ++ c.ports ++ [c.verts.length]) c.verts
      ([c.edges.length] ++ c.edges ++ [c.face] ++ suff)
    have hl : (pref ++ [c.ports.length] ++ c.ports ++ [c.verts.length]).length = pos1 + 1 := by
      simp [hpref_len, pos1]; wr_omega
    rw [hl] at h; rw [hsplit_eq]; simpa only [List.append_assoc] using h
  · have h := getD_append_mid (pref ++ [c.ports.length] ++ c.ports ++ [c.verts.length] ++ c.verts)
      [c.edges.length] (c.edges ++ [c.face] ++ suff) 0 (by simp)
    have hl : (pref ++ [c.ports.length] ++ c.ports ++ [c.verts.length] ++ c.verts).length = pos2 := by
      simp [hpref_len, pos2, pos1]; wr_omega
    rw [hl, Nat.add_zero] at h; rw [hsplit_eq]; simpa only [List.append_assoc, List.getElem_cons_zero] using h
  · have h := drop_take_append_mid
      (pref ++ [c.ports.length] ++ c.ports ++ [c.verts.length] ++ c.verts ++ [c.edges.length]) c.edges
      ([c.face] ++ suff)
    have hl : (pref ++ [c.ports.length] ++ c.ports ++ [c.verts.length] ++ c.verts ++ [c.edges.length]).length =
        pos2 + 1 := by simp [hpref_len, pos2, pos1]; wr_omega
    rw [hl] at h; rw [hsplit_eq]; simpa only [List.append_assoc] using h
  · have h := getD_append_mid
      (pref ++ [c.ports.length] ++ c.ports ++ [c.verts.length] ++ c.verts ++ [c.edges.length] ++ c.edges)
      [c.face] suff 0 (by simp)
    have hl : (pref ++ [c.ports.length] ++ c.ports ++ [c.verts.length] ++ c.verts ++
        [c.edges.length] ++ c.edges).length = pos3 := by simp [hpref_len, pos3, pos2, pos1]; wr_omega
    rw [hl, Nat.add_zero] at h; rw [hsplit_eq]; simpa only [List.append_assoc, List.getElem_cons_zero] using h

private lemma cell_enc_rem_step (R : Rendition) (i : ℕ) (hi : i < R.cells.length) :
    let c := R.cells[i]'hi
    ((R.cells.take (i + 1)).flatMap Cell.encode).length =
      ((R.cells.take i).flatMap Cell.encode).length +
        (c.ports.length + c.verts.length + c.edges.length + 4) := by
  intro c
  rw [List.take_succ_eq_append_getElem hi, List.flatMap_append, List.length_append,
      List.flatMap_singleton, cell_encode_length]

/-- Prefix offset array `[start f 0, ..., start f k]` (equal to `offsets k f`). -/
def csrOffPref (f : ℕ → List ℕ) (k : ℕ) : List ℕ :=
  offsets k f

/-- Prefix flattened payload `f 0 ++ ... ++ f (k - 1)`. -/
def csrFlatPref (f : ℕ → List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).flatMap f

lemma csrOffPref_length (f : ℕ → List ℕ) (k : ℕ) : (csrOffPref f k).length = k + 1 := by
  simp [csrOffPref, offsets]

lemma csrOffPref_succ (f : ℕ → List ℕ) (k : ℕ) :
    csrOffPref f (k + 1) = csrOffPref f k ++ [start f (k + 1)] := by
  simp [csrOffPref, offsets, List.range_succ]

lemma csrOffPref_eq_offsets (f : ℕ → List ℕ) (k : ℕ) :
    csrOffPref f k = offsets k f := rfl

lemma csrOffPref_last (f : ℕ → List ℕ) (k : ℕ) :
    (csrOffPref f k)[k]'(by simp [csrOffPref, offsets]) = start f k := by
  simp [csrOffPref, offsets]

lemma csrFlatPref_length (f : ℕ → List ℕ) (k : ℕ) : (csrFlatPref f k).length = start f k := by
  induction k with
  | zero => simp [csrFlatPref, start]
  | succ k ih =>
    simp only [csrFlatPref, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.length_append, start_succ]
    exact congrArg (· + (f k).length) ih

lemma csrFlatPref_succ (f : ℕ → List ℕ) (k : ℕ) :
    csrFlatPref f (k + 1) = csrFlatPref f k ++ f k := by
  simp [csrFlatPref, List.range_succ, List.flatMap_append]

lemma csrFlatPref_eq_targets (f : ℕ → List ℕ) (k : ℕ) :
    csrFlatPref f k = targets k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [csrFlatPref_succ, targets_succ, ih]

/-! ## 2. `unpackCellRelField`, `unpackCellEdgeField`, and `unpackOneCell` -/

/-- Unpack one relabeled CSR field (terminals or verts) at `(rPtr, pos)` for cell `i`, returning the
advanced offset `pos + 1 + len`. -/
wram_def unpackCellRelField (copyRelP : ℕ) (rPtr, pos, i, ovPtr, cOff, cArr) {
  dstPos := mem[cOff + i]
  k := mem[rPtr + pos]
  pos := pos + 1
  tmp := copyRelP(rPtr, pos, k, ovPtr, cArr, dstPos)
  dstPos := dstPos + k
  pos := pos + k
  mem[cOff + i + 1] := dstPos
  return pos
}

/-- Specification of `unpackCellRelField`. -/
def unpackCellRelFieldSpec (w : ℕ) :
    Spec (List ℕ × ℕ × ℕ × List ℕ × (ℕ → List ℕ) × ℕ × ℕ × List ℕ) where
  pre := fun (S, pos0, i, origV, f, nC, cap, rawSlice) args =>
    ⨆ (pS : ℕ) (pOV : ℕ) (pO : ℕ) (pA : ℕ),
      ⌜args = [pS, pos0, i, pOV, pO, pA] ∧
        i < nC ∧
        pos0 + 1 + rawSlice.length ≤ S.length ∧
        S.getD pos0 0 = rawSlice.length ∧
        (S.drop (pos0 + 1)).take rawSlice.length = rawSlice ∧
        f i = rawSlice.map (fun u => origV.getD u 0) ∧
        start f (i + 1) ≤ cap ∧
        (∀ u ∈ rawSlice, u < origV.length) ∧
        pS + S.length < 2 ^ w ∧ pOV + origV.length < 2 ^ w ∧
        pO + nC + 1 < 2 ^ w ∧ pA + cap < 2 ^ w⌝ *
      Assn.list pS S * Assn.list pOV origV *
      Assn.list pO (csrOffPref f i ++ (List.replicate (nC + 1) 0).drop (i + 1)) *
      Assn.list pA (csrFlatPref f i ++ (List.replicate cap 0).drop (start f i))
  post := fun (S, pos0, i, origV, f, nC, cap, rawSlice) args ret =>
    ⨆ (pS : ℕ) (pOV : ℕ) (pO : ℕ) (pA : ℕ),
      ⌜args = [pS, pos0, i, pOV, pO, pA] ∧ ret = pos0 + 1 + rawSlice.length⌝ *
      Assn.list pS S * Assn.list pOV origV *
      Assn.list pO (csrOffPref f (i + 1) ++ (List.replicate (nC + 1) 0).drop (i + 1 + 1)) *
      Assn.list pA (csrFlatPref f (i + 1) ++ (List.replicate cap 0).drop (start f (i + 1)))

def unpackCellRelFieldCost (k : ℕ) : ℕ := copyRelabelSliceCost k + 55

theorem unpackCellRelField_meets {w : ℕ} {p : Program} {f copyRelP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (unpackCellRelField copyRelP))
    (hRel : Meets w p copyRelP ((copyRelabelSliceSpec w).withCost fun x _ => copyRelabelSliceCost x.2.2.1)) :
    Meets w p f ((unpackCellRelFieldSpec w).withCost fun x _ => unpackCellRelFieldCost x.2.2.2.2.2.2.2.length) := by
  sep_enter ⟨S, pos0, i, origV, fFn, nC, cap, rawSlice⟩ with
    hi hpos_le hk_g hraw_sl hfi hst_le hrawLt hpS hpOV hpO hpA
  dsimp only [unpackCellRelFieldCost]
  have hst_succ : start fFn (i + 1) = start fFn i + rawSlice.length := by rw [start_succ, hfi]; simp
  have hcurO_l : (csrOffPref fFn i ++ (List.replicate (nC + 1) 0).drop (i + 1)).length = nC + 1 := by
    simp [csrOffPref_length]; wr_omega
  have hcurA_l : (csrFlatPref fFn i ++ (List.replicate cap 0).drop (start fFn i)).length = cap := by
    simp [csrFlatPref_length]; wr_omega
  have hgetO : (csrOffPref fFn i ++ (List.replicate (nC + 1) 0).drop (i + 1))[i]'(by rw [hcurO_l]; wr_omega) =
      start fFn i := by
    rw [List.getElem_append_left (by simp [csrOffPref_length])]; exact csrOffPref_last fFn i
  have hk_e : S[pos0]'(by wr_omega) = rawSlice.length := by
    rw [← List.getD_eq_getElem _ _ (by wr_omega)]; exact hk_g
  have hraw_elt : ∀ t < rawSlice.length, S.getD (pos0 + 1 + t) 0 < origV.length := by
    intro t ht
    rw [← getD_drop_take S (pos0 + 1) rawSlice.length t (by wr_omega) ht, hraw_sl, List.getD_eq_getElem _ _ ht]
    exact hrawLt _ (List.getElem_mem ht)
  sep_step; subst dstPos; rw [hgetO]
  sep_step; rw [hk_e]
  sep_step
  sep_step from (S, pos0 + 1, rawSlice.length, origV,
    csrFlatPref fFn i ++ (List.replicate cap 0).drop (start fFn i), start fFn i)
  have hA_after : (csrFlatPref fFn i ++ (List.replicate cap 0).drop (start fFn i)).take (start fFn i) ++
      ((S.drop (pos0 + 1)).take rawSlice.length).map (fun u => origV.getD u 0) ++
      (csrFlatPref fFn i ++ (List.replicate cap 0).drop (start fFn i)).drop (start fFn i + rawSlice.length) =
      csrFlatPref fFn (i + 1) ++ (List.replicate cap 0).drop (start fFn (i + 1)) := by
    rw [hraw_sl, List.take_append_of_le_length (by rw [csrFlatPref_length]),
        List.take_of_length_le (by rw [csrFlatPref_length]),
        List.drop_append, List.drop_of_length_le (by rw [csrFlatPref_length]; wr_omega), List.nil_append,
        csrFlatPref_length, List.drop_drop, csrFlatPref_succ]
    congr 1
    · congr 1; exact hfi.symm
    · congr 1; wr_omega
  rw [hA_after]
  sep_step; try subst dstPos; rw [← hst_succ]
  sep_step; subst hpos
  have hsetO : (csrOffPref fFn i ++ (List.replicate (nC + 1) 0).drop (i + 1)).set (i + 1) (start fFn (i + 1)) =
      csrOffPref fFn (i + 1) ++ (List.replicate (nC + 1) 0).drop (i + 1 + 1) := by
    have h1 := list_set_pref_at (D := List.replicate (nC + 1) 0) (pref := csrOffPref fFn i) (i := i + 1)
      (v := start fFn (i + 1)) (csrOffPref_length fFn i) (by simp; wr_omega)
    rw [h1, csrOffPref_succ]
  sep_step; rw [hsetO]
  sep_step -- return pos

/-- Unpack one cell's edge CSR field at `(rPtr, pos)` for cell `i`, marking `eToC[e] := i`, and
returning `pos + 1 + len`. -/
wram_def unpackCellEdgeField (copyEdgeP : ℕ) (rPtr, pos, i, cOff, cArr, eToC) {
  dstPos := mem[cOff + i]
  k := mem[rPtr + pos]
  pos := pos + 1
  tmp := copyEdgeP(rPtr, pos, k, i, cArr, dstPos, eToC)
  dstPos := dstPos + k
  pos := pos + k
  mem[cOff + i + 1] := dstPos
  return pos
}

/-- Specification of `unpackCellEdgeField`. -/
def unpackCellEdgeFieldSpec (w : ℕ) :
    Spec (List ℕ × ℕ × ℕ × (ℕ → List ℕ) × ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (S, pos0, i, f, nC, cap, rawSlice, eToC) args =>
    ⨆ (pS : ℕ) (pO : ℕ) (pA : ℕ) (pEC : ℕ),
      ⌜args = [pS, pos0, i, pO, pA, pEC] ∧
        i < nC ∧
        pos0 + 1 + rawSlice.length ≤ S.length ∧
        S.getD pos0 0 = rawSlice.length ∧
        (S.drop (pos0 + 1)).take rawSlice.length = rawSlice ∧
        f i = rawSlice ∧
        start f (i + 1) ≤ cap ∧
        (∀ e ∈ rawSlice, e < eToC.length) ∧
        pS + S.length < 2 ^ w ∧ pO + nC + 1 < 2 ^ w ∧
        pA + cap < 2 ^ w ∧ pEC + eToC.length < 2 ^ w⌝ *
      Assn.list pS S *
      Assn.list pO (csrOffPref f i ++ (List.replicate (nC + 1) 0).drop (i + 1)) *
      Assn.list pA (csrFlatPref f i ++ (List.replicate cap 0).drop (start f i)) *
      Assn.list pEC eToC
  post := fun (S, pos0, i, f, nC, cap, rawSlice, eToC) args ret =>
    ⨆ (pS : ℕ) (pO : ℕ) (pA : ℕ) (pEC : ℕ),
      ⌜args = [pS, pos0, i, pO, pA, pEC] ∧ ret = pos0 + 1 + rawSlice.length⌝ *
      Assn.list pS S *
      Assn.list pO (csrOffPref f (i + 1) ++ (List.replicate (nC + 1) 0).drop (i + 1 + 1)) *
      Assn.list pA (csrFlatPref f (i + 1) ++ (List.replicate cap 0).drop (start f (i + 1))) *
      Assn.list pEC (markEdgesFold eToC rawSlice i rawSlice.length)

def unpackCellEdgeFieldCost (k : ℕ) : ℕ := copyMarkCellEdgesCost k + 55

theorem unpackCellEdgeField_meets {w : ℕ} {p : Program} {f copyEdgeP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (unpackCellEdgeField copyEdgeP))
    (hEdg : Meets w p copyEdgeP ((copyMarkCellEdgesSpec w).withCost fun x _ => copyMarkCellEdgesCost x.2.2.1)) :
    Meets w p f ((unpackCellEdgeFieldSpec w).withCost fun x _ => unpackCellEdgeFieldCost x.2.2.2.2.2.2.1.length) := by
  sep_enter ⟨S, pos0, i, fFn, nC, cap, rawSlice, eToC⟩ with
    hi hpos_le hk_g hraw_sl hfi hst_le hrawLt hpS hpO hpA hpEC
  dsimp only [unpackCellEdgeFieldCost]
  have hst_succ : start fFn (i + 1) = start fFn i + rawSlice.length := by rw [start_succ, hfi]
  have hcurO_l : (csrOffPref fFn i ++ (List.replicate (nC + 1) 0).drop (i + 1)).length = nC + 1 := by
    simp [csrOffPref_length]; wr_omega
  have hcurA_l : (csrFlatPref fFn i ++ (List.replicate cap 0).drop (start fFn i)).length = cap := by
    simp [csrFlatPref_length]; wr_omega
  have hgetO : (csrOffPref fFn i ++ (List.replicate (nC + 1) 0).drop (i + 1))[i]'(by rw [hcurO_l]; wr_omega) =
      start fFn i := by
    rw [List.getElem_append_left (by simp [csrOffPref_length])]; exact csrOffPref_last fFn i
  have hk_e : S[pos0]'(by wr_omega) = rawSlice.length := by
    rw [← List.getD_eq_getElem _ _ (by wr_omega)]; exact hk_g
  have hraw_elt : ∀ t < rawSlice.length, S.getD (pos0 + 1 + t) 0 < eToC.length := by
    intro t ht
    rw [← getD_drop_take S (pos0 + 1) rawSlice.length t (by wr_omega) ht, hraw_sl, List.getD_eq_getElem _ _ ht]
    exact hrawLt _ (List.getElem_mem ht)
  sep_step; subst dstPos; rw [hgetO]
  sep_step; rw [hk_e]
  sep_step
  sep_step from (S, pos0 + 1, rawSlice.length, i,
    csrFlatPref fFn i ++ (List.replicate cap 0).drop (start fFn i), start fFn i, eToC)
  have hA_after : (csrFlatPref fFn i ++ (List.replicate cap 0).drop (start fFn i)).take (start fFn i) ++
      (S.drop (pos0 + 1)).take rawSlice.length ++
      (csrFlatPref fFn i ++ (List.replicate cap 0).drop (start fFn i)).drop (start fFn i + rawSlice.length) =
      csrFlatPref fFn (i + 1) ++ (List.replicate cap 0).drop (start fFn (i + 1)) := by
    rw [hraw_sl, List.take_append_of_le_length (by rw [csrFlatPref_length]),
        List.take_of_length_le (by rw [csrFlatPref_length]),
        List.drop_append, List.drop_of_length_le (by rw [csrFlatPref_length]; wr_omega), List.nil_append,
        csrFlatPref_length, List.drop_drop, csrFlatPref_succ]
    congr 1
    · congr 1; exact hfi.symm
    · congr 1; wr_omega
  rw [hA_after, hraw_sl]
  sep_step; try subst dstPos; rw [← hst_succ]
  sep_step; subst hpos
  have hsetO : (csrOffPref fFn i ++ (List.replicate (nC + 1) 0).drop (i + 1)).set (i + 1) (start fFn (i + 1)) =
      csrOffPref fFn (i + 1) ++ (List.replicate (nC + 1) 0).drop (i + 1 + 1) := by
    have h1 := list_set_pref_at (D := List.replicate (nC + 1) 0) (pref := csrOffPref fFn i) (i := i + 1)
      (v := start fFn (i + 1)) (csrOffPref_length fFn i) (by simp; wr_omega)
    rw [h1, csrOffPref_succ]
  sep_step; rw [hsetO]
  sep_step -- return pos

/-- Unpack cell `i` starting at `pos` inside `rPtr`, calling `relFieldP` twice and `edgFieldP`
once, storing `cFace[i]`, and returning `cellEncOffset R_ind (i + 1)`. -/
wram_def unpackOneCell (relFieldP edgFieldP : ℕ)
    (rPtr, pos, i, ovPtr, cPOff, cPorts, cVOff, cVerts, cEOff, cEdges, cFace, eToC) {
  pos := relFieldP(rPtr, pos, i, ovPtr, cPOff, cPorts)
  pos := relFieldP(rPtr, pos, i, ovPtr, cVOff, cVerts)
  pos := edgFieldP(rPtr, pos, i, cEOff, cEdges, eToC)
  fc := mem[rPtr + pos]
  pos := pos + 1
  mem[cFace + i] := fc
  return pos
}

/-- Bundled state for `unpackOneCell`. -/
structure UnpackCellState where
  R_ind : Rendition
  origV : List ℕ
  capP : ℕ
  capV : ℕ
  capE : ℕ
  mC : ℕ
  i : ℕ

/-- Specification of `unpackOneCell`. -/
def unpackOneCellSpec (w : ℕ) : Spec UnpackCellState where
  pre := fun s args =>
    let R0 := relabelRendToCompass s.origV s.R_ind
    let nC := s.R_ind.cells.length
    let fP := fun k => (R0.cells.getD k emptyCell).ports
    let fV := fun k => (R0.cells.getD k emptyCell).verts
    let fE := fun k => (R0.cells.getD k emptyCell).edges
    ⨆ (pR : ℕ) (pOV : ℕ) (pPO : ℕ) (pP : ℕ) (pVO : ℕ) (pV : ℕ) (pEO : ℕ) (pE : ℕ) (pF : ℕ) (pEC : ℕ),
      ⌜args = [pR, cellEncOffset s.R_ind s.i, s.i, pOV, pPO, pP, pVO, pV, pEO, pE, pF, pEC] ∧
        s.i < nC ∧
        start fP (s.i + 1) ≤ s.capP ∧
        start fV (s.i + 1) ≤ s.capV ∧
        start fE (s.i + 1) ≤ s.capE ∧
        (∀ c ∈ s.R_ind.cells, (∀ u ∈ c.ports, u < s.origV.length) ∧
          (∀ u ∈ c.verts, u < s.origV.length) ∧ (∀ e ∈ c.edges, e < s.mC)) ∧
        pR + s.R_ind.encode.length < 2 ^ w ∧
        pOV + s.origV.length < 2 ^ w ∧
        pPO + nC + 1 < 2 ^ w ∧ pP + s.capP < 2 ^ w ∧
        pVO + nC + 1 < 2 ^ w ∧ pV + s.capV < 2 ^ w ∧
        pEO + nC + 1 < 2 ^ w ∧ pE + s.capE < 2 ^ w ∧
        pF + nC < 2 ^ w ∧ pEC + s.mC < 2 ^ w⌝ *
      Assn.list pR s.R_ind.encode * Assn.list pOV s.origV *
      Assn.list pPO (csrOffPref fP s.i ++ (List.replicate (nC + 1) 0).drop (s.i + 1)) *
      Assn.list pP (csrFlatPref fP s.i ++ (List.replicate s.capP 0).drop (start fP s.i)) *
      Assn.list pVO (csrOffPref fV s.i ++ (List.replicate (nC + 1) 0).drop (s.i + 1)) *
      Assn.list pV (csrFlatPref fV s.i ++ (List.replicate s.capV 0).drop (start fV s.i)) *
      Assn.list pEO (csrOffPref fE s.i ++ (List.replicate (nC + 1) 0).drop (s.i + 1)) *
      Assn.list pE (csrFlatPref fE s.i ++ (List.replicate s.capE 0).drop (start fE s.i)) *
      Assn.list pF ((R0.cells.map Cell.face).take s.i ++ (List.replicate nC 0).drop s.i) *
      Assn.list pEC (edgeToCellPrefix R0.cells s.mC s.i)
  post := fun s args ret =>
    let R0 := relabelRendToCompass s.origV s.R_ind
    let nC := s.R_ind.cells.length
    let fP := fun k => (R0.cells.getD k emptyCell).ports
    let fV := fun k => (R0.cells.getD k emptyCell).verts
    let fE := fun k => (R0.cells.getD k emptyCell).edges
    ⨆ (pR : ℕ) (pOV : ℕ) (pPO : ℕ) (pP : ℕ) (pVO : ℕ) (pV : ℕ) (pEO : ℕ) (pE : ℕ) (pF : ℕ) (pEC : ℕ),
      ⌜args = [pR, cellEncOffset s.R_ind s.i, s.i, pOV, pPO, pP, pVO, pV, pEO, pE, pF, pEC] ∧
        ret = cellEncOffset s.R_ind (s.i + 1)⌝ *
      Assn.list pR s.R_ind.encode * Assn.list pOV s.origV *
      Assn.list pPO (csrOffPref fP (s.i + 1) ++ (List.replicate (nC + 1) 0).drop (s.i + 1 + 1)) *
      Assn.list pP (csrFlatPref fP (s.i + 1) ++ (List.replicate s.capP 0).drop (start fP (s.i + 1))) *
      Assn.list pVO (csrOffPref fV (s.i + 1) ++ (List.replicate (nC + 1) 0).drop (s.i + 1 + 1)) *
      Assn.list pV (csrFlatPref fV (s.i + 1) ++ (List.replicate s.capV 0).drop (start fV (s.i + 1))) *
      Assn.list pEO (csrOffPref fE (s.i + 1) ++ (List.replicate (nC + 1) 0).drop (s.i + 1 + 1)) *
      Assn.list pE (csrFlatPref fE (s.i + 1) ++ (List.replicate s.capE 0).drop (start fE (s.i + 1))) *
      Assn.list pF ((R0.cells.map Cell.face).take (s.i + 1) ++ (List.replicate nC 0).drop (s.i + 1)) *
      Assn.list pEC (edgeToCellPrefix R0.cells s.mC (s.i + 1))

def unpackOneCellCost (s : UnpackCellState) : ℕ :=
  let c := s.R_ind.cells.getD s.i emptyCell
  unpackCellRelFieldCost c.ports.length + unpackCellRelFieldCost c.verts.length +
    unpackCellEdgeFieldCost c.edges.length + 50

theorem unpackOneCell_meets {w : ℕ} {p : Program} {f relFieldP edgFieldP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (unpackOneCell relFieldP edgFieldP))
    (hRelF : Meets w p relFieldP ((unpackCellRelFieldSpec w).withCost fun x _ =>
      unpackCellRelFieldCost x.2.2.2.2.2.2.2.length))
    (hEdgF : Meets w p edgFieldP ((unpackCellEdgeFieldSpec w).withCost fun x _ =>
      unpackCellEdgeFieldCost x.2.2.2.2.2.2.1.length)) :
    Meets w p f ((unpackOneCellSpec w).withCost fun s _ => unpackOneCellCost s) := by
  sep_enter s with hi hstP_le hstV_le hstE_le hcellsLt hpR hpOV hpPO hpP hpVO hpV hpEO hpE hpF hpEC
  rcases s with ⟨R_ind, origV, capP, capV, capE, mC, i⟩
  dsimp only [unpackOneCellCost] at *
  let nC := R_ind.cells.length
  let R0 := relabelRendToCompass origV R_ind
  let fP : ℕ → List ℕ := fun k => (R0.cells.getD k emptyCell).ports
  let fV : ℕ → List ℕ := fun k => (R0.cells.getD k emptyCell).verts
  let fE : ℕ → List ℕ := fun k => (R0.cells.getD k emptyCell).edges
  have hR0_len : R0.cells.length = nC := List.length_map _
  let ci := R_ind.cells[i]'hi
  have hci_getD : R_ind.cells.getD i emptyCell = ci := List.getD_eq_getElem _ _ hi
  rw [hci_getD]
  have hR0_i : fP i = ci.ports.map (fun u => origV.getD u 0) ∧
      fV i = ci.verts.map (fun u => origV.getD u 0) ∧
      fE i = ci.edges ∧ (R0.cells[i]'(hR0_len.symm ▸ hi)).face = ci.face := by
    simp only [fP, fV, fE]
    rw [List.getD_eq_getElem _ _ (hR0_len.symm ▸ hi)]
    simp [R0, relabelRendToCompass, ci]
  obtain ⟨hP_i, hV_i, hE_i, _⟩ := hR0_i
  obtain ⟨hportsLt, hvertsLt, hedgesLt⟩ := hcellsLt ci (List.getElem_mem hi)
  obtain ⟨hpos_next, hpos_lt, hkp_g, hP_sl, hkv_g, hV_sl, hke_g, hE_sl, hfc_g⟩ :=
    rendition_encode_cell_slice R_ind i hi
  have hpos_lt' : cellEncOffset R_ind i + 1 + ci.ports.length + 1 + ci.verts.length + 1 + ci.edges.length + 1 <
      R_ind.encode.length := hpos_lt
  have hcurF_l : (((relabelRendToCompass origV R_ind).cells.map Cell.face).take i ++
      (List.replicate R_ind.cells.length 0).drop i).length = R_ind.cells.length := by
    simp [relabelRendToCompass]; wr_omega
  have hcurEC_l : (edgeToCellPrefix R0.cells mC i).length = mC :=
    edgeToCellPrefix_length _ _ _
  have hfc_e : R_ind.encode[cellEncOffset R_ind i + 1 + ci.ports.length + 1 + ci.verts.length + 1 +
      ci.edges.length]'(by wr_omega) = ci.face := by
    rw [← List.getD_eq_getElem _ _ (by wr_omega)]; exact hfc_g
  sep_step from (R_ind.encode, cellEncOffset R_ind i, i, origV, fP, nC, capP, ci.ports)
  try subst pos
  sep_step from (R_ind.encode, cellEncOffset R_ind i + 1 + ci.ports.length, i, origV, fV, nC, capV, ci.verts)
  try subst pos; try subst pos_1
  sep_step from (R_ind.encode, cellEncOffset R_ind i + 1 + ci.ports.length + 1 + ci.verts.length, i, fE, nC, capE,
    ci.edges, edgeToCellPrefix R0.cells mC i)
  try subst pos; try subst pos_1; try subst pos_2
  have hEC_after : markEdgesFold (edgeToCellPrefix R0.cells mC i) ci.edges i ci.edges.length =
      edgeToCellPrefix R0.cells mC (i + 1) := by
    have hiR0 : i < R0.cells.length := by rw [hR0_len]; exact hi
    simp only [edgeToCellPrefix, dite_eq_left hiR0]
    have hR0_ei : (R0.cells[i]'hiR0).edges = ci.edges := by
      simp [R0, relabelRendToCompass, ci]
    simp [hR0_ei]
  rw [hEC_after]
  have hpos_next' : cellEncOffset R_ind i + 1 + ci.ports.length + 1 + ci.verts.length + 1 + ci.edges.length + 1 =
      cellEncOffset R_ind (i + 1) := hpos_next
  sep_step; subst hfc; rw [hfc_e]
  sep_step; try subst hpos; rw [hpos_next']
  have hsetF : (((relabelRendToCompass origV R_ind).cells.map Cell.face).take i ++
      (List.replicate R_ind.cells.length 0).drop i).set i ci.face =
      ((relabelRendToCompass origV R_ind).cells.map Cell.face).take (i + 1) ++
      (List.replicate R_ind.cells.length 0).drop (i + 1) := by
    have h1 := list_set_pref_at (D := List.replicate R_ind.cells.length 0)
      (pref := ((relabelRendToCompass origV R_ind).cells.map Cell.face).take i) (i := i)
      (v := ci.face) (by simp [relabelRendToCompass]; wr_omega) (by simp; wr_omega)
    rw [h1]; congr 1
    rw [List.take_succ_eq_append_getElem (by simp [relabelRendToCompass]; exact hi)]
    simp [relabelRendToCompass, ci]
  sep_step; rw [hsetF]
  sep_step -- return pos

/-! ## 3. `unpackCells`: Single-Call Loop Driver -/

/-- Word-RAM procedure `unpackCells`: unpacks all cells of `R_ind.encode` into CSR arrays
`(cPOff, cPorts)`, `(cVOff, cVerts)`, `(cEOff, cEdges)`, face array `cFace`, and `edgeToCell`,
relabeling terminals and vertices via `origV`. Returns `R_ind.center`. -/
wram_def unpackCells (unpackOneP : ℕ)
    (rPtr, ovPtr, cPOff, cPorts, cVOff, cVerts, cEOff, cEdges, cFace, eToC) {
  f0 := mem[rPtr + 0]
  pos := 1 + 4 * f0 + 1
  nC := mem[rPtr + pos]
  pos := pos + 1
  mem[cPOff + 0] := 0
  mem[cVOff + 0] := 0
  mem[cEOff + 0] := 0
  for i in 0 .. nC {
    pos := unpackOneP(rPtr, pos, i, ovPtr, cPOff, cPorts, cVOff, cVerts, cEOff, cEdges, cFace, eToC)
    tmp := 0
  }
  ctr := mem[rPtr + pos]
  return ctr
}

/-- Specification of `unpackCells`. -/
def unpackCellsSpec (w : ℕ) : Spec (Rendition × List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (R_ind, origV, capP, capV, capE, mC) args =>
    let R0 := relabelRendToCompass origV R_ind
    let nC := R_ind.cells.length
    ⨆ (pR : ℕ) (pOV : ℕ) (pPO : ℕ) (pP : ℕ) (pVO : ℕ) (pV : ℕ) (pEO : ℕ) (pE : ℕ) (pF : ℕ) (pEC : ℕ),
      ⌜args = [pR, pOV, pPO, pP, pVO, pV, pEO, pE, pF, pEC] ∧
        start (fun i => (R0.cells.getD i emptyCell).ports) nC ≤ capP ∧
        start (fun i => (R0.cells.getD i emptyCell).verts) nC ≤ capV ∧
        start (fun i => (R0.cells.getD i emptyCell).edges) nC ≤ capE ∧
        (∀ c ∈ R_ind.cells, (∀ u ∈ c.ports, u < origV.length) ∧
          (∀ u ∈ c.verts, u < origV.length) ∧ (∀ e ∈ c.edges, e < mC)) ∧
        pR + R_ind.encode.length < 2 ^ w ∧
        pOV + origV.length < 2 ^ w ∧
        pPO + nC + 1 < 2 ^ w ∧ pP + capP < 2 ^ w ∧
        pVO + nC + 1 < 2 ^ w ∧ pV + capV < 2 ^ w ∧
        pEO + nC + 1 < 2 ^ w ∧ pE + capE < 2 ^ w ∧
        pF + nC < 2 ^ w ∧ pEC + mC < 2 ^ w⌝ *
      Assn.list pR R_ind.encode * Assn.list pOV origV *
      Assn.free pPO (nC + 1) * Assn.free pP capP *
      Assn.free pVO (nC + 1) * Assn.free pV capV *
      Assn.free pEO (nC + 1) * Assn.free pE capE *
      Assn.free pF nC * Assn.free pEC mC
  post := fun (R_ind, origV, capP, capV, capE, mC) args ret =>
    let R0 := relabelRendToCompass origV R_ind
    let nC := R_ind.cells.length
    let fP := fun i => (R0.cells.getD i emptyCell).ports
    let fV := fun i => (R0.cells.getD i emptyCell).verts
    let fE := fun i => (R0.cells.getD i emptyCell).edges
    ⨆ (pR : ℕ) (pOV : ℕ) (pPO : ℕ) (pP : ℕ) (pVO : ℕ) (pV : ℕ) (pEO : ℕ) (pE : ℕ) (pF : ℕ) (pEC : ℕ),
      ⌜args = [pR, pOV, pPO, pP, pVO, pV, pEO, pE, pF, pEC] ∧ ret = R_ind.center⌝ *
      Assn.list pR R_ind.encode * Assn.list pOV origV *
      Assn.adj pPO pP nC fP * Assn.free (pP + start fP nC) (capP - start fP nC) *
      Assn.adj pVO pV nC fV * Assn.free (pV + start fV nC) (capV - start fV nC) *
      Assn.adj pEO pE nC fE * Assn.free (pE + start fE nC) (capE - start fE nC) *
      Assn.list pF (R0.cells.map Cell.face) *
      Assn.list pEC (edgeToCellPrefix R0.cells mC nC)

/-- Explicit linear step bound for `unpackCells` in `R_ind.encode.length`. -/
def unpackCellsCost (rLen : ℕ) : ℕ := 160 * rLen + 120

theorem unpackCells_meets {w : ℕ} {p : Program} {f unpackOneP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (unpackCells unpackOneP))
    (hOne : Meets w p unpackOneP ((unpackOneCellSpec w).withCost fun s _ => unpackOneCellCost s)) :
    Meets w p f ((unpackCellsSpec w).withCost fun x _ => unpackCellsCost x.1.encode.length) := by
  sep_enter ⟨R_ind, origV, capP, capV, capE, mC⟩ with
    hcapP hcapV hcapE hcellsLt hpR hpOV hpPO hpP hpVO hpV hpEO hpE hpF hpEC
  dsimp only [unpackCellsCost]
  let F0 := R_ind.map.F
  let nC := R_ind.cells.length
  let R0 := relabelRendToCompass origV R_ind
  let fP : ℕ → List ℕ := fun i => (R0.cells.getD i emptyCell).ports
  let fV : ℕ → List ℕ := fun i => (R0.cells.getD i emptyCell).verts
  let fE : ℕ → List ℕ := fun i => (R0.cells.getD i emptyCell).edges
  have hR0_len : R0.cells.length = nC := List.length_map _
  obtain ⟨hRlen, hF0_get, _, _, hnC_get, hctr_get⟩ := rendition_encode_map_getElem R_ind
  let totEnc := (R_ind.cells.flatMap Cell.encode).length
  have htot_le : totEnc ≤ R_ind.encode.length := by wr_omega
  let DPO := List.replicate (nC + 1) 0
  let DP := List.replicate capP 0
  let DVO := List.replicate (nC + 1) 0
  let DV := List.replicate capV 0
  let DEO := List.replicate (nC + 1) 0
  let DE := List.replicate capE 0
  let DF := List.replicate nC 0
  have hfPO : Assn.free pPO (nC + 1) = Assn.list pPO DPO := rfl
  have hfP : Assn.free pP capP = Assn.list pP (csrFlatPref fP 0 ++ DP.drop (start fP 0)) := by
    simp [Assn.free, csrFlatPref, start, DP]
  have hfVO : Assn.free pVO (nC + 1) = Assn.list pVO DVO := rfl
  have hfV : Assn.free pV capV = Assn.list pV (csrFlatPref fV 0 ++ DV.drop (start fV 0)) := by
    simp [Assn.free, csrFlatPref, start, DV]
  have hfEO : Assn.free pEO (nC + 1) = Assn.list pEO DEO := rfl
  have hfE : Assn.free pE capE = Assn.list pE (csrFlatPref fE 0 ++ DE.drop (start fE 0)) := by
    simp [Assn.free, csrFlatPref, start, DE]
  have hfF : Assn.free pF nC = Assn.list pF ((R0.cells.map Cell.face).take 0 ++ DF.drop 0) := by
    simp [Assn.free, DF]
  have hfEC : Assn.free pEC mC = Assn.list pEC (edgeToCellPrefix R0.cells mC 0) := rfl
  sep_apply hfPO; sep_apply hfP; sep_apply hfVO; sep_apply hfV
  sep_apply hfEO; sep_apply hfE; sep_apply hfF; sep_apply hfEC
  sep_step; subst f0; rw [hF0_get]
  sep_step; subst pos
  sep_step; subst nC_1; rw [hnC_get]
  sep_step; try subst pos
  have hsetPO0 : DPO.set 0 0 = csrOffPref fP 0 ++ DPO.drop 1 := by
    have h := list_set_pref_at (D := DPO) (pref := []) (i := 0) (v := 0) rfl (by simp [DPO])
    simpa [csrOffPref, offsets, start] using h
  have hsetVO0 : DVO.set 0 0 = csrOffPref fV 0 ++ DVO.drop 1 := by
    have h := list_set_pref_at (D := DVO) (pref := []) (i := 0) (v := 0) rfl (by simp [DVO])
    simpa [csrOffPref, offsets, start] using h
  have hsetEO0 : DEO.set 0 0 = csrOffPref fE 0 ++ DEO.drop 1 := by
    have h := list_set_pref_at (D := DEO) (pref := []) (i := 0) (v := 0) rfl (by simp [DEO])
    simpa [csrOffPref, offsets, start] using h
  sep_step; rw [hsetPO0]
  sep_step; rw [hsetVO0]
  sep_step; rw [hsetEO0]
  have hpos0_eq : 1 + 4 * R_ind.map.F + 1 + 1 = cellEncOffset R_ind 0 := by simp [cellEncOffset]
  rw [hpos0_eq]
  sep_for (fun i =>
    ⟨[pR, pOV, pPO, pP, pVO, pV, pEO, pE, pF, pEC, F0, cellEncOffset R_ind i, nC, i, 0, 0],
     i ≤ nC,
     135 * (totEnc - ((R_ind.cells.take i).flatMap Cell.encode).length) + 25,
     [Assn.list pR R_ind.encode, Assn.list pOV origV,
      Assn.list pPO (csrOffPref fP i ++ DPO.drop (i + 1)),
      Assn.list pP (csrFlatPref fP i ++ DP.drop (start fP i)),
      Assn.list pVO (csrOffPref fV i ++ DVO.drop (i + 1)),
      Assn.list pV (csrFlatPref fV i ++ DV.drop (start fV i)),
      Assn.list pEO (csrOffPref fE i ++ DEO.drop (i + 1)),
      Assn.list pE (csrFlatPref fE i ++ DE.drop (start fE i)),
      Assn.list pF ((R0.cells.map Cell.face).take i ++ DF.drop i),
      Assn.list pEC (edgeToCellPrefix R0.cells mC i)]⟩)
  · have hi : i < nC := by wr_omega
    have hstP_le : start fP (i + 1) ≤ capP := le_trans (start_mono fP (by wr_omega : i + 1 ≤ nC)) hcapP
    have hstV_le : start fV (i + 1) ≤ capV := le_trans (start_mono fV (by wr_omega : i + 1 ≤ nC)) hcapV
    have hstE_le : start fE (i + 1) ≤ capE := le_trans (start_mono fE (by wr_omega : i + 1 ≤ nC)) hcapE
    have hrem_step := cell_enc_rem_step R_ind i hi
    have hrem_le : ((R_ind.cells.take (i + 1)).flatMap Cell.encode).length ≤ totEnc := by
      have hsp : R_ind.cells = R_ind.cells.take (i + 1) ++ R_ind.cells.drop (i + 1) :=
        (List.take_append_drop (i + 1) R_ind.cells).symm
      have : totEnc = ((R_ind.cells.take (i + 1)).flatMap Cell.encode).length +
          ((R_ind.cells.drop (i + 1)).flatMap Cell.encode).length := by
        dsimp only [totEnc]; conv_lhs => rw [hsp]; simp only [List.flatMap_append, List.length_append]
      wr_omega
    have hci_g : R_ind.cells.getD i emptyCell = R_ind.cells[i]'hi := List.getD_eq_getElem _ _ hi
    sep_step from (⟨R_ind, origV, capP, capV, capE, mC, i⟩ : UnpackCellState)
    sep_step -- tmp := 0
    · dsimp only [unpackOneCellCost, unpackCellRelFieldCost, unpackCellEdgeFieldCost,
        copyRelabelSliceCost, copyMarkCellEdgesCost]
      rw [hci_g]; clear * - hrem_step hrem_le; dsimp only at hrem_step; wr_omega
  · have hpos_fin : cellEncOffset R_ind nC = 1 + 4 * F0 + 2 + totEnc := by
      simp [cellEncOffset, F0, nC, totEnc]
    have htakeAll : ((R_ind.cells.take R_ind.cells.length).flatMap Cell.encode).length = totEnc := by
      simp [totEnc]
    have hPO_fin : csrOffPref fP nC ++ DPO.drop (nC + 1) = csrOffPref fP nC := by simp [DPO]
    have hVO_fin : csrOffPref fV nC ++ DVO.drop (nC + 1) = csrOffPref fV nC := by simp [DVO]
    have hEO_fin : csrOffPref fE nC ++ DEO.drop (nC + 1) = csrOffPref fE nC := by simp [DEO]
    have hF_fin : (R0.cells.map Cell.face).take nC ++ DF.drop nC = R0.cells.map Cell.face := by
      simp [DF, hR0_len]
    have hspP : Assn.list pPO (csrOffPref fP nC ++ DPO.drop (nC + 1)) *
        Assn.list pP (csrFlatPref fP nC ++ DP.drop (start fP nC)) =
        Assn.adj pPO pP nC fP * Assn.free (pP + start fP nC) (capP - start fP nC) := by
      rw [hPO_fin, csrOffPref_eq_offsets, Assn.list_append, csrFlatPref_length, csrFlatPref_eq_targets,
          List.drop_replicate, ← mul_assoc]; rfl
    have hspV : Assn.list pVO (csrOffPref fV nC ++ DVO.drop (nC + 1)) *
        Assn.list pV (csrFlatPref fV nC ++ DV.drop (start fV nC)) =
        Assn.adj pVO pV nC fV * Assn.free (pV + start fV nC) (capV - start fV nC) := by
      rw [hVO_fin, csrOffPref_eq_offsets, Assn.list_append, csrFlatPref_length, csrFlatPref_eq_targets,
          List.drop_replicate, ← mul_assoc]; rfl
    have hspE : Assn.list pEO (csrOffPref fE nC ++ DEO.drop (nC + 1)) *
        Assn.list pE (csrFlatPref fE nC ++ DE.drop (start fE nC)) =
        Assn.adj pEO pE nC fE * Assn.free (pE + start fE nC) (capE - start fE nC) := by
      rw [hEO_fin, csrOffPref_eq_offsets, Assn.list_append, csrFlatPref_length, csrFlatPref_eq_targets,
          List.drop_replicate, ← mul_assoc]; rfl
    rw [hpos_fin, hF_fin]
    sep_step; subst ctr; rw [hctr_get]
    sep_apply hspP; sep_apply hspV; sep_apply hspE
    sep_step -- return ctr
  · have htake0 : ((R_ind.cells.take 0).flatMap Cell.encode).length = 0 := rfl
    have hnC_le : 4 * R_ind.cells.length ≤ totEnc := flatMap_cell_encode_ge_four_mul R_ind.cells
    rw [htake0]; dsimp only [totEnc] at htot_le hnC_le; clear * - htot_le hnC_le; wr_omega

end MinorDecomp.Wall
