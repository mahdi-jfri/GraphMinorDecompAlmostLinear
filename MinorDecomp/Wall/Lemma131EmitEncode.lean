module

public import MinorDecomp.Wall.Lemma131Math
public import MinorDecomp.Wall.Lemma131MapTables
import MinorDecomp.Wram.FastArithHook

/-!
# Reusable Word-RAM Encoding Emitters for Lemma 13.1

Deterministic linear-time Word-RAM procedures that serialize `NodeMap`, `Cell`, and `encList`
slices into flat output buffers (for `R_sph.encode`, `S_work.encode`, and `R_work.encode` in
Lemma 13.1, Section 13):

- `emitSlice`: writes `encList ((src.drop off).take len)` at `out + pos` (`O(len + 1)`).
- `emitRelabelSlice`: writes `encList (((src.drop off).take len).map (fun v => relab.getD v 0))`
  at `out + pos` (`O(len + 1)`).
- `emitNodeMap` / `emitNodeMapRelabel`: writes `M.encode` (resp. `(M.relabelNodes f).encode`)
  at `out + pos` when every flag of `M` is labeled (`O(M.F + 1)`).
- `emitCell` / `emitCellRelabel`: writes `Cell.encode` (with optional vertex relabeling on
  `ports` and `verts`) at `out + pos` (`O(|ports| + |verts| + |edges| + 1)`).
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 1. Pure Slice & Encoding Helpers -/

public lemma list_set_pref_at_emit {D pref : List ℕ} {i v : ℕ}
    (hp : pref.length = i) (hi : i < D.length) :
    (pref ++ D.drop i).set i v = (pref ++ [v]) ++ D.drop (i + 1) := by
  rw [List.set_append, ite_eq_right (by wr_omega), hp, Nat.sub_self, List.append_assoc]
  congr 1
  rw [← List.cons_getElem_drop_succ (h := hi), List.set_cons_zero]; rfl

public lemma nodeMap_encode_eq_tables (M : NodeMap)
    (hsome : ∀ z : Fin M.F, ∃ v, M.lab z = some v) :
    M.encode =
      [M.F] ++ mapT0Table M.toMap ++ mapT1Table M.toMap ++ mapT2Table M.toMap ++
        (nodeMapLabTable M).map (· + 1) := by
  have hfn : ∀ (f : Fin M.F → ℕ), List.ofFn f = (List.finRange M.F).map f := fun f => by
    apply List.ext_getElem <;> simp
  unfold NodeMap.encode Map.encode
  simp only [List.cons_append, List.nil_append, List.append_assoc, hfn, mapT0Table, mapT1Table,
    mapT2Table, nodeMapLabTable, List.map_map]
  congr 4
  apply List.map_congr_left
  intro z _
  obtain ⟨v, hv⟩ := hsome z
  simp [Function.comp_apply, labCode, hv]

public lemma nodeMap_relabel_encode_eq_tables (M : NodeMap) (relab : List ℕ)
    (hsome : ∀ z : Fin M.F, ∃ v, M.lab z = some v) :
    (M.relabelNodes (fun v => relab.getD v 0)).encode =
      [M.F] ++ mapT0Table M.toMap ++ mapT1Table M.toMap ++ mapT2Table M.toMap ++
        (nodeMapLabTable M).map (fun v => relab.getD v 0 + 1) := by
  have hsome' : ∀ z : Fin (M.relabelNodes (fun v => relab.getD v 0)).F,
      ∃ v, (M.relabelNodes (fun v => relab.getD v 0)).lab z = some v := fun z => by
    obtain ⟨v, hv⟩ := hsome z
    exact ⟨relab.getD v 0, by simp [NodeMap.relabelNodes, hv]⟩
  rw [nodeMap_encode_eq_tables _ hsome']
  have h0 : mapT0Table (M.relabelNodes (fun v => relab.getD v 0)).toMap = mapT0Table M.toMap := rfl
  have h1 : mapT1Table (M.relabelNodes (fun v => relab.getD v 0)).toMap = mapT1Table M.toMap := rfl
  have h2 : mapT2Table (M.relabelNodes (fun v => relab.getD v 0)).toMap = mapT2Table M.toMap := rfl
  rw [h0, h1, h2]
  congr 1
  apply List.ext_getElem
  · simp [nodeMapLabTable, NodeMap.relabelNodes]
  · intro i h1 h2
    have hi : i < M.F := by simpa [nodeMapLabTable] using h2
    obtain ⟨v, hv⟩ := hsome ⟨i, hi⟩
    simp only [List.getElem_map, nodeMapLabTable, List.getElem_finRange]
    change ((M.lab ⟨i, hi⟩).map (fun v => relab.getD v 0)).getD 0 + 1 = relab.getD ((M.lab ⟨i, hi⟩).getD 0) 0 + 1
    rw [hv]; rfl

/-! ## 2. `emitSlice`: Emit `encList ((src.drop off).take len)` -/

@[expose] public section

/-- Write `len` followed by `src[off .. off + len - 1]` at `out + pos`, returning `pos + len + 1`. -/
wram_def emitSlice (src, off, len, out, pos) {
  mem[out + pos] := len
  pos := pos + 1
  for t in 0 .. len {
    x := mem[src + off + t]
    mem[out + pos + t] := x
  }
  pos := pos + len
  return pos
}

def emitSliceSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (src, off, len, pref, rem) args =>
    ⨆ (pSrc : ℕ) (pOut : ℕ),
      ⌜args = [pSrc, off, len, pOut, pref.length] ∧
        off + len ≤ src.length ∧ len + 1 ≤ rem ∧
        pSrc + src.length < 2 ^ w ∧ pOut + pref.length + rem < 2 ^ w⌝ *
      Assn.list pSrc src *
      Assn.list pOut pref * Assn.free (pOut + pref.length) rem
  post := fun (src, off, len, pref, rem) args ret =>
    let sl := (src.drop off).take len
    ⨆ (pSrc : ℕ) (pOut : ℕ),
      ⌜args = [pSrc, off, len, pOut, pref.length] ∧ ret = pref.length + len + 1⌝ *
      Assn.list pSrc src *
      Assn.list pOut (pref ++ encList sl) * Assn.free (pOut + (pref.length + len + 1)) (rem - (len + 1))

def emitSliceCost (len : ℕ) : ℕ := 45 * len + 35

end

public theorem emitSlice_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some emitSlice) :
    Meets w p f ((emitSliceSpec w).withCost fun x _ => emitSliceCost x.2.2.1) := by
  sep_enter ⟨src, off, len, pref, rem⟩ with hsrc hrem hpSrc hpOut
  dsimp only [emitSliceCost]
  have hsp : Assn.free (pOut + pref.length) rem =
      (pOut + pref.length ↦ 0) * Assn.list (pOut + pref.length + 1) (List.replicate len 0) *
      Assn.free (pOut + (pref.length + len + 1)) (rem - (len + 1)) := by
    have h1 := Assn.free_add' (pOut + pref.length) 1 (rem - 1)
    rw [show 1 + (rem - 1) = rem by wr_omega, Assn.free_succ, Assn.free_zero, mul_one] at h1
    have h2 := Assn.free_add (pOut + pref.length + 1) len (rem - (len + 1))
    rw [show len + (rem - (len + 1)) = rem - 1 by wr_omega] at h2
    rw [h1, h2, ← mul_assoc, show pOut + pref.length + 1 + len = pOut + (pref.length + len + 1) by wr_omega]
  sep_apply hsp
  sep_step -- mem[out + pos] := len
  sep_step -- pos := pos + 1
  let D := List.replicate len 0
  let slPref (k : ℕ) := (src.drop off).take k
  have hDlen : D.length = len := List.length_replicate
  have hinit : Assn.list (pOut + pref.length + 1) (List.replicate len 0) =
      Assn.list (pOut + pref.length + 1) (slPref 0 ++ D.drop 0) := by simp [slPref, D]
  sep_apply hinit
  sep_for (fun t (x_t : ℕ) =>
    ⟨[pSrc, off, len, pOut, pref.length + 1, t, x_t],
     t ≤ len,
     30 * (len - t) + 15,
     [Assn.list pSrc src, Assn.list pOut pref, (pOut + pref.length ↦ len),
      Assn.list (pOut + pref.length + 1) (slPref t ++ D.drop t),
      Assn.free (pOut + (pref.length + len + 1)) (rem - (len + 1))]⟩) with x_t
  · have ht : t < len := by wr_omega
    have hcur_l : (slPref t ++ D.drop t).length = len := by simp [slPref, hDlen]; wr_omega
    have hset : (slPref t ++ D.drop t).set t (src[off + t]'(by wr_omega)) =
        slPref (t + 1) ++ D.drop (t + 1) := by
      have h1 := list_set_pref_at_emit (D := D) (pref := slPref t) (i := t) (v := src[off + t]'(by wr_omega))
        (by simp [slPref]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [h1]; congr 1
      simp only [slPref]
      rw [List.take_succ_eq_append_getElem (by simp; wr_omega)]
      simp [List.getElem_drop]
    sep_step; try subst x
    sep_step
  · have hfin : slPref len ++ D.drop len = (src.drop off).take len := by simp [slPref, D]
    have hjoin : Assn.list pOut pref * (pOut + pref.length ↦ len) *
        Assn.list (pOut + pref.length + 1) ((src.drop off).take len) =
        Assn.list pOut (pref ++ encList ((src.drop off).take len)) := by
      have hsl : ((src.drop off).take len).length = len := by simp; wr_omega
      rw [show encList ((src.drop off).take len) = [len] ++ (src.drop off).take len by
        simp [encList, hsl]]
      rw [← List.append_assoc, Assn.list_append, Assn.list_append]
      simp [Assn.list_cons, Assn.list_nil, Nat.add_assoc]
    rw [hfin]
    sep_apply hjoin
    sep_step -- pos := pos + len
    sep_step

/-! ## 3. `emitRelabelSlice`: Emit `encList (((src.drop off).take len).map relab)` -/

@[expose] public section

/-- Write `len` followed by `relab[src[off .. off + len - 1]]` at `out + pos`, returning `pos + len + 1`. -/
wram_def emitRelabelSlice (src, off, len, relab, out, pos) {
  mem[out + pos] := len
  pos := pos + 1
  for t in 0 .. len {
    x := mem[src + off + t]
    y := mem[relab + x]
    mem[out + pos + t] := y
  }
  pos := pos + len
  return pos
}

structure EmitRelabInput where
  src : List ℕ
  off : ℕ
  len : ℕ
  relab : List ℕ
  pref : List ℕ
  rem : ℕ

def emitRelabelSliceSpec (w : ℕ) : Spec EmitRelabInput where
  pre := fun s args =>
    ⨆ (pSrc : ℕ) (pRel : ℕ) (pOut : ℕ),
      ⌜args = [pSrc, s.off, s.len, pRel, pOut, s.pref.length] ∧
        s.off + s.len ≤ s.src.length ∧ s.len + 1 ≤ s.rem ∧
        (∀ t < s.len, s.src.getD (s.off + t) 0 < s.relab.length) ∧
        pSrc + s.src.length < 2 ^ w ∧ pRel + s.relab.length < 2 ^ w ∧
        pOut + s.pref.length + s.rem < 2 ^ w⌝ *
      Assn.list pSrc s.src * Assn.list pRel s.relab *
      Assn.list pOut s.pref * Assn.free (pOut + s.pref.length) s.rem
  post := fun s args ret =>
    let sl := ((s.src.drop s.off).take s.len).map (fun v => s.relab.getD v 0)
    ⨆ (pSrc : ℕ) (pRel : ℕ) (pOut : ℕ),
      ⌜args = [pSrc, s.off, s.len, pRel, pOut, s.pref.length] ∧ ret = s.pref.length + s.len + 1⌝ *
      Assn.list pSrc s.src * Assn.list pRel s.relab *
      Assn.list pOut (s.pref ++ encList sl) * Assn.free (pOut + (s.pref.length + s.len + 1)) (s.rem - (s.len + 1))

def emitRelabelSliceCost (len : ℕ) : ℕ := 55 * len + 35

end

public theorem emitRelabelSlice_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some emitRelabelSlice) :
    Meets w p f ((emitRelabelSliceSpec w).withCost fun s _ => emitRelabelSliceCost s.len) := by
  sep_enter s with hsrc hrem hrelLt hpSrc hpRel hpOut
  rcases s with ⟨src, off, len, relab, pref, rem⟩
  dsimp only [emitRelabelSliceCost] at *
  have hsp : Assn.free (pOut + pref.length) rem =
      (pOut + pref.length ↦ 0) * Assn.list (pOut + pref.length + 1) (List.replicate len 0) *
      Assn.free (pOut + (pref.length + len + 1)) (rem - (len + 1)) := by
    have h1 := Assn.free_add' (pOut + pref.length) 1 (rem - 1)
    rw [show 1 + (rem - 1) = rem by wr_omega, Assn.free_succ, Assn.free_zero, mul_one] at h1
    have h2 := Assn.free_add (pOut + pref.length + 1) len (rem - (len + 1))
    rw [show len + (rem - (len + 1)) = rem - 1 by wr_omega] at h2
    rw [h1, h2, ← mul_assoc, show pOut + pref.length + 1 + len = pOut + (pref.length + len + 1) by wr_omega]
  sep_apply hsp
  sep_step -- mem[out + pos] := len
  sep_step; try subst pos -- pos := pos + 1
  let D := List.replicate len 0
  let slPref (k : ℕ) := ((src.drop off).take k).map (fun v => relab.getD v 0)
  have hDlen : D.length = len := List.length_replicate
  have hinit : Assn.list (pOut + pref.length + 1) (List.replicate len 0) =
      Assn.list (pOut + pref.length + 1) (slPref 0 ++ D.drop 0) := by simp [slPref, D]
  sep_apply hinit
  sep_for (fun t (st : ℕ × ℕ) =>
    ⟨[pSrc, off, len, pRel, pOut, pref.length + 1, t, st.1, st.2],
     t ≤ len,
     40 * (len - t) + 15,
     [Assn.list pSrc src, Assn.list pRel relab, Assn.list pOut pref, (pOut + pref.length ↦ len),
      Assn.list (pOut + pref.length + 1) (slPref t ++ D.drop t),
      Assn.free (pOut + (pref.length + len + 1)) (rem - (len + 1))]⟩) with st
  · have ht : t < len := by wr_omega
    have hcur_l : (slPref t ++ D.drop t).length = len := by simp [slPref, hDlen]; wr_omega
    have hx_lt : src[off + t]'(by wr_omega) < relab.length := by
      rw [← List.getD_eq_getElem src 0 (by wr_omega)]; exact hrelLt t ht
    have hy_g : relab[src[off + t]'(by wr_omega)]'hx_lt = relab.getD (src[off + t]'(by wr_omega)) 0 :=
      (List.getD_eq_getElem _ _ hx_lt).symm
    have hset : (slPref t ++ D.drop t).set t (relab.getD (src[off + t]'(by wr_omega)) 0) =
        slPref (t + 1) ++ D.drop (t + 1) := by
      have h1 := list_set_pref_at_emit (D := D) (pref := slPref t) (i := t)
        (v := relab.getD (src[off + t]'(by wr_omega)) 0) (by simp [slPref]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [h1]; congr 1
      simp only [slPref]
      rw [List.take_succ_eq_append_getElem (by simp; wr_omega), List.map_append, List.map_singleton]
      simp [List.getElem_drop]
    sep_step; try subst x
    sep_step; (try subst y); rw [hy_g]
    sep_step
  · have hfin : slPref len ++ D.drop len = ((src.drop off).take len).map (fun v => relab.getD v 0) := by
      simp [slPref, D]
    have hjoin : Assn.list pOut pref * (pOut + pref.length ↦ len) *
        Assn.list (pOut + pref.length + 1) (((src.drop off).take len).map (fun v => relab.getD v 0)) =
        Assn.list pOut (pref ++ encList (((src.drop off).take len).map (fun v => relab.getD v 0))) := by
      have hsl : (((src.drop off).take len).map (fun v => relab.getD v 0)).length = len := by simp; wr_omega
      rw [show encList (((src.drop off).take len).map (fun v => relab.getD v 0)) =
        [len] ++ ((src.drop off).take len).map (fun v => relab.getD v 0) by simp [encList]; wr_omega]
      rw [← List.append_assoc, Assn.list_append, Assn.list_append]
      simp [Assn.list_cons, Assn.list_nil, Nat.add_assoc]
    rw [hfin]
    sep_apply hjoin
    sep_step -- pos := pos + len
    sep_step

/-! ## 4. `emitNodeMap` & `emitNodeMapRelabel`: Emit `M.encode` in `O(M.F + 1)` -/

@[expose] public section

/-- Write `M.encode` (from `t0, t1, t2, lab`, encoding each `v` as `v + 1`) at `out + pos`,
returning `pos + 1 + 4 * F`. -/
wram_def emitNodeMap (t0Ptr, t1Ptr, t2Ptr, labPtr, F, out, pos) {
  mem[out + pos] := F
  b0 := pos + 1
  b1 := b0 + F
  b2 := b1 + F
  b3 := b2 + F
  for z in 0 .. F {
    a0 := mem[t0Ptr + z]; mem[out + b0 + z] := a0
    a1 := mem[t1Ptr + z]; mem[out + b1 + z] := a1
    a2 := mem[t2Ptr + z]; mem[out + b2 + z] := a2
    lv := mem[labPtr + z]; lc := lv + 1; mem[out + b3 + z] := lc
  }
  res := b3 + F
  return res
}

def emitNodeMapSpec (w : ℕ) : Spec (NodeMap × List ℕ × ℕ) where
  pre := fun (M, pref, rem) args =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pOut : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, M.F, pOut, pref.length] ∧
        (∀ z : Fin M.F, ∃ v, M.lab z = some v ∧ v + 1 < 2 ^ w) ∧
        1 + 4 * M.F ≤ rem ∧
        pT0 + M.F < 2 ^ w ∧ pT1 + M.F < 2 ^ w ∧ pT2 + M.F < 2 ^ w ∧ pLab + M.F < 2 ^ w ∧
        pOut + pref.length + rem < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table M.toMap) * Assn.list pT1 (mapT1Table M.toMap) *
      Assn.list pT2 (mapT2Table M.toMap) * Assn.list pLab (nodeMapLabTable M) *
      Assn.list pOut pref * Assn.free (pOut + pref.length) rem
  post := fun (M, pref, rem) args ret =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pOut : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, M.F, pOut, pref.length] ∧ ret = pref.length + 1 + 4 * M.F⌝ *
      Assn.list pT0 (mapT0Table M.toMap) * Assn.list pT1 (mapT1Table M.toMap) *
      Assn.list pT2 (mapT2Table M.toMap) * Assn.list pLab (nodeMapLabTable M) *
      Assn.list pOut (pref ++ M.encode) * Assn.free (pOut + (pref.length + 1 + 4 * M.F)) (rem - (1 + 4 * M.F))

def emitNodeMapCost (F : ℕ) : ℕ := 145 * F + 60

end

private lemma free_split_map4 (pOut n F rem : ℕ) (hrem : 1 + 4 * F ≤ rem) :
    let D := List.replicate F 0
    Assn.free (pOut + n) rem =
      (pOut + n ↦ 0) * Assn.list (pOut + (n + 1)) D * Assn.list (pOut + (n + 1 + F)) D *
      Assn.list (pOut + (n + 1 + F + F)) D * Assn.list (pOut + (n + 1 + F + F + F)) D *
      Assn.free (pOut + (n + 1 + 4 * F)) (rem - (1 + 4 * F)) := by
  intro D
  have h1 := Assn.free_add' (pOut + n) 1 (rem - 1)
  rw [show 1 + (rem - 1) = rem by wr_omega, Assn.free_succ, Assn.free_zero, mul_one] at h1
  have h2 := Assn.free_add (pOut + (n + 1)) F (rem - (1 + F))
  rw [show F + (rem - (1 + F)) = rem - 1 by wr_omega] at h2
  have h3 := Assn.free_add (pOut + (n + 1 + F)) F (rem - (1 + 2 * F))
  rw [show F + (rem - (1 + 2 * F)) = rem - (1 + F) by wr_omega] at h3
  have h4 := Assn.free_add (pOut + (n + 1 + F + F)) F (rem - (1 + 3 * F))
  rw [show F + (rem - (1 + 3 * F)) = rem - (1 + 2 * F) by wr_omega] at h4
  have h5 := Assn.free_add (pOut + (n + 1 + F + F + F)) F (rem - (1 + 4 * F))
  rw [show F + (rem - (1 + 4 * F)) = rem - (1 + 3 * F) by wr_omega] at h5
  rw [h1, show pOut + n + 1 = pOut + (n + 1) by wr_omega, h2,
      show pOut + (n + 1) + F = pOut + (n + 1 + F) by wr_omega, h3,
      show pOut + (n + 1 + F) + F = pOut + (n + 1 + F + F) by wr_omega, h4,
      show pOut + (n + 1 + F + F) + F = pOut + (n + 1 + F + F + F) by wr_omega, h5,
      show pOut + (n + 1 + F + F + F) + F = pOut + (n + 1 + 4 * F) by wr_omega]
  simp only [D, mul_assoc]

public theorem emitNodeMap_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some emitNodeMap) :
    Meets w p f ((emitNodeMapSpec w).withCost fun x _ => emitNodeMapCost x.1.F) := by
  sep_enter ⟨M, pref, rem⟩ with hsome hrem hpT0 hpT1 hpT2 hpLab hpOut
  dsimp only [emitNodeMapCost]
  let F := M.F
  let D := List.replicate F 0
  have hDlen : D.length = F := List.length_replicate
  have hT0_l : (mapT0Table M.toMap).length = F := mapT0Table_length M.toMap
  have hT1_l : (mapT1Table M.toMap).length = F := mapT1Table_length M.toMap
  have hT2_l : (mapT2Table M.toMap).length = F := mapT2Table_length M.toMap
  have hLab_l : (nodeMapLabTable M).length = F := nodeMapLabTable_length M
  sep_apply free_split_map4 pOut pref.length F rem hrem
  sep_step -- mem[out + pos] := F
  sep_step; try subst b0
  sep_step; try subst b1
  sep_step; try subst b2
  sep_step; try subst b3
  let t0P (k : ℕ) := (mapT0Table M.toMap).take k ++ D.drop k
  let t1P (k : ℕ) := (mapT1Table M.toMap).take k ++ D.drop k
  let t2P (k : ℕ) := (mapT2Table M.toMap).take k ++ D.drop k
  let lP (k : ℕ) := ((nodeMapLabTable M).map (· + 1)).take k ++ D.drop k
  have hinit0 : Assn.list (pOut + (pref.length + 1)) D = Assn.list (pOut + (pref.length + 1)) (t0P 0) := by simp [t0P]
  have hinit1 : Assn.list (pOut + (pref.length + 1 + F)) D = Assn.list (pOut + (pref.length + 1 + F)) (t1P 0) := by simp [t1P]
  have hinit2 : Assn.list (pOut + (pref.length + 1 + F + F)) D = Assn.list (pOut + (pref.length + 1 + F + F)) (t2P 0) := by simp [t2P]
  have hinit3 : Assn.list (pOut + (pref.length + 1 + F + F + F)) D = Assn.list (pOut + (pref.length + 1 + F + F + F)) (lP 0) := by simp [lP]
  sep_apply hinit0; sep_apply hinit1; sep_apply hinit2; sep_apply hinit3
  sep_for (fun z (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pT0, pT1, pT2, pLab, F, pOut, pref.length, pref.length + 1, pref.length + 1 + F,
      pref.length + 1 + F + F, pref.length + 1 + F + F + F, z,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2, 0],
     z ≤ F,
     125 * (F - z) + 18,
     [Assn.list pT0 (mapT0Table M.toMap), Assn.list pT1 (mapT1Table M.toMap),
      Assn.list pT2 (mapT2Table M.toMap), Assn.list pLab (nodeMapLabTable M),
      Assn.list pOut pref, (pOut + pref.length ↦ F),
      Assn.list (pOut + (pref.length + 1)) (t0P z),
      Assn.list (pOut + (pref.length + 1 + F)) (t1P z),
      Assn.list (pOut + (pref.length + 1 + F + F)) (t2P z),
      Assn.list (pOut + (pref.length + 1 + F + F + F)) (lP z),
      Assn.free (pOut + (pref.length + 1 + 4 * F)) (rem - (1 + 4 * F))]⟩) with st
  · have hz : z < F := by wr_omega
    obtain ⟨vz, hvz_eq, hvz_w⟩ := hsome ⟨z, hz⟩
    have hlab_z : (nodeMapLabTable M)[z]'(by rw [hLab_l]; exact hz) = vz := by
      simp [nodeMapLabTable, hvz_eq]
    have h0l : (t0P z).length = F := by simp [t0P, hT0_l, hDlen]; wr_omega
    have h1l : (t1P z).length = F := by simp [t1P, hT1_l, hDlen]; wr_omega
    have h2l : (t2P z).length = F := by simp [t2P, hT2_l, hDlen]; wr_omega
    have h3l : (lP z).length = F := by simp [lP, hLab_l, hDlen]; wr_omega
    have hset0 : (t0P z).set z ((mapT0Table M.toMap)[z]'(by rw [hT0_l]; exact hz)) = t0P (z + 1) := by
      have h1 := list_set_pref_at_emit (D := D) (pref := (mapT0Table M.toMap).take z) (i := z)
        (v := (mapT0Table M.toMap)[z]'(by rw [hT0_l]; exact hz)) (by simp [hT0_l]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [show t0P z = _ from rfl, h1]; congr 1; rw [List.take_succ_eq_append_getElem]
    have hset1 : (t1P z).set z ((mapT1Table M.toMap)[z]'(by rw [hT1_l]; exact hz)) = t1P (z + 1) := by
      have h1 := list_set_pref_at_emit (D := D) (pref := (mapT1Table M.toMap).take z) (i := z)
        (v := (mapT1Table M.toMap)[z]'(by rw [hT1_l]; exact hz)) (by simp [hT1_l]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [show t1P z = _ from rfl, h1]; congr 1; rw [List.take_succ_eq_append_getElem]
    have hset2 : (t2P z).set z ((mapT2Table M.toMap)[z]'(by rw [hT2_l]; exact hz)) = t2P (z + 1) := by
      have h1 := list_set_pref_at_emit (D := D) (pref := (mapT2Table M.toMap).take z) (i := z)
        (v := (mapT2Table M.toMap)[z]'(by rw [hT2_l]; exact hz)) (by simp [hT2_l]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [show t2P z = _ from rfl, h1]; congr 1; rw [List.take_succ_eq_append_getElem]
    have hset3 : (lP z).set z (vz + 1) = lP (z + 1) := by
      have h1 := list_set_pref_at_emit (D := D) (pref := ((nodeMapLabTable M).map (· + 1)).take z) (i := z)
        (v := vz + 1) (by simp [hLab_l]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [show lP z = _ from rfl, h1]; congr 1
      rw [List.take_succ_eq_append_getElem (by simp [hLab_l]; exact hz)]
      simp [hlab_z]
    sep_step; try subst a0
    sep_step; rw [hset0]
    sep_step; try subst a1
    sep_step; rw [hset1]
    sep_step; try subst a2
    sep_step; rw [hset2]
    sep_step; (try subst lv); rw [hlab_z]
    sep_step
    sep_step
  · have hfin0 : t0P F = mapT0Table M.toMap := by simp [t0P, hT0_l, D]
    have hfin1 : t1P F = mapT1Table M.toMap := by simp [t1P, hT1_l, D]
    have hfin2 : t2P F = mapT2Table M.toMap := by simp [t2P, hT2_l, D]
    have hfin3 : lP F = (nodeMapLabTable M).map (· + 1) := by simp [lP, hLab_l, D]
    have hjoin : Assn.list pOut pref * (pOut + pref.length ↦ F) *
        Assn.list (pOut + (pref.length + 1)) (mapT0Table M.toMap) *
        Assn.list (pOut + (pref.length + 1 + F)) (mapT1Table M.toMap) *
        Assn.list (pOut + (pref.length + 1 + F + F)) (mapT2Table M.toMap) *
        Assn.list (pOut + (pref.length + 1 + F + F + F)) ((nodeMapLabTable M).map (· + 1)) =
        Assn.list pOut (pref ++ M.encode) := by
      rw [nodeMap_encode_eq_tables M (fun z => let ⟨v, hv, _⟩ := hsome z; ⟨v, hv⟩)]
      simp only [← List.append_assoc, Assn.list_append, Assn.list_cons, Assn.list_nil, mul_one,
        hT0_l, hT1_l, hT2_l, List.length_append, List.length_cons, List.length_nil, F]
    rw [hfin0, hfin1, hfin2, hfin3]
    sep_apply hjoin
    sep_step; try subst res
    sep_step

@[expose] public section

/-- Write `(M.relabelNodes (fun v => relab.getD v 0)).encode` at `out + pos`, returning
`pos + 1 + 4 * F`. -/
wram_def emitNodeMapRelabel (t0Ptr, t1Ptr, t2Ptr, labPtr, F, relab, out, pos) {
  mem[out + pos] := F
  b0 := pos + 1
  b1 := b0 + F
  b2 := b1 + F
  b3 := b2 + F
  for z in 0 .. F {
    a0 := mem[t0Ptr + z]; mem[out + b0 + z] := a0
    a1 := mem[t1Ptr + z]; mem[out + b1 + z] := a1
    a2 := mem[t2Ptr + z]; mem[out + b2 + z] := a2
    lv := mem[labPtr + z]; rv := mem[relab + lv]; lc := rv + 1; mem[out + b3 + z] := lc
  }
  res := b3 + F
  return res
}

def emitNodeMapRelabelSpec (w : ℕ) : Spec (NodeMap × List ℕ × List ℕ × ℕ) where
  pre := fun (M, relab, pref, rem) args =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pRel : ℕ) (pOut : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, M.F, pRel, pOut, pref.length] ∧
        (∀ z : Fin M.F, ∃ v, M.lab z = some v ∧ v < relab.length ∧ relab.getD v 0 + 1 < 2 ^ w) ∧
        1 + 4 * M.F ≤ rem ∧
        pT0 + M.F < 2 ^ w ∧ pT1 + M.F < 2 ^ w ∧ pT2 + M.F < 2 ^ w ∧ pLab + M.F < 2 ^ w ∧
        pRel + relab.length < 2 ^ w ∧ pOut + pref.length + rem < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table M.toMap) * Assn.list pT1 (mapT1Table M.toMap) *
      Assn.list pT2 (mapT2Table M.toMap) * Assn.list pLab (nodeMapLabTable M) *
      Assn.list pRel relab * Assn.list pOut pref * Assn.free (pOut + pref.length) rem
  post := fun (M, relab, pref, rem) args ret =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pRel : ℕ) (pOut : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, M.F, pRel, pOut, pref.length] ∧ ret = pref.length + 1 + 4 * M.F⌝ *
      Assn.list pT0 (mapT0Table M.toMap) * Assn.list pT1 (mapT1Table M.toMap) *
      Assn.list pT2 (mapT2Table M.toMap) * Assn.list pLab (nodeMapLabTable M) *
      Assn.list pRel relab *
      Assn.list pOut (pref ++ (M.relabelNodes (fun v => relab.getD v 0)).encode) *
      Assn.free (pOut + (pref.length + 1 + 4 * M.F)) (rem - (1 + 4 * M.F))

def emitNodeMapRelabelCost (F : ℕ) : ℕ := 160 * F + 60

end

public theorem emitNodeMapRelabel_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some emitNodeMapRelabel) :
    Meets w p f ((emitNodeMapRelabelSpec w).withCost fun x _ => emitNodeMapRelabelCost x.1.F) := by
  sep_enter ⟨M, relab, pref, rem⟩ with hsome hrem hpT0 hpT1 hpT2 hpLab hpRel hpOut
  dsimp only [emitNodeMapRelabelCost]
  let F := M.F
  let D := List.replicate F 0
  have hDlen : D.length = F := List.length_replicate
  have hT0_l : (mapT0Table M.toMap).length = F := mapT0Table_length M.toMap
  have hT1_l : (mapT1Table M.toMap).length = F := mapT1Table_length M.toMap
  have hT2_l : (mapT2Table M.toMap).length = F := mapT2Table_length M.toMap
  have hLab_l : (nodeMapLabTable M).length = F := nodeMapLabTable_length M
  sep_apply free_split_map4 pOut pref.length F rem hrem
  sep_step -- mem[out + pos] := F
  sep_step; try subst b0
  sep_step; try subst b1
  sep_step; try subst b2
  sep_step; try subst b3
  let t0P (k : ℕ) := (mapT0Table M.toMap).take k ++ D.drop k
  let t1P (k : ℕ) := (mapT1Table M.toMap).take k ++ D.drop k
  let t2P (k : ℕ) := (mapT2Table M.toMap).take k ++ D.drop k
  let lP (k : ℕ) := ((nodeMapLabTable M).map (fun v => relab.getD v 0 + 1)).take k ++ D.drop k
  have hinit0 : Assn.list (pOut + (pref.length + 1)) D = Assn.list (pOut + (pref.length + 1)) (t0P 0) := by simp [t0P]
  have hinit1 : Assn.list (pOut + (pref.length + 1 + F)) D = Assn.list (pOut + (pref.length + 1 + F)) (t1P 0) := by simp [t1P]
  have hinit2 : Assn.list (pOut + (pref.length + 1 + F + F)) D = Assn.list (pOut + (pref.length + 1 + F + F)) (t2P 0) := by simp [t2P]
  have hinit3 : Assn.list (pOut + (pref.length + 1 + F + F + F)) D = Assn.list (pOut + (pref.length + 1 + F + F + F)) (lP 0) := by simp [lP]
  sep_apply hinit0; sep_apply hinit1; sep_apply hinit2; sep_apply hinit3
  sep_for (fun z (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pT0, pT1, pT2, pLab, F, pRel, pOut, pref.length, pref.length + 1, pref.length + 1 + F,
      pref.length + 1 + F + F, pref.length + 1 + F + F + F, z,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2, 0],
     z ≤ F,
     140 * (F - z) + 18,
     [Assn.list pT0 (mapT0Table M.toMap), Assn.list pT1 (mapT1Table M.toMap),
      Assn.list pT2 (mapT2Table M.toMap), Assn.list pLab (nodeMapLabTable M),
      Assn.list pRel relab, Assn.list pOut pref, (pOut + pref.length ↦ F),
      Assn.list (pOut + (pref.length + 1)) (t0P z),
      Assn.list (pOut + (pref.length + 1 + F)) (t1P z),
      Assn.list (pOut + (pref.length + 1 + F + F)) (t2P z),
      Assn.list (pOut + (pref.length + 1 + F + F + F)) (lP z),
      Assn.free (pOut + (pref.length + 1 + 4 * F)) (rem - (1 + 4 * F))]⟩) with st
  · have hz : z < F := by wr_omega
    obtain ⟨vz, hvz_eq, hvz_lt, hvz_w⟩ := hsome ⟨z, hz⟩
    have hlab_z : (nodeMapLabTable M)[z]'(by rw [hLab_l]; exact hz) = vz := by
      simp [nodeMapLabTable, hvz_eq]
    have hrel_g : relab[vz]'hvz_lt = relab.getD vz 0 := (List.getD_eq_getElem _ _ hvz_lt).symm
    have h0l : (t0P z).length = F := by simp [t0P, hT0_l, hDlen]; wr_omega
    have h1l : (t1P z).length = F := by simp [t1P, hT1_l, hDlen]; wr_omega
    have h2l : (t2P z).length = F := by simp [t2P, hT2_l, hDlen]; wr_omega
    have h3l : (lP z).length = F := by simp [lP, hLab_l, hDlen]; wr_omega
    have hset0 : (t0P z).set z ((mapT0Table M.toMap)[z]'(by rw [hT0_l]; exact hz)) = t0P (z + 1) := by
      have h1 := list_set_pref_at_emit (D := D) (pref := (mapT0Table M.toMap).take z) (i := z)
        (v := (mapT0Table M.toMap)[z]'(by rw [hT0_l]; exact hz)) (by simp [hT0_l]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [show t0P z = _ from rfl, h1]; congr 1; rw [List.take_succ_eq_append_getElem]
    have hset1 : (t1P z).set z ((mapT1Table M.toMap)[z]'(by rw [hT1_l]; exact hz)) = t1P (z + 1) := by
      have h1 := list_set_pref_at_emit (D := D) (pref := (mapT1Table M.toMap).take z) (i := z)
        (v := (mapT1Table M.toMap)[z]'(by rw [hT1_l]; exact hz)) (by simp [hT1_l]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [show t1P z = _ from rfl, h1]; congr 1; rw [List.take_succ_eq_append_getElem]
    have hset2 : (t2P z).set z ((mapT2Table M.toMap)[z]'(by rw [hT2_l]; exact hz)) = t2P (z + 1) := by
      have h1 := list_set_pref_at_emit (D := D) (pref := (mapT2Table M.toMap).take z) (i := z)
        (v := (mapT2Table M.toMap)[z]'(by rw [hT2_l]; exact hz)) (by simp [hT2_l]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [show t2P z = _ from rfl, h1]; congr 1; rw [List.take_succ_eq_append_getElem]
    have hset3 : (lP z).set z (relab.getD vz 0 + 1) = lP (z + 1) := by
      have h1 := list_set_pref_at_emit (D := D) (pref := ((nodeMapLabTable M).map (fun v => relab.getD v 0 + 1)).take z)
        (i := z) (v := relab.getD vz 0 + 1) (by simp [hLab_l]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [show lP z = _ from rfl, h1]; congr 1
      rw [List.take_succ_eq_append_getElem (by simp [hLab_l]; exact hz)]
      simp [hlab_z]
    sep_step; try subst a0
    sep_step; rw [hset0]
    sep_step; try subst a1
    sep_step; rw [hset1]
    sep_step; try subst a2
    sep_step; rw [hset2]
    sep_step; (try subst lv); rw [hlab_z]
    sep_step; rw [hrel_g]
    sep_step; try subst lc
    sep_step
  · have hfin0 : t0P F = mapT0Table M.toMap := by simp [t0P, hT0_l, D]
    have hfin1 : t1P F = mapT1Table M.toMap := by simp [t1P, hT1_l, D]
    have hfin2 : t2P F = mapT2Table M.toMap := by simp [t2P, hT2_l, D]
    have hfin3 : lP F = (nodeMapLabTable M).map (fun v => relab.getD v 0 + 1) := by simp [lP, hLab_l, D]
    have hjoin : Assn.list pOut pref * (pOut + pref.length ↦ F) *
        Assn.list (pOut + (pref.length + 1)) (mapT0Table M.toMap) *
        Assn.list (pOut + (pref.length + 1 + F)) (mapT1Table M.toMap) *
        Assn.list (pOut + (pref.length + 1 + F + F)) (mapT2Table M.toMap) *
        Assn.list (pOut + (pref.length + 1 + F + F + F)) ((nodeMapLabTable M).map (fun v => relab.getD v 0 + 1)) =
        Assn.list pOut (pref ++ (M.relabelNodes (fun v => relab.getD v 0)).encode) := by
      rw [nodeMap_relabel_encode_eq_tables M relab (fun z => let ⟨v, hv, _, _⟩ := hsome z; ⟨v, hv⟩)]
      simp only [← List.append_assoc, Assn.list_append, Assn.list_cons, Assn.list_nil, mul_one,
        hT0_l, hT1_l, hT2_l, List.length_append, List.length_cons, List.length_nil, F]
    rw [hfin0, hfin1, hfin2, hfin3]
    sep_apply hjoin
    sep_step; try subst res
    sep_step

/-! ## 5. `emitCell` & `emitCellRelabel`: Emit `Cell.encode` in Linear Time -/

@[expose] public section

/-- Emit `Cell.encode` from slices `(pArr[pOff..+pLen], vArr[vOff..+vLen], eArr[eOff..+eLen], face)`,
returning `pos + pLen + vLen + eLen + 4`. -/
wram_def emitCell (sliceP : ℕ)
    (pArr, pOff, pLen, vArr, vOff, vLen, eArr, eOff, eLen, face, out, pos) {
  pos := sliceP(pArr, pOff, pLen, out, pos)
  pos := sliceP(vArr, vOff, vLen, out, pos)
  pos := sliceP(eArr, eOff, eLen, out, pos)
  mem[out + pos] := face
  pos := pos + 1
  return pos
}

structure EmitCellInput where
  pArr : List ℕ
  pOff : ℕ
  pLen : ℕ
  vArr : List ℕ
  vOff : ℕ
  vLen : ℕ
  eArr : List ℕ
  eOff : ℕ
  eLen : ℕ
  face : ℕ
  pref : List ℕ
  rem : ℕ

def EmitCellInput.toCell (s : EmitCellInput) : Cell where
  ports := (s.pArr.drop s.pOff).take s.pLen
  verts := (s.vArr.drop s.vOff).take s.vLen
  edges := (s.eArr.drop s.eOff).take s.eLen
  face := s.face

def emitCellSpec (w : ℕ) : Spec EmitCellInput where
  pre := fun s args =>
    ⨆ (pP : ℕ) (pV : ℕ) (pE : ℕ) (pOut : ℕ),
      ⌜args = [pP, s.pOff, s.pLen, pV, s.vOff, s.vLen, pE, s.eOff, s.eLen, s.face, pOut, s.pref.length] ∧
        s.pOff + s.pLen ≤ s.pArr.length ∧ s.vOff + s.vLen ≤ s.vArr.length ∧ s.eOff + s.eLen ≤ s.eArr.length ∧
        s.pLen + s.vLen + s.eLen + 4 ≤ s.rem ∧ s.face < 2 ^ w ∧
        pP + s.pArr.length < 2 ^ w ∧ pV + s.vArr.length < 2 ^ w ∧ pE + s.eArr.length < 2 ^ w ∧
        pOut + s.pref.length + s.rem < 2 ^ w⌝ *
      Assn.list pP s.pArr * Assn.list pV s.vArr * Assn.list pE s.eArr *
      Assn.list pOut s.pref * Assn.free (pOut + s.pref.length) s.rem
  post := fun s args ret =>
    let len := s.pLen + s.vLen + s.eLen + 4
    ⨆ (pP : ℕ) (pV : ℕ) (pE : ℕ) (pOut : ℕ),
      ⌜args = [pP, s.pOff, s.pLen, pV, s.vOff, s.vLen, pE, s.eOff, s.eLen, s.face, pOut, s.pref.length] ∧
        ret = s.pref.length + len⌝ *
      Assn.list pP s.pArr * Assn.list pV s.vArr * Assn.list pE s.eArr *
      Assn.list pOut (s.pref ++ s.toCell.encode) * Assn.free (pOut + (s.pref.length + len)) (s.rem - len)

def emitCellCost (pLen vLen eLen : ℕ) : ℕ :=
  emitSliceCost pLen + emitSliceCost vLen + emitSliceCost eLen + 70

end

public theorem emitCell_meets {w : ℕ} {p : Program} {f sliceP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (emitCell sliceP))
    (hSl : Meets w p sliceP ((emitSliceSpec w).withCost fun x _ => emitSliceCost x.2.2.1)) :
    Meets w p f ((emitCellSpec w).withCost fun s _ => emitCellCost s.pLen s.vLen s.eLen) := by
  sep_enter s with hpOk hvOk heOk hrem hfw hpP hpV hpE hpOut
  rcases s with ⟨pArr, pOff, pLen, vArr, vOff, vLen, eArr, eOff, eLen, face, pref, rem⟩
  dsimp only [emitCellCost] at *
  let ps := (pArr.drop pOff).take pLen
  let vs := (vArr.drop vOff).take vLen
  let es := (eArr.drop eOff).take eLen
  have hps_l : (encList ps).length = pLen + 1 := by simp [encList, ps]; wr_omega
  have hvs_l : (encList vs).length = vLen + 1 := by simp [encList, vs]; wr_omega
  have hes_l : (encList es).length = eLen + 1 := by simp [encList, es]; wr_omega
  sep_step from (pArr, pOff, pLen, pref, rem)
  try subst pos
  have h1l : (pref ++ encList ps).length = pref.length + pLen + 1 := by simp [hps_l]; wr_omega
  rw [← h1l]
  sep_step from (vArr, vOff, vLen, pref ++ encList ps, rem - (pLen + 1))
  try subst pos
  have h2l : (pref ++ encList ps ++ encList vs).length = (pref ++ encList ps).length + vLen + 1 := by
    simp [hvs_l]; wr_omega
  rw [← h2l]
  sep_step from (eArr, eOff, eLen, pref ++ encList ps ++ encList vs, rem - (pLen + 1) - (vLen + 1))
  try subst pos
  have h3l : (pref ++ encList ps ++ encList vs ++ encList es).length =
      (pref ++ encList ps ++ encList vs).length + eLen + 1 := by simp [hes_l]; wr_omega
  have hrem4 : rem - (pLen + 1) - (vLen + 1) - (eLen + 1) = 1 + (rem - (pLen + vLen + eLen + 4)) := by wr_omega
  have hsp : Assn.free (pOut + ((pref ++ encList ps ++ encList vs).length + eLen + 1))
      (rem - (pLen + 1) - (vLen + 1) - (eLen + 1)) =
      (pOut + (pref ++ encList ps ++ encList vs ++ encList es).length ↦ 0) *
      Assn.free (pOut + (pref.length + (pLen + vLen + eLen + 4))) (rem - (pLen + vLen + eLen + 4)) := by
    rw [hrem4, Assn.free_add', Assn.free_succ, Assn.free_zero, mul_one, ← h3l]
    congr 2; wr_omega
  sep_apply hsp
  rw [← h3l]
  sep_step -- mem[out + pos] := face
  have hjoin : Assn.list pOut (pref ++ encList ps ++ encList vs ++ encList es) *
      (pOut + (pref ++ encList ps ++ encList vs ++ encList es).length ↦ face) =
      Assn.list pOut (pref ++ (EmitCellInput.mk pArr pOff pLen vArr vOff vLen eArr eOff eLen face pref rem).toCell.encode) := by
    have henc : (EmitCellInput.mk pArr pOff pLen vArr vOff vLen eArr eOff eLen face pref rem).toCell.encode =
        encList ps ++ encList vs ++ encList es ++ [face] := by
      simp [EmitCellInput.toCell, Cell.encode, ps, vs, es, List.append_assoc]
    conv_rhs => rw [henc, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc, Assn.list_append]
    simp only [Assn.list_cons, Assn.list_nil, mul_one]
  sep_apply hjoin
  sep_step -- pos := pos + 1
  sep_step

@[expose] public section

/-- Emit `Cell.encode` with `ports` and `verts` relabeled through `relab`, returning
`pos + pLen + vLen + eLen + 4`. -/
wram_def emitCellRelabel (relSliceP sliceP : ℕ)
    (pArr, pOff, pLen, vArr, vOff, vLen, eArr, eOff, eLen, face, relab, out, pos) {
  pos := relSliceP(pArr, pOff, pLen, relab, out, pos)
  pos := relSliceP(vArr, vOff, vLen, relab, out, pos)
  pos := sliceP(eArr, eOff, eLen, out, pos)
  mem[out + pos] := face
  pos := pos + 1
  return pos
}

structure EmitCellRelabInput where
  pArr : List ℕ
  pOff : ℕ
  pLen : ℕ
  vArr : List ℕ
  vOff : ℕ
  vLen : ℕ
  eArr : List ℕ
  eOff : ℕ
  eLen : ℕ
  face : ℕ
  relab : List ℕ
  pref : List ℕ
  rem : ℕ

def EmitCellRelabInput.toCell (s : EmitCellRelabInput) : Cell where
  ports := ((s.pArr.drop s.pOff).take s.pLen).map (fun v => s.relab.getD v 0)
  verts := ((s.vArr.drop s.vOff).take s.vLen).map (fun v => s.relab.getD v 0)
  edges := (s.eArr.drop s.eOff).take s.eLen
  face := s.face

def emitCellRelabelSpec (w : ℕ) : Spec EmitCellRelabInput where
  pre := fun s args =>
    ⨆ (pP : ℕ) (pV : ℕ) (pE : ℕ) (pRel : ℕ) (pOut : ℕ),
      ⌜args = [pP, s.pOff, s.pLen, pV, s.vOff, s.vLen, pE, s.eOff, s.eLen, s.face, pRel, pOut, s.pref.length] ∧
        s.pOff + s.pLen ≤ s.pArr.length ∧ s.vOff + s.vLen ≤ s.vArr.length ∧ s.eOff + s.eLen ≤ s.eArr.length ∧
        (∀ t < s.pLen, s.pArr.getD (s.pOff + t) 0 < s.relab.length) ∧
        (∀ t < s.vLen, s.vArr.getD (s.vOff + t) 0 < s.relab.length) ∧
        s.pLen + s.vLen + s.eLen + 4 ≤ s.rem ∧ s.face < 2 ^ w ∧
        pP + s.pArr.length < 2 ^ w ∧ pV + s.vArr.length < 2 ^ w ∧ pE + s.eArr.length < 2 ^ w ∧
        pRel + s.relab.length < 2 ^ w ∧ pOut + s.pref.length + s.rem < 2 ^ w⌝ *
      Assn.list pP s.pArr * Assn.list pV s.vArr * Assn.list pE s.eArr * Assn.list pRel s.relab *
      Assn.list pOut s.pref * Assn.free (pOut + s.pref.length) s.rem
  post := fun s args ret =>
    let len := s.pLen + s.vLen + s.eLen + 4
    ⨆ (pP : ℕ) (pV : ℕ) (pE : ℕ) (pRel : ℕ) (pOut : ℕ),
      ⌜args = [pP, s.pOff, s.pLen, pV, s.vOff, s.vLen, pE, s.eOff, s.eLen, s.face, pRel, pOut, s.pref.length] ∧
        ret = s.pref.length + len⌝ *
      Assn.list pP s.pArr * Assn.list pV s.vArr * Assn.list pE s.eArr * Assn.list pRel s.relab *
      Assn.list pOut (s.pref ++ s.toCell.encode) * Assn.free (pOut + (s.pref.length + len)) (s.rem - len)

def emitCellRelabelCost (pLen vLen eLen : ℕ) : ℕ :=
  emitRelabelSliceCost pLen + emitRelabelSliceCost vLen + emitSliceCost eLen + 70

end

public theorem emitCellRelabel_meets {w : ℕ} {p : Program} {f relSliceP sliceP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (emitCellRelabel relSliceP sliceP))
    (hRelSl : Meets w p relSliceP ((emitRelabelSliceSpec w).withCost fun s _ => emitRelabelSliceCost s.len))
    (hSl : Meets w p sliceP ((emitSliceSpec w).withCost fun x _ => emitSliceCost x.2.2.1)) :
    Meets w p f ((emitCellRelabelSpec w).withCost fun s _ => emitCellRelabelCost s.pLen s.vLen s.eLen) := by
  sep_enter s with hpOk hvOk heOk hpRelOk hvRelOk hrem hfw hpP hpV hpE hpRel hpOut
  rcases s with ⟨pArr, pOff, pLen, vArr, vOff, vLen, eArr, eOff, eLen, face, relab, pref, rem⟩
  dsimp only [emitCellRelabelCost] at *
  let ps := ((pArr.drop pOff).take pLen).map (fun v => relab.getD v 0)
  let vs := ((vArr.drop vOff).take vLen).map (fun v => relab.getD v 0)
  let es := (eArr.drop eOff).take eLen
  have hps_l : (encList ps).length = pLen + 1 := by simp [encList, ps]; wr_omega
  have hvs_l : (encList vs).length = vLen + 1 := by simp [encList, vs]; wr_omega
  have hes_l : (encList es).length = eLen + 1 := by simp [encList, es]; wr_omega
  sep_step from (⟨pArr, pOff, pLen, relab, pref, rem⟩ : EmitRelabInput)
  try subst pos
  have h1l : (pref ++ encList ps).length = pref.length + pLen + 1 := by simp [hps_l]; wr_omega
  rw [← h1l]
  sep_step from (⟨vArr, vOff, vLen, relab, pref ++ encList ps, rem - (pLen + 1)⟩ : EmitRelabInput)
  try subst pos
  have h2l : (pref ++ encList ps ++ encList vs).length = (pref ++ encList ps).length + vLen + 1 := by
    simp [hvs_l]; wr_omega
  rw [← h2l]
  sep_step from (eArr, eOff, eLen, pref ++ encList ps ++ encList vs, rem - (pLen + 1) - (vLen + 1))
  try subst pos
  have h3l : (pref ++ encList ps ++ encList vs ++ encList es).length =
      (pref ++ encList ps ++ encList vs).length + eLen + 1 := by simp [hes_l]; wr_omega
  have hrem4 : rem - (pLen + 1) - (vLen + 1) - (eLen + 1) = 1 + (rem - (pLen + vLen + eLen + 4)) := by wr_omega
  have hsp : Assn.free (pOut + ((pref ++ encList ps ++ encList vs).length + eLen + 1))
      (rem - (pLen + 1) - (vLen + 1) - (eLen + 1)) =
      (pOut + (pref ++ encList ps ++ encList vs ++ encList es).length ↦ 0) *
      Assn.free (pOut + (pref.length + (pLen + vLen + eLen + 4))) (rem - (pLen + vLen + eLen + 4)) := by
    rw [hrem4, Assn.free_add', Assn.free_succ, Assn.free_zero, mul_one, ← h3l]
    congr 2; wr_omega
  sep_apply hsp
  rw [← h3l]
  sep_step -- mem[out + pos] := face
  have hjoin : Assn.list pOut (pref ++ encList ps ++ encList vs ++ encList es) *
      (pOut + (pref ++ encList ps ++ encList vs ++ encList es).length ↦ face) =
      Assn.list pOut (pref ++ (EmitCellRelabInput.mk pArr pOff pLen vArr vOff vLen eArr eOff eLen face relab pref rem).toCell.encode) := by
    have henc : (EmitCellRelabInput.mk pArr pOff pLen vArr vOff vLen eArr eOff eLen face relab pref rem).toCell.encode =
        encList ps ++ encList vs ++ encList es ++ [face] := by
      simp [EmitCellRelabInput.toCell, Cell.encode, ps, vs, es, List.append_assoc]
    conv_rhs => rw [henc, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc, Assn.list_append]
    simp only [Assn.list_cons, Assn.list_nil, mul_one]
  sep_apply hjoin
  sep_step -- pos := pos + 1
  sep_step

end MinorDecomp.Wall
