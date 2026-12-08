/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunTabs2
public import MinorDecomp.Nest.BandAlgoGlueAlign
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Primitive Helpers and Chord-Table Lemmas (`BandAlgoLetterHandleRunSpherePrims`)

Provides small callee-free primitives and chord-table correspondence lemmas shared by Stages
(d)–(f) of `bandLetterHandleRun`:

1. Separation-logic memory-carving lemmas (`lhRun_free_peel`, `lhRun_free_peel_le`,
   `lhRun_list_pad_split`, `lhRun_block_add_eq`, `lhRun_free_le_block`).
2. `lhRunLabEncToTab` (`nodeMapLabEnc M` → `nodeMapLabTable M`).
3. `lhRun_refineChordTab_lookup`, `lhRunKeepFrom_one_eq`, `lhRunKeepFrom_one_chord`,
   `lhRunFlatMap_chordLookup10_mem`, and `lhRunSphChordTab_length`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Separation-Logic Memory Helpers -/

public section

theorem lhRunSph_free_peel (p a b : ℕ) :
    Assn.free p (a + b) = Assn.free p a * Assn.free (p + a) b := by
  unfold Assn.free
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

theorem lhRunSph_free_peel_le (p a tot : ℕ) (h : a ≤ tot) :
    Assn.free p tot = Assn.free p a * Assn.free (p + a) (tot - a) := by
  conv_lhs => rw [show tot = a + (tot - a) by wr_omega]
  exact lhRunSph_free_peel p a (tot - a)

theorem lhRunSph_list_pad_split (p : ℕ) (xs : List ℕ) (cap : ℕ) :
    Assn.list p (xs ++ List.replicate (cap - xs.length) 0) =
      Assn.list p xs * Assn.free (p + xs.length) (cap - xs.length) := by
  rw [Assn.list_append]; rfl

theorem lhRunSph_block_add_eq {p a b q : ℕ} (hq : q = p + a) :
    Assn.block p a * Assn.block q b = Assn.block p (a + b) := by
  subst hq; exact (Assn.block_add p a b).symm

theorem lhRunSph_free_le_block (p n : ℕ) : Assn.free p n ≤ Assn.block p n :=
  Assn.list_le_block List.length_replicate

end

/-! ## 2. `lhRunLabEncToTab` -/

@[expose] public section

/-- Convert `nodeMapLabEnc M` (`0` for `none`, `v + 1` for `some v`) at `pLb` into
`nodeMapLabTable M` (`0` for `none`, `v` for `some v`) at `pOut`. -/
wram_def lhRunLabEncToTab (pLb, F, pOut) {
  for z in 0 .. F {
    c := mem[pLb + z]
    if c == 0 {
      mem[pOut + z] := 0
    } else {
      mem[pOut + z] := c - 1
    }
  }
  return 0
}

/-- Specification of `lhRunLabEncToTab`. -/
def lhRunLabEncToTabSpec (w : ℕ) : Spec NodeMap where
  pre := fun M args =>
    ⨆ (pLb : ℕ) (pOut : ℕ),
      ⌜args = [pLb, M.F, pOut] ∧
        pLb + M.F < 2 ^ w ∧ pOut + M.F < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pLb (nodeMapLabEnc M) * Assn.free pOut M.F
  post := fun M args ret =>
    ⨆ (pLb : ℕ) (pOut : ℕ),
      ⌜args = [pLb, M.F, pOut] ∧ ret = 0⌝ *
      Assn.list pLb (nodeMapLabEnc M) * Assn.list pOut (nodeMapLabTable M)

/-- Cost of `lhRunLabEncToTab`: `O(M.F + 1)`. -/
def lhRunLabEncToTabCost (F : ℕ) : ℕ := 60 * F + 25

end

private lemma nodeMapLabTable_eq_tab (M : NodeMap) :
    nodeMapLabTable M = tab M.F (fun z => if M.labN z = 0 then 0 else M.labN z - 1) := by
  apply List.ext_getElem
  · simp [nodeMapLabTable, tab]
  · intro z h1 h2
    have hz : z < M.F := by simpa [nodeMapLabTable] using h1
    simp only [nodeMapLabTable, surf_getElem_tab, NodeMap.labN, hz, ↓reduceDIte]
    cases h : M.lab ⟨z, hz⟩ <;> simp [h, labCode]

public theorem lhRunLabEncToTab_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lhRunLabEncToTab) :
    Meets w p fn ((lhRunLabEncToTabSpec w).withCost fun M _ => lhRunLabEncToTabCost M.F) := by
  sep_enter M with hpL hpO hw1
  dsimp only [lhRunLabEncToTabCost]
  have hLbL : (nodeMapLabEnc M).length = M.F := by simp [nodeMapLabEnc]
  let f : ℕ → ℕ := fun z => if M.labN z = 0 then 0 else M.labN z - 1
  sep_apply (show Assn.free pOut M.F = Assn.list pOut (glueTabPref M.F 0 f) by
    rw [glueTabPref_zero]; rfl)
  sep_for (fun z (st : ℕ) =>
    ⟨[pLb, M.F, pOut, z, st], z ≤ M.F, 45 * (M.F - z) + 4,
     [Assn.list pLb (nodeMapLabEnc M), Assn.list pOut (glueTabPref M.F z f)]⟩) with c0
  · have hz : z < M.F := by wr_omega
    have hlen := glueTabPref_length f (le_of_lt hz)
    have hgc : (nodeMapLabEnc M)[z]'(by wr_omega) = M.labN z := by
      simp [nodeMapLabEnc]
    sep_step; rw [hgc] at hc; subst hc
    sep_step
    · have hf : 0 = f z := by simp [f, hcond]
      sep_step
      rw [glueTabPref_set_of f hz hf]
    · have hf : M.labN z - 1 = f z := by simp [f, hcond]
      sep_step
      rw [glueTabPref_set_of f hz hf]
  · rw [glueTabPref_self M.F f, ← nodeMapLabTable_eq_tab]
    sep_run

/-! ## 3. Sphere Piece-Cell Records and Chord Table Lemmas -/

public section

private theorem refine3_corners_spec {M' : NodeMap} {c : Cell} {base : ℕ}
    (hc3 : c.ports.length = 3) (hnd : c.ports.Nodup)
    (hlab : ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b →
      M'.labN ((lcCellRefMeta M' c base).2.2 a b) = a + 1) :
    let u := M'.labN (base + 2) - 1
    let v := M'.labN (base + 6) - 1
    let w := M'.labN (base + 10) - 1
    u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ (∀ a ∈ c.ports, a = u ∨ a = v ∨ a = w) := by
  intro u v w
  have hch : ∀ a b, (lcCellRefMeta M' c base).2.2 a b =
      if a = u then (if b = v then base + 2 else base + 11)
      else if a = v then (if b = w then base + 6 else base + 3)
      else if b = u then base + 10 else base + 7 := by
    intro a b
    unfold lcCellRefMeta
    simp only [hc3, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    rfl
  rcases List.length_eq_three.mp hc3 with ⟨p0, p1, p2, hp⟩
  rw [hp] at hnd hlab
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨h01, h02⟩, ⟨h12, -⟩⟩ := hnd
  have hmem0 : p0 ∈ [p0, p1, p2] := by simp
  have hmem1 : p1 ∈ [p0, p1, p2] := by simp
  have hmem2 : p2 ∈ [p0, p1, p2] := by simp
  have hnot2 : ∀ x ∈ [p0, p1, p2], ∀ y ∈ [p0, p1, p2], x ≠ y →
      x ≠ u → x ≠ v → y ≠ u → y ≠ v → False := by
    intro x hx y hy hxy hxu hxv hyu hyv
    have h1 := hlab x hx y hy hxy
    have h2 := hlab y hy x hx hxy.symm
    rw [hch] at h1 h2
    simp only [hxu, hxv, hyu, hyv, ↓reduceIte] at h1 h2
    wr_omega
  have hthird : ∀ r ∈ [p0, p1, p2], r ≠ u → r ≠ v → u ∈ [p0, p1, p2] → r = w := by
    intro r hr hru hrv hu
    have h1 := hlab r hr u hu hru
    rw [hch] at h1
    simp only [hru, hrv, ↓reduceIte] at h1
    dsimp only [w]; wr_omega
  have hclose : ∀ x y z : ℕ, [p0, p1, p2].Perm [x, y, z] →
      (x = u ∨ x = v) → (y = u ∨ y = v) → x ≠ y → x ≠ z → y ≠ z →
      u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ (∀ a ∈ c.ports, a = u ∨ a = v ∨ a = w) := by
    intro x y z hperm hx hy hxy hxz hyz
    have hx_m : x ∈ [p0, p1, p2] := hperm.mem_iff.mpr (by simp)
    have hy_m : y ∈ [p0, p1, p2] := hperm.mem_iff.mpr (by simp)
    have hz_m : z ∈ [p0, p1, p2] := hperm.mem_iff.mpr (by simp)
    have huv : u ≠ v := by wr_omega
    have hu_m : u ∈ [p0, p1, p2] := by
      rcases hx with rfl | hxv
      · exact hx_m
      · have hyu : y = u := by wr_omega
        exact hyu ▸ hy_m
    have hzu : z ≠ u := by wr_omega
    have hzv : z ≠ v := by wr_omega
    have hzw : z = w := hthird z hz_m hzu hzv hu_m
    refine ⟨huv, by wr_omega, by wr_omega, fun a ha => ?_⟩
    rw [hp] at ha
    have ha' : a ∈ [x, y, z] := hperm.mem_iff.mp ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
    wr_omega
  by_cases h0uv : p0 = u ∨ p0 = v
  · by_cases h1uv : p1 = u ∨ p1 = v
    · exact hclose p0 p1 p2 (List.Perm.refl _) h0uv h1uv h01 h02 h12
    · have h2uv : p2 = u ∨ p2 = v := by
        by_contra h2
        exact hnot2 p1 hmem1 p2 hmem2 h12 (fun h => h1uv (Or.inl h)) (fun h => h1uv (Or.inr h))
          (fun h => h2 (Or.inl h)) (fun h => h2 (Or.inr h))
      exact hclose p0 p2 p1 (List.Perm.cons p0 (List.Perm.swap p2 p1 [])) h0uv h2uv h02 h01 (by wr_omega)
  · have h1uv : p1 = u ∨ p1 = v := by
      by_contra h1
      exact hnot2 p0 hmem0 p1 hmem1 h01 (fun h => h0uv (Or.inl h)) (fun h => h0uv (Or.inr h))
        (fun h => h1 (Or.inl h)) (fun h => h1 (Or.inr h))
    have h2uv : p2 = u ∨ p2 = v := by
      by_contra h2
      exact hnot2 p0 hmem0 p2 hmem2 h02 (fun h => h0uv (Or.inl h)) (fun h => h0uv (Or.inr h))
        (fun h => h2 (Or.inl h)) (fun h => h2 (Or.inr h))
    have hp_perm : [p0, p1, p2].Perm [p1, p2, p0] :=
      (List.Perm.swap p1 p0 [p2]).trans (List.Perm.cons p1 (List.Perm.swap p2 p0 []))
    exact hclose p1 p2 p0 hp_perm h1uv h2uv h12 (by wr_omega) (by wr_omega)

/-- For any refined map `rf = letterRefineDet M0 cells` matching a `MultiCellStep`, `chordLookup10`
of `lcRefineChordTabDet` equals `rf.chord` on every cell `k` and distinct terminals `a ≠ b`. -/
theorem lhRun_refineChordTab_lookup {M0 : NodeMap} {cells : List Cell}
    (ms : MultiCellStep (letterBM M0) cells)
    (hM : (letterRefineDet M0 cells).M = ms.M'.toNodeMap)
    (hch : ∀ k : Fin cells.length, ∀ a ∈ cells[k].ports, ∀ b ∈ cells[k].ports, a ≠ b →
      (letterRefineDet M0 cells).chord k.1 a b = ((ms.refs k).chord a b).1)
    (hnd : ∀ c ∈ cells, c.ports.Nodup) :
    ∀ k : Fin cells.length, ∀ a ∈ cells[k].ports, ∀ b ∈ cells[k].ports, a ≠ b →
      chordLookup10 (lcRefineChordTabDet M0.F (letterRefineDet M0 cells).M cells cells.length)
        k.1 a b = (letterRefineDet M0 cells).chord k.1 a b := by
  intro k a ha b hb hab
  have hget : cells.getD k.1 emptyCell = cells[k] := List.getD_eq_getElem cells emptyCell k.2
  refine lcRefineChordTabDet_lookup M0.F (letterRefineDet M0 cells).M cells cells.length
    k.2 (ne_of_lt k.2) (fun _ => by rw [hget]; exact ⟨ha, hb, hab⟩) (fun hc3 => ?_)
  rw [hget] at hc3
  have hlab : ∀ x ∈ cells[k].ports, ∀ y ∈ cells[k].ports, x ≠ y →
      (letterRefineDet M0 cells).M.labN
        ((lcCellRefMeta (letterRefineDet M0 cells).M cells[k]
          (lcRefineCellBase M0.F cells cells.length k.1)).2.2 x y) = x + 1 := by
    intro x hx y hy hxy
    have h1 : (lcCellRefMeta (letterRefineDet M0 cells).M cells[k]
        (lcRefineCellBase M0.F cells cells.length k.1)).2.2 x y =
        ((ms.refs k).chord x y).1 := by
      rw [← hch k x hx y hy hxy]
      simp only [letterRefineDet, lcRefineChordFn, hget]
    rw [h1, hM]
    have hl := ((ms.refs k).chord_lab x hx y hy hxy).1
    simp only [NodeMap.labN, ((ms.refs k).chord x y).2, ↓reduceDIte, hl, labCode]
  obtain ⟨huv, hvw, hwu, hcov⟩ :=
    refine3_corners_spec hc3 (hnd _ (List.getElem_mem k.2)) hlab
  exact ⟨huv, hvw, hwu, hcov a ha, hcov b hb, hab⟩

theorem lhRunKeepFrom_one_eq {cells : List Cell} {fAs fBs side srcCh : List ℕ}
    {srcF : ℕ} {mpFn : ℕ → ℕ} {ch : ℕ → ℕ → ℕ → ℕ}
    (hfA : ∀ k < cells.length, fAs.getD k 0 < srcF)
    (hfB : ∀ k < cells.length, fBs.getD k 0 < srcF) :
    let R := (List.range cells.length).filterMap
      (lcPieceCellRec cells fAs fBs side (tab srcF mpFn) srcCh)
    let K := lhKeepFrom cells fAs fBs side mpFn ch
    R.map (·.1) = K.map (·.1) ∧ R.map (·.2.1) = K.map (·.2.1) ∧ R.map (·.2.2.1) = K.map (·.2.2.1) := by
  intro R K
  have h1 := lcPieceRecPref_eq_lhKeepFrom cells fAs fBs side (tab srcF mpFn) srcCh ch
  simp only [lcPieceRecPref, List.nil_append] at h1
  have htab : ∀ z < srcF, (tab srcF mpFn).getD z 0 = mpFn z := fun z hz => by
    rw [List.getD_eq_getElem _ _ (by simp; exact hz), surf_getElem_tab]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1.1]; simp only [K, lhKeepFrom, List.map_map]; rfl
  · rw [h1.2.1]
    simp only [K, lhKeepFrom, List.map_map]
    apply List.map_congr_left
    intro k hk
    have hklt : k < cells.length := List.mem_range.mp (List.mem_of_mem_filter hk)
    exact htab _ (hfA k hklt)
  · rw [h1.2.2]
    simp only [K, lhKeepFrom, List.map_map]
    apply List.map_congr_left
    intro k hk
    have hklt : k < cells.length := List.mem_range.mp (List.mem_of_mem_filter hk)
    exact htab _ (hfB k hklt)

theorem lhRunKeepFrom_one_chord {cells : List Cell} {fAs fBs side srcCh : List ℕ}
    {srcF : ℕ} {mpFn : ℕ → ℕ} {ch : ℕ → ℕ → ℕ → ℕ}
    (hch_lt : ∀ k : Fin cells.length, ∀ a ∈ cells[k].ports, ∀ b ∈ cells[k].ports, a ≠ b →
      ch k.1 a b < srcF)
    (hch_eq : ∀ k : Fin cells.length, ∀ a ∈ cells[k].ports, ∀ b ∈ cells[k].ports, a ≠ b →
      chordLookup10 srcCh k.1 a b = ch k.1 a b) :
    let R := (List.range cells.length).filterMap
      (lcPieceCellRec cells fAs fBs side (tab srcF mpFn) srcCh)
    let K := lhKeepFrom cells fAs fBs side mpFn ch
    ∀ (j : ℕ) (hj : j < R.length) (a b : ℕ),
      a ∈ (R[j]'hj).1.ports → b ∈ (R[j]'hj).1.ports → a ≠ b →
      chordLookup10 (R.map (·.2.2.2)).flatten j a b =
        (K.getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b := by
  have key : ∀ l : List ℕ, (∀ k ∈ l, k < cells.length) →
      let R := l.filterMap (lcPieceCellRec cells fAs fBs side (tab srcF mpFn) srcCh)
      let K := (l.filter fun k =>
        decide (side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1)).map fun k =>
        (cells.getD k emptyCell, mpFn (fAs.getD k 0), mpFn (fBs.getD k 0),
          fun a b => mpFn (ch k a b))
      ∀ (j : ℕ), j < R.length → ∀ (a b : ℕ),
        a ∈ (R.getD j (emptyCell, 0, 0, [])).1.ports →
        b ∈ (R.getD j (emptyCell, 0, 0, [])).1.ports → a ≠ b →
        chordLookup10 (R.map (·.2.2.2)).flatten j a b =
          (K.getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b := by
    intro l hl
    induction l with
    | nil => intro R K j hj; exact absurd hj (Nat.not_lt_zero j)
    | cons k ks ih =>
      have hklt : k < cells.length := hl k (by simp)
      have hks : ∀ x ∈ ks, x < cells.length := fun x hx => hl x (by simp [hx])
      have ih' := ih hks
      dsimp only at ih' ⊢
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases hcond : side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1
      · have hsome : lcPieceCellRec cells fAs fBs side (tab srcF mpFn) srcCh k =
            some (cells.getD k emptyCell, (tab srcF mpFn).getD (fAs.getD k 0) 0,
              (tab srcF mpFn).getD (fBs.getD k 0) 0,
              lcMapChordRowDet srcCh (tab srcF mpFn) k) := by
          unfold lcPieceCellRec; exact ite_eq_left hcond
        simp only [hsome, hcond, and_self, decide_true, ↓reduceIte, List.map_cons, List.flatten_cons]
        intro j hj a b ha hb hab
        cases j with
        | zero =>
          simp only [List.getD_cons_zero] at ha hb ⊢
          have hget : cells.getD k emptyCell = cells[k]'hklt := List.getD_eq_getElem _ _ hklt
          rw [hget] at ha hb
          have hrow : ∀ s < 10,
              (lcMapChordRowDet srcCh (tab srcF mpFn) k ++
                ((ks.filterMap (lcPieceCellRec cells fAs fBs side (tab srcF mpFn) srcCh)).map
                  (·.2.2.2)).flatten).getD (10 * 0 + s) 0 =
              (lcMapChordRowDet srcCh (tab srcF mpFn) k).getD s 0 := fun s hs => by
            simp only [Nat.mul_zero, Nat.zero_add]
            rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, lcMapChordRowDet_length]; wr_omega),
              List.getElem_append_left (by simp only [lcMapChordRowDet_length]; exact hs),
              List.getD_eq_getElem _ _ (by simp only [lcMapChordRowDet_length]; exact hs)]
          rw [lcMapChordRowDet_lookup _ srcCh (tab srcF mpFn) 0 k a b hrow,
            hch_eq ⟨k, hklt⟩ a ha b hb hab,
            List.getD_eq_getElem _ _ (by simp; exact hch_lt ⟨k, hklt⟩ a ha b hb hab),
            surf_getElem_tab]
        | succ j' =>
          simp only [List.getD_cons_succ] at ha hb ⊢
          have hj' : j' < (ks.filterMap (lcPieceCellRec cells fAs fBs side (tab srcF mpFn) srcCh)).length := by
            simp only [List.length_cons] at hj; wr_omega
          have hdrop : chordLookup10 (lcMapChordRowDet srcCh (tab srcF mpFn) k ++
              ((ks.filterMap (lcPieceCellRec cells fAs fBs side (tab srcF mpFn) srcCh)).map
                (·.2.2.2)).flatten) (j' + 1) a b =
              chordLookup10 ((ks.filterMap (lcPieceCellRec cells fAs fBs side (tab srcF mpFn) srcCh)).map
                (·.2.2.2)).flatten j' a b := by
            have h1 := chordLookup10_drop10 (lcMapChordRowDet srcCh (tab srcF mpFn) k ++
              ((ks.filterMap (lcPieceCellRec cells fAs fBs side (tab srcF mpFn) srcCh)).map
                (·.2.2.2)).flatten) j' a b
            have hdrop_eq : (lcMapChordRowDet srcCh (tab srcF mpFn) k ++
                ((ks.filterMap (lcPieceCellRec cells fAs fBs side (tab srcF mpFn) srcCh)).map
                  (·.2.2.2)).flatten).drop 10 =
                ((ks.filterMap (lcPieceCellRec cells fAs fBs side (tab srcF mpFn) srcCh)).map
                  (·.2.2.2)).flatten := by
              rw [List.drop_append, lcMapChordRowDet_length]
              simp [lcMapChordRowDet_length]
            rw [hdrop_eq] at h1
            exact h1.symm
          rw [hdrop]
          exact ih' j' hj' a b ha hb hab
      · have hnone : lcPieceCellRec cells fAs fBs side (tab srcF mpFn) srcCh k = none := by
          unfold lcPieceCellRec; exact ite_eq_right hcond
        simp only [hnone, decide_eq_false hcond, Bool.false_eq_true, ↓reduceIte]
        exact ih'
  intro R K j hj a b ha hb hab
  have hg : R.getD j (emptyCell, 0, 0, []) = R[j]'hj := List.getD_eq_getElem _ _ hj
  exact key (List.range cells.length) (fun _ hk => List.mem_range.mp hk) j hj a b
    (hg.symm ▸ ha) (hg.symm ▸ hb) hab

theorem lhRunFlatMap_chordLookup10_mem {ι : Type*}
    (l : List ι) (R : ι → List (Cell × ℕ × ℕ × List ℕ))
    (K : ι → List (Cell × ℕ × ℕ × (ℕ → ℕ → ℕ)))
    (h10 : ∀ x ∈ l, ∀ r ∈ R x, r.2.2.2.length = 10)
    (hlen : ∀ x ∈ l, (R x).length = (K x).length)
    (hcell : ∀ x ∈ l, ∀ j (hj : j < (R x).length),
      ∀ a b, a ∈ ((R x)[j]'hj).1.ports → b ∈ ((R x)[j]'hj).1.ports → a ≠ b →
        chordLookup10 ((R x).map (·.2.2.2)).flatten j a b =
          ((K x).getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b) :
    ∀ j (hj : j < (l.flatMap R).length) a b,
      a ∈ ((l.flatMap R)[j]'hj).1.ports → b ∈ ((l.flatMap R)[j]'hj).1.ports → a ≠ b →
      chordLookup10 ((l.flatMap R).map (·.2.2.2)).flatten j a b =
        ((l.flatMap K).getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b := by
  induction l with
  | nil => intro j hj; simp at hj
  | cons x xs ih =>
    intro j hj a b ha hb hab
    simp only [List.flatMap_cons] at hj ha hb ⊢
    have hx10 : ((R x).map (·.2.2.2)).flatten.length = 10 * (R x).length := by
      rw [List.length_flatten, List.map_map]
      have hm : ((R x).map (List.length ∘ fun r => r.2.2.2)) = List.replicate (R x).length 10 := by
        apply List.ext_getElem (by simp); intro k hk _; simp [h10 x (by simp) _ (List.getElem_mem _)]
      rw [hm, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
    have hflat_eq : ((R x ++ xs.flatMap R).map (·.2.2.2)).flatten =
        ((R x).map (·.2.2.2)).flatten ++ ((xs.flatMap R).map (·.2.2.2)).flatten := by
      simp [List.map_append, List.flatten_append]
    rw [hflat_eq]
    by_cases hlt : j < (R x).length
    · rw [List.getElem_append_left hlt] at ha hb
      have hkx : j < (K x).length := by rw [← hlen x (by simp)]; exact hlt
      have hKget : (K x ++ xs.flatMap K).getD j (emptyCell, 0, 0, fun _ _ => 0) =
          (K x).getD j (emptyCell, 0, 0, fun _ _ => 0) := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; wr_omega),
          List.getElem_append_left hkx, List.getD_eq_getElem _ _ hkx]
      rw [hKget]
      have hch_pref : chordLookup10 (((R x).map (·.2.2.2)).flatten ++
          ((xs.flatMap R).map (·.2.2.2)).flatten) j a b =
          chordLookup10 ((R x).map (·.2.2.2)).flatten j a b := by
        unfold chordLookup10
        have hget : ∀ s < 10, (((R x).map (·.2.2.2)).flatten ++
            ((xs.flatMap R).map (·.2.2.2)).flatten).getD (10 * j + s) 0 =
            ((R x).map (·.2.2.2)).flatten.getD (10 * j + s) 0 := fun s hs => by
          rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hx10]; wr_omega),
            List.getElem_append_left (by wr_omega),
            List.getD_eq_getElem _ _ (by wr_omega)]
        simp only [hget 1 (by wr_omega), hget 2 (by wr_omega), hget 3 (by wr_omega),
          hget 4 (by wr_omega), hget 5 (by wr_omega), hget 6 (by wr_omega),
          hget 7 (by wr_omega), hget 8 (by wr_omega), hget 9 (by wr_omega)]
      rw [hch_pref]
      exact hcell x (by simp) j hlt a b ha hb hab
    · have hj' : j - (R x).length < (xs.flatMap R).length := by
        rw [List.length_append] at hj; wr_omega
      rw [List.getElem_append_right (by wr_omega)] at ha hb
      have hKget : (K x ++ xs.flatMap K).getD j (emptyCell, 0, 0, fun _ _ => 0) =
          (xs.flatMap K).getD (j - (R x).length) (emptyCell, 0, 0, fun _ _ => 0) := by
        have hkx := hlen x (by simp)
        by_cases hjm : j - (R x).length < (xs.flatMap K).length
        · rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; wr_omega),
            List.getElem_append_right (by wr_omega), List.getD_eq_getElem _ _ hjm]
          congr 1; wr_omega
        · rw [List.getD_eq_default _ _ (by rw [List.length_append]; wr_omega),
            List.getD_eq_default _ _ (by wr_omega)]
      rw [hKget]
      have hch_suf : chordLookup10 (((R x).map (·.2.2.2)).flatten ++
          ((xs.flatMap R).map (·.2.2.2)).flatten) j a b =
          chordLookup10 ((xs.flatMap R).map (·.2.2.2)).flatten (j - (R x).length) a b := by
        unfold chordLookup10
        have hget : ∀ s < 10, (((R x).map (·.2.2.2)).flatten ++
            ((xs.flatMap R).map (·.2.2.2)).flatten).getD (10 * j + s) 0 =
            ((xs.flatMap R).map (·.2.2.2)).flatten.getD (10 * (j - (R x).length) + s) 0 := fun s hs => by
          by_cases hbd : 10 * (j - (R x).length) + s < ((xs.flatMap R).map (·.2.2.2)).flatten.length
          · rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hx10]; wr_omega),
              List.getElem_append_right (by wr_omega),
              List.getD_eq_getElem _ _ hbd]
            congr 1; wr_omega
          · rw [List.getD_eq_default _ _ (by rw [List.length_append, hx10]; wr_omega),
              List.getD_eq_default _ _ (by wr_omega)]
        simp only [hget 1 (by wr_omega), hget 2 (by wr_omega), hget 3 (by wr_omega),
          hget 4 (by wr_omega), hget 5 (by wr_omega), hget 6 (by wr_omega),
          hget 7 (by wr_omega), hget 8 (by wr_omega), hget 9 (by wr_omega)]
      rw [hch_suf]
      exact ih (fun y hy => h10 y (by simp [hy])) (fun y hy => hlen y (by simp [hy]))
        (fun y hy => hcell y (by simp [hy])) (j - (R x).length) hj' a b ha hb hab

/-- The 10-word chord table `lhRunSphChordTab` has length `10 * (lhRunSphPieceRecs ...).length`. -/
theorem lhRunSphChordTab_length (cr : LetterHandleCropDet) (rc : Fin 2 → LetterCrossRectDet)
    (rfA : LetterRefinedDet) (rfR : Fin 2 → LetterRefinedDet) (sp : LetterHandleSphereDet) :
    (lhRunSphChordTab cr rc rfA rfR sp).length =
      10 * (lhRunSphPieceRecs cr rc rfA rfR sp).length := by
  have h10 : ∀ r ∈ lhRunSphPieceRecs cr rc rfA rfR sp, r.2.2.2.length = 10 := by
    intro r hr
    unfold lhRunSphPieceRecs at hr
    simp only [List.mem_flatMap, List.mem_filterMap] at hr
    rcases hr with ⟨i, _, k, _, hrec⟩
    unfold lcPieceCellRec at hrec
    split_ifs at hrec
    cases hrec
    rfl
  unfold lhRunSphChordTab
  rw [List.length_flatten, List.map_map]
  have hm : ((lhRunSphPieceRecs cr rc rfA rfR sp).map (List.length ∘ fun r => r.2.2.2)) =
      List.replicate (lhRunSphPieceRecs cr rc rfA rfR sp).length 10 := by
    apply List.ext_getElem (by simp)
    intro j h1 _
    simp [h10 _ (List.getElem_mem _)]
  rw [hm, List.sum_replicate, smul_eq_mul, Nat.mul_comm]

end

end MinorDecomp
