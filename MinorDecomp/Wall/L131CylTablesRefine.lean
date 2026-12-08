module

public import MinorDecomp.Wall.L131CylTablesMath
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Non-Vortex Cell Refinement Recording Per-Cell Base Flag Offsets

Implements and verifies `l131RefineWithBase`, a copy of `rectRefineOrdCells`
(`Nest/BandAlgoRectProcs.lean`) with one additional store `mem[pBase + i] := fc` at the start of
each iteration. For a rendition `R`, entry `i` of `pBase` receives
`(refineOrdPrefix R.map R.cells R.center i).F = l131PinBase R i` in `O(M.F + cells.length)` time.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- Refine all non-vortex cells `i ≠ center` in place like `rectRefineOrdCells`, recording the
pre-refinement flag count `fc` of each cell `i` at `mem[pBase + i]`. -/
wram_def l131RefineWithBase (refineCell : ℕ)
    (t0, t1, t2, lb, fc, nCells, center, pFaces, pNPorts, pP0, pP1, pP2, pTmp, pBase) {
  for i in 0 .. nCells {
    mem[pBase + i] := fc
    if i == center {
      nop := 0
    } else {
      f := mem[pFaces + i]
      np := mem[pNPorts + i]
      p0 := mem[pP0 + i]
      p1 := mem[pP1 + i]
      p2 := mem[pP2 + i]
      fc := refineCell(t0, t1, t2, lb, fc, f, np, p0, p1, p2, pTmp + 3 * i)
      nop := 0
    }
  }
  return fc
}

/-- Cost of `l131RefineWithBase`: strictly linear `O(M.F + cells.length)`. -/
def l131RefineWithBaseCost (F nCells : ℕ) : ℕ := 140 * F + 880 * nCells + 40

/-- Specification of `l131RefineWithBase`: same as `rectRefineOrdCellsSpec`, plus
`Assn.list pBase ((List.range x.cells.length).map fun i => (refineOrdPrefix x.M x.cells x.center i).F)`. -/
def l131RefineWithBaseSpec (w : ℕ) : Spec RectRefineOrdCellsInput where
  pre := fun x args =>
    ⨆ (t0 : ℕ) (t1 : ℕ) (t2 : ℕ) (lb : ℕ) (pFaces : ℕ) (pNPorts : ℕ)
      (pP0 : ℕ) (pP1 : ℕ) (pP2 : ℕ) (pTmp : ℕ) (pBase : ℕ),
      ⌜args = [t0, t1, t2, lb, x.M.F, x.cells.length, x.center,
               pFaces, pNPorts, pP0, pP1, pP2, pTmp, pBase] ∧
        x.M.IsValid ∧
        (∀ i : Fin x.cells.length, i.1 ≠ x.center →
          x.cells[i].ports.Nodup ∧ x.cells[i].ports.length ≤ 3 ∧
          ∃ h : x.cells[i].face < x.M.F, x.M.AppearsAround ⟨x.cells[i].face, h⟩ x.cells[i].ports) ∧
        (∀ i j : Fin x.cells.length, i ≠ j → i.1 ≠ x.center → j.1 ≠ x.center →
          ∀ (hi : x.cells[i].face < x.M.F) (hj : x.cells[j].face < x.M.F),
            ¬ x.M.SameFace ⟨x.cells[i].face, hi⟩ ⟨x.cells[j].face, hj⟩) ∧
        x.M.F + 12 * x.cells.length ≤ x.cap ∧ x.cap + 4 < 2 ^ w ∧
        pFaces + x.cells.length < 2 ^ w ∧ pNPorts + x.cells.length < 2 ^ w ∧
        pP0 + x.cells.length < 2 ^ w ∧ pP1 + x.cells.length < 2 ^ w ∧
        pP2 + x.cells.length < 2 ^ w ∧ pTmp + 3 * x.cells.length < 2 ^ w ∧
        pBase + x.cells.length < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list t0 (tab x.cap x.M.t0N) * Assn.list t1 (tab x.cap x.M.t1N) *
      Assn.list t2 (tab x.cap x.M.t2N) * Assn.list lb (tab x.cap x.M.labN) *
      Assn.list pFaces (x.cells.map Cell.face) *
      Assn.list pNPorts (x.cells.map fun c => c.ports.length) *
      Assn.list pP0 (x.cells.map fun c => cellPortCode c 0) *
      Assn.list pP1 (x.cells.map fun c => cellPortCode c 1) *
      Assn.list pP2 (x.cells.map fun c => cellPortCode c 2) *
      Assn.free pTmp (3 * x.cells.length) *
      Assn.free pBase x.cells.length
  post := fun x args ret =>
    let M' := refineOrdCellsDet x.M x.cells x.center
    ⨆ (t0 : ℕ) (t1 : ℕ) (t2 : ℕ) (lb : ℕ) (pFaces : ℕ) (pNPorts : ℕ)
      (pP0 : ℕ) (pP1 : ℕ) (pP2 : ℕ) (pTmp : ℕ) (pBase : ℕ),
      ⌜args = [t0, t1, t2, lb, x.M.F, x.cells.length, x.center,
               pFaces, pNPorts, pP0, pP1, pP2, pTmp, pBase] ∧
        ret = M'.F ∧ M'.F ≤ x.M.F + 12 * x.cells.length⌝ *
      Assn.list t0 (tab x.cap M'.t0N) * Assn.list t1 (tab x.cap M'.t1N) *
      Assn.list t2 (tab x.cap M'.t2N) * Assn.list lb (tab x.cap M'.labN) *
      Assn.list pFaces (x.cells.map Cell.face) *
      Assn.list pNPorts (x.cells.map fun c => c.ports.length) *
      Assn.list pP0 (x.cells.map fun c => cellPortCode c 0) *
      Assn.list pP1 (x.cells.map fun c => cellPortCode c 1) *
      Assn.list pP2 (x.cells.map fun c => cellPortCode c 2) *
      Assn.block pTmp (3 * x.cells.length) *
      Assn.list pBase ((List.range x.cells.length).map fun i =>
        (refineOrdPrefix x.M x.cells x.center i).F)

end

private theorem sum_faceLength_disjoint' {M : Map} (hM : M.IsClosed)
    (fs : List (Fin M.F))
    (hdist : ∀ a b : Fin fs.length, a ≠ b → ¬ M.SameFace fs[a] fs[b]) :
    (fs.map M.faceLength).sum ≤ M.F := by
  classical
  have hpart : ∀ k (hk : k ≤ fs.length),
      ((fs.take k).map M.faceLength).sum =
        (Finset.univ.filter fun z : Fin M.F => ∃ i : Fin k, M.SameFaceOrbit fs[i.1] z).card := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.take_add_one, List.getElem?_eq_getElem (by wr_omega), Option.toList_some,
          List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih (by wr_omega)]
      let S1 := Finset.univ.filter fun z : Fin M.F => ∃ i : Fin k, M.SameFaceOrbit fs[i.1] z
      let S2 := Finset.univ.filter fun z : Fin M.F => M.SameFaceOrbit fs[k] z
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        rintro z hz1 hz2
        simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
        obtain ⟨i, m1, hm1⟩ := hz1
        obtain ⟨m2, hm2⟩ := hz2
        have hne : (⟨i.1, by wr_omega⟩ : Fin fs.length) ≠ ⟨k, by wr_omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp only at this; wr_omega
        have hsf1 : M.SameFace fs[i.1] z := hm1 ▸ M.sameFace_faceStep_iterate _ m1
        have hsf2 : M.SameFace fs[k] z := hm2 ▸ M.sameFace_faceStep_iterate _ m2
        exact hdist _ _ hne (hsf1.trans hsf2.symm)
      have hunion : (Finset.univ.filter fun z : Fin M.F => ∃ i : Fin (k + 1), M.SameFaceOrbit fs[i.1] z) =
          S1 ∪ S2 := by
        ext z; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi⟩
          by_cases hik : i.1 < k
          · exact Or.inl ⟨⟨i.1, hik⟩, hi⟩
          · have hke : i.1 = k := by wr_omega
            exact Or.inr (by simpa [hke] using hi)
        · rintro (⟨i, hi⟩ | hk')
          · exact ⟨⟨i.1, by wr_omega⟩, hi⟩
          · exact ⟨⟨k, by wr_omega⟩, hk'⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      congr 1
      have hcard : S2.card = M.faceLength fs[k] := by
        rw [← hM.card_faceOrbit_eq_faceLength fs[k], Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact hcard.symm
  have hfull := hpart fs.length le_rfl
  rw [List.take_length] at hfull
  rw [hfull]
  have hle := Finset.card_le_univ (Finset.univ.filter fun z : Fin M.F =>
    ∃ i : Fin fs.length, M.SameFaceOrbit fs[i.1] z)
  simpa [Fintype.card_fin] using hle

private theorem refineOrdPrefix_succ' (M : NodeMap) (cells : List Cell) (center : ℕ)
    {k : ℕ} (hk : k < cells.length) :
    refineOrdPrefix M cells center (k + 1) =
      if k = center then refineOrdPrefix M cells center k
      else refineCellDet (refineOrdPrefix M cells center k) cells[k] := by
  unfold refineOrdPrefix
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hk])]
  simp only [List.getElem_finRange, Option.toList_some, List.filter_append, List.filter_cons,
    List.filter_nil]
  by_cases hkc : k = center
  · simp [hkc]
  · simp only [Fin.val_cast, Fin.getElem_fin, decide_eq_true hkc, ite_true,
      ite_eq_right hkc, List.map_append, List.map_singleton]
    have hfold : ∀ (M0 : NodeMap) (l : List Cell) (c : Cell),
        refineCellsListDet M0 (l ++ [c]) = refineCellDet (refineCellsListDet M0 l) c := by
      intro M0 l c
      induction l generalizing M0 with
      | nil => rfl
      | cons a l ih => exact ih (refineCellDet M0 a)
    exact hfold M _ _

set_option maxHeartbeats 1200000 in
/-- `l131RefineWithBase` meets `l131RefineWithBaseSpec` in `140 * M.F + 880 * cells.length + 40`
steps. -/
public theorem l131RefineWithBase_meets {w : ℕ} {p : Program} {fn refineCell : ℕ}
    (hp : p.procs[fn]? = some (l131RefineWithBase refineCell))
    (href : Meets w p refineCell ((rectRefineCellSpec w).withCost fun x _ =>
      rectRefineCellCost (if h : x.c.face < x.M.F then x.M.faceLength ⟨x.c.face, h⟩ else 0))) :
    Meets w p fn ((l131RefineWithBaseSpec w).withCost fun x _ =>
      l131RefineWithBaseCost x.M.F x.cells.length) := by
  sep_enter x with hMv hord hdist hcap hwcap hpF hpN hp0 hp1 hp2 hpT hpB hw4
  let remFaceSum (k : ℕ) : ℕ :=
    (((List.finRange x.cells.length).drop k).filter (fun i => decide (i.1 ≠ x.center))).map
      (fun i => if h : x.cells[i].face < x.M.F then x.M.faceLength ⟨x.cells[i].face, h⟩ else 0) |>.sum
  let basePref (k : ℕ) : List ℕ :=
    ((List.range k).map fun j => (refineOrdPrefix x.M x.cells x.center j).F) ++
      List.replicate (x.cells.length - k) 0
  have hsum0 : remFaceSum 0 ≤ x.M.F := by
    let ord := (List.finRange x.cells.length).filter (fun i => decide (i.1 ≠ x.center))
    have hord_nd : ord.Nodup := (List.nodup_finRange _).filter _
    let fs : List (Fin x.M.F) := ord.pmap (fun i hi => ⟨x.cells[i].face, hi⟩) (fun i hi => by
      simp only [ord, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi
      exact (hord i hi).2.2.choose)
    have hlen_eq : fs.length = ord.length := List.length_pmap
    have hfs_dist : ∀ a b : Fin fs.length, a ≠ b → ¬ x.M.SameFace fs[a] fs[b] := by
      intro a b hab
      have ha : a.1 < ord.length := hlen_eq ▸ a.2
      have hb : b.1 < ord.length := hlen_eq ▸ b.2
      have hi_ne : ord[a.1]'ha ≠ ord[b.1]'hb := fun h =>
        hab (Fin.ext ((List.Nodup.getElem_inj_iff hord_nd).mp h))
      have ha_c : (ord[a.1]'ha).1 ≠ x.center := by
        have hm := List.getElem_mem ha
        simp only [ord, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hm; exact hm
      have hb_c : (ord[b.1]'hb).1 ≠ x.center := by
        have hm := List.getElem_mem hb
        simp only [ord, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hm; exact hm
      have hfa : fs[a] = ⟨x.cells[ord[a.1]'ha].face, (hord _ ha_c).2.2.choose⟩ := by simp [fs]
      have hfb : fs[b] = ⟨x.cells[ord[b.1]'hb].face, (hord _ hb_c).2.2.choose⟩ := by simp [fs]
      rw [hfa, hfb]
      exact hdist _ _ hi_ne ha_c hb_c _ _
    have hmap_eq : (fs.map x.M.toMap.faceLength) =
        ord.map (fun i => if h : x.cells[i].face < x.M.F then x.M.faceLength ⟨x.cells[i].face, h⟩ else 0) := by
      apply List.ext_getElem (by simp [fs])
      intro i h1 h2
      have hi : i < ord.length := by simpa [fs] using h1
      have hi_c : (ord[i]'hi).1 ≠ x.center := by
        have hm := List.getElem_mem hi
        simp only [ord, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hm; exact hm
      have hlt : x.cells[ord[i]'hi].face < x.M.F := (hord _ hi_c).2.2.choose
      simp only [fs, List.getElem_map, List.getElem_pmap, dite_eq_left hlt]
    have := sum_faceLength_disjoint' hMv.1 fs hfs_dist
    rw [hmap_eq] at this
    simpa [remFaceSum, ord] using this
  have hpref_spec : ∀ k ≤ x.cells.length,
      let Mk := refineOrdPrefix x.M x.cells x.center k
      Mk.IsValid ∧ x.M.F ≤ Mk.F ∧ Mk.F ≤ x.M.F + 12 * k ∧
      (∀ (i : Fin x.cells.length) (_ : k ≤ i.1) (hic : i.1 ≠ x.center),
        ∃ h : x.cells[i].face < Mk.F,
          Mk.AppearsAround ⟨x.cells[i].face, h⟩ x.cells[i].ports ∧
          Mk.faceLength ⟨x.cells[i].face, h⟩ =
            x.M.faceLength ⟨x.cells[i].face, (hord i hic).2.2.choose⟩) := by
    intro k hk
    let ordPref := ((List.finRange x.cells.length).take k).filter (fun i => decide (i.1 ≠ x.center))
    have hnd_p : ordPref.Nodup := ((List.nodup_finRange _).sublist (List.take_sublist _ _)).filter _
    let csP : List Cell := ordPref.map fun i => x.cells[i]
    have hcsP_props : ∀ c ∈ csP, c.ports.Nodup ∧ c.ports.length ≤ 3 ∧
        ∃ h : c.face < x.M.F, x.M.AppearsAround ⟨c.face, h⟩ c.ports := by
      intro c hc
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      simp only [ordPref, List.mem_filter, decide_eq_true_eq] at hi
      exact hord i hi.2
    have hcsP_dist : ∀ a b : Fin csP.length, a ≠ b →
        ∀ (ha : csP[a].face < x.M.F) (hb : csP[b].face < x.M.F),
          ¬ x.M.SameFace ⟨csP[a].face, ha⟩ ⟨csP[b].face, hb⟩ := by
      intro a b hab ha hb
      have ha' : a.1 < ordPref.length := by simpa [csP] using a.2
      have hb' : b.1 < ordPref.length := by simpa [csP] using b.2
      have hne : ordPref[a.1]'ha' ≠ ordPref[b.1]'hb' := fun h =>
        hab (Fin.ext ((List.Nodup.getElem_inj_iff hnd_p).mp h))
      have hac : (ordPref[a.1]'ha').1 ≠ x.center := by
        have := List.getElem_mem ha'; simp only [ordPref, List.mem_filter, decide_eq_true_eq] at this; exact this.2
      have hbc : (ordPref[b.1]'hb').1 ≠ x.center := by
        have := List.getElem_mem hb'; simp only [ordPref, List.mem_filter, decide_eq_true_eq] at this; exact this.2
      have hca : csP[a] = x.cells[ordPref[a.1]'ha'] := by simp [csP]
      have hcb : csP[b] = x.cells[ordPref[b.1]'hb'] := by simp [csP]
      have hfa : (⟨csP[a].face, ha⟩ : Fin x.M.F) = ⟨x.cells[ordPref[a.1]'ha'].face, hca ▸ ha⟩ := by
        congr 1; exact congrArg Cell.face hca
      have hfb : (⟨csP[b].face, hb⟩ : Fin x.M.F) = ⟨x.cells[ordPref[b.1]'hb'].face, hcb ▸ hb⟩ := by
        congr 1; exact congrArg Cell.face hcb
      rw [hfa, hfb]; exact hdist _ _ hne hac hbc _ _
    obtain ⟨ms, hms_eq⟩ := refineCellsListDet_spec hMv csP hcsP_props hcsP_dist
    have hF_le12 : ∀ (M0 : NodeMap) (l : List Cell), (refineCellsListDet M0 l).F ≤ M0.F + 12 * l.length := by
      intro M0 l
      induction l generalizing M0 with
      | nil => simp [refineCellsListDet]
      | cons c l ih =>
        have hstep : (refineCellDet M0 c).F ≤ M0.F + 12 := by
          unfold refineCellDet; split_ifs
          · unfold refineCellAtCorners
            generalize (scanFaceCornersDet M0 _ _).map (fun t => t.2.1) = cs
            rcases cs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> dsimp only <;> wr_omega
          · wr_omega
        have := ih (refineCellDet M0 c)
        simp only [refineCellsListDet, List.length_cons] at this ⊢; wr_omega
    have hord_len : csP.length ≤ k := by
      have h1 : ordPref.length ≤ ((List.finRange x.cells.length).take k).length := List.length_filter_le _ _
      simp only [csP, List.length_map, List.length_take, List.length_finRange] at h1 ⊢; wr_omega
    have hMk_eq : refineOrdPrefix x.M x.cells x.center k = ms.M'.toNodeMap := hms_eq.symm
    refine ⟨hMk_eq ▸ ms.valid.1, hMk_eq ▸ ms.hF, le_trans (hF_le12 x.M csP) (by wr_omega), fun i hik hic => ?_⟩
    obtain ⟨hf0, happ0⟩ := (hord i hic).2.2
    have hunt : ∀ c ∈ csP, ∀ hcf : c.face < x.M.F, ¬ x.M.SameFace ⟨c.face, hcf⟩ ⟨x.cells[i].face, hf0⟩ := by
      intro c hc hcf
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
      simp only [ordPref, List.mem_filter, decide_eq_true_eq] at hj
      have hj_lt : j.1 < k := by
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hj.1
        simp only [List.length_take, List.length_finRange, Nat.min_eq_left hk] at hidx
        simp only [List.getElem_take, List.getElem_finRange] at hget
        have hv : idx = j.1 := by simpa using congrArg Fin.val hget
        wr_omega
      exact hdist j i (fun h => by rw [h] at hj_lt; wr_omega) hj.2 hic hcf hf0
    have hf_mk : x.cells[i].face < ms.M'.toNodeMap.F := Nat.lt_of_lt_of_le hf0 ms.hF
    have hfl_eq : ms.M'.toNodeMap.faceLength ⟨x.cells[i].face, hf_mk⟩ = x.M.faceLength ⟨x.cells[i].face, hf0⟩ := by
      have hiter : ∀ t, ms.M'.toNodeMap.faceStep^[t] ⟨x.cells[i].face, hf_mk⟩ =
          ⟨(x.M.faceStep^[t] ⟨x.cells[i].face, hf0⟩).1,
            Nat.lt_of_lt_of_le (x.M.faceStep^[t] ⟨x.cells[i].face, hf0⟩).2 ms.hF⟩ := by
        intro t; induction t with
        | zero => rfl
        | succ t iht =>
          rw [Function.iterate_succ_apply', iht, Function.iterate_succ_apply']
          exact ms.untouched_faceStep _ (fun c hc hcf h =>
            hunt c hc hcf (h.trans (x.M.toMap.sameFace_faceStep_iterate _ t).symm))
      apply le_antisymm
      · exact (show Function.IsPeriodicPt ms.M'.toNodeMap.faceStep (x.M.faceLength ⟨x.cells[i].face, hf0⟩)
          ⟨x.cells[i].face, hf_mk⟩ from by
          show ms.M'.toNodeMap.faceStep^[x.M.faceLength ⟨x.cells[i].face, hf0⟩] ⟨x.cells[i].face, hf_mk⟩ = _
          rw [hiter, x.M.toMap.faceStep_iterate_faceLength]).minimalPeriod_le (hMv.1.faceLength_pos _)
      · exact (show Function.IsPeriodicPt x.M.faceStep (ms.M'.toNodeMap.faceLength ⟨x.cells[i].face, hf_mk⟩)
          ⟨x.cells[i].face, hf0⟩ from by
          have h1 := ms.M'.toNodeMap.toMap.faceStep_iterate_faceLength ⟨x.cells[i].face, hf_mk⟩
          rw [hiter] at h1
          have h2 : (x.M.faceStep^[ms.M'.toNodeMap.faceLength ⟨x.cells[i].face, hf_mk⟩] ⟨x.cells[i].face, hf0⟩).1 =
              x.cells[i].face := congrArg Fin.val h1
          exact Fin.ext h2).minimalPeriod_le (ms.valid.1.1.faceLength_pos _)
    rw [hMk_eq]
    refine ⟨hf_mk, ms.untouched_appears ⟨x.cells[i].face, hf0⟩ hunt _ happ0, hfl_eq⟩
  have hfree0 : Assn.free pTmp (3 * x.cells.length) =
      Assn.block pTmp (3 * 0) * Assn.free (pTmp + 3 * 0) (3 * (x.cells.length - 0)) := by
    simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero, Assn.block_zero, one_mul]
  have hbase0 : Assn.free pBase x.cells.length = Assn.list pBase (basePref 0) := by
    simp [Assn.free, basePref]
  sep_apply hfree0; sep_apply hbase0
  sep_for (fun i (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let Mi := refineOrdPrefix x.M x.cells x.center i
    ⟨[t0, t1, t2, lb, Mi.F, x.cells.length, x.center,
      pFaces, pNPorts, pP0, pP1, pP2, pTmp, pBase, i,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
     i ≤ x.cells.length,
     140 * remFaceSum i + 850 * (x.cells.length - i) + 4,
     [Assn.list t0 (tab x.cap Mi.t0N), Assn.list t1 (tab x.cap Mi.t1N),
      Assn.list t2 (tab x.cap Mi.t2N), Assn.list lb (tab x.cap Mi.labN),
      Assn.list pFaces (x.cells.map Cell.face),
      Assn.list pNPorts (x.cells.map fun c => c.ports.length),
      Assn.list pP0 (x.cells.map fun c => cellPortCode c 0),
      Assn.list pP1 (x.cells.map fun c => cellPortCode c 1),
      Assn.list pP2 (x.cells.map fun c => cellPortCode c 2),
      Assn.block pTmp (3 * i),
      Assn.free (pTmp + 3 * i) (3 * (x.cells.length - i)),
      Assn.list pBase (basePref i)]⟩) with ⟨nop0, f0, np0, p00, p10, p20⟩
  · have hi_lt : i < x.cells.length := by wr_omega
    have hstep_pref := refineOrdPrefix_succ' x.M x.cells x.center hi_lt
    have hrem_step : remFaceSum i =
        (if i = x.center then 0
         else if h : x.cells[i].face < x.M.F then x.M.faceLength ⟨x.cells[i].face, h⟩ else 0) +
        remFaceSum (i + 1) := by
      dsimp only [remFaceSum]
      have hdrop : (List.finRange x.cells.length).drop i =
          ⟨i, hi_lt⟩ :: (List.finRange x.cells.length).drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hi_lt])]; simp
      rw [hdrop, List.filter_cons]
      by_cases hic : i = x.center <;> simp [hic]
    have hsplit_tmp : Assn.free (pTmp + 3 * i) (3 * (x.cells.length - i)) =
        Assn.free (pTmp + 3 * i) 3 * Assn.free (pTmp + 3 * (i + 1)) (3 * (x.cells.length - (i + 1))) := by
      rw [show pTmp + 3 * (i + 1) = (pTmp + 3 * i) + 3 by wr_omega, ← Assn.free_add']
      congr 1; wr_omega
    have hbp_len : (basePref i).length = x.cells.length := by simp [basePref]; wr_omega
    have hbp_set : (basePref i).set i (refineOrdPrefix x.M x.cells x.center i).F =
        basePref (i + 1) := by
      have h1 := surf_set_acc
        (acc := (List.range i).map fun j => (refineOrdPrefix x.M x.cells x.center j).F)
        (r := x.cells.length - i) (by wr_omega) (refineOrdPrefix x.M x.cells x.center i).F
      have hal : ((List.range i).map fun j => (refineOrdPrefix x.M x.cells x.center j).F).length = i := by
        simp
      rw [hal] at h1
      simpa only [basePref, List.range_succ, List.map_append, List.map_singleton,
        show x.cells.length - i - 1 = x.cells.length - (i + 1) by wr_omega] using h1
    obtain ⟨hMi_val, hMi_Fge, hMi_Fle, hMi_rem⟩ := hpref_spec i (by wr_omega)
    sep_apply hsplit_tmp
    sep_step; rw [hbp_set]
    sep_step
    · have hblock_merge : Assn.block pTmp (3 * i) * Assn.free (pTmp + 3 * i) 3 ≤
          Assn.block pTmp (3 * (i + 1)) := by
        rw [show 3 * (i + 1) = 3 * i + 3 by wr_omega, Assn.block_add]
        exact Assn.mul_le_mul_of_le le_rfl (Assn.free_le_block _ _)
      sep_apply hblock_merge
      have hpref_eq : refineOrdPrefix x.M x.cells x.center (i + 1) = refineOrdPrefix x.M x.cells x.center i := by
        rw [hstep_pref, ite_eq_left hcond]
      have hrem_eq : remFaceSum i = remFaceSum (i + 1) := by
        rw [hrem_step, ite_eq_left hcond, Nat.zero_add]
      sep_run
      all_goals rw [hpref_eq]
    · obtain ⟨hfi, happ_i, hfl_i⟩ := hMi_rem ⟨i, hi_lt⟩ le_rfl hcond
      have hfi' : x.cells[i].face < (refineOrdPrefix x.M x.cells x.center i).F := hfi
      have happ_i' : (refineOrdPrefix x.M x.cells x.center i).AppearsAround ⟨x.cells[i].face, hfi'⟩ x.cells[i].ports := happ_i
      have hci_nd : x.cells[i].ports.Nodup := (hord ⟨i, hi_lt⟩ hcond).1
      have hci_le3 : x.cells[i].ports.length ≤ 3 := (hord ⟨i, hi_lt⟩ hcond).2.1
      have hci_f0 : x.cells[i].face < x.M.F := (hord ⟨i, hi_lt⟩ hcond).2.2.choose
      sep_step; sep_step; sep_step; sep_step; sep_step
      sep_step from (⟨refineOrdPrefix x.M x.cells x.center i, x.cap, x.cells[i]⟩ : RectRefineCellInput)
      have hblock_merge : Assn.block pTmp (3 * i) * Assn.block (pTmp + 3 * i) 3 =
          Assn.block pTmp (3 * (i + 1)) := by
        rw [show 3 * (i + 1) = 3 * i + 3 by wr_omega, Assn.block_add]
      sep_apply hblock_merge
      have hL_cell : (if h : x.cells[i].face < (refineOrdPrefix x.M x.cells x.center i).F then
          (refineOrdPrefix x.M x.cells x.center i).faceLength ⟨x.cells[i].face, h⟩ else 0) =
          x.M.faceLength ⟨x.cells[i].face, hci_f0⟩ := by
        rw [dite_eq_left hfi']; exact hfl_i
      have hpref_eq : refineOrdPrefix x.M x.cells x.center (i + 1) =
          refineCellDet (refineOrdPrefix x.M x.cells x.center i) x.cells[i] := by
        rw [hstep_pref, ite_eq_right hcond]
      sep_run
      all_goals first
        | exact ⟨hfi', happ_i'⟩
        | (rw [hL_cell, hrem_step, ite_eq_right hcond, dite_eq_left hci_f0]
           dsimp only [rectRefineCellCost, rectScanCellCost]; wr_omega)
  · have hfin_eq : refineOrdPrefix x.M x.cells x.center x.cells.length =
        refineOrdCellsDet x.M x.cells x.center := by
      unfold refineOrdPrefix refineOrdCellsDet
      rw [List.take_of_length_le (by simp)]
    have hbase_fin : basePref x.cells.length =
        (List.range x.cells.length).map fun i => (refineOrdPrefix x.M x.cells x.center i).F := by
      simp [basePref]
    obtain ⟨_, _, hFle, _⟩ := hpref_spec x.cells.length le_rfl
    have hfree0' : Assn.free (pTmp + 3 * x.cells.length) (3 * (x.cells.length - x.cells.length)) = 1 := by
      simp [Assn.free]
    sep_apply hfree0'
    rw [hbase_fin]
    sep_run
    rw [← hfin_eq]; exact hFle
  · dsimp only [l131RefineWithBaseCost]; wr_omega

end MinorDecomp.Wall
