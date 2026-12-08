module

public import MinorDecomp.Wall.L131CylSpec
public import MinorDecomp.Wall.L131CylTablesMath
public import MinorDecomp.Wall.Lemma131PrepDriver
public import MinorDecomp.Wall.Lemma131PeelHelpers
public import MinorDecomp.Nest.ScanAlgo
import MinorDecomp.Wall.Lemma131UnpackCells
import MinorDecomp.Nest.BandAlgoRectRefineMath
import MinorDecomp.Wram.FastArithHook

/-!
# Mathematical Lemmas for the Cycle-Mask Program of Lemma 13.1 (`L131CylMasks`)

Pure definitions and structural bridges used by `L131CylMasksProcs` and `L131CylMasks` to write the
inner-edge masks of the `σ` cycles in `encodeCylinder` (`lem:wall-state`, Section 13) of M.
Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of
November 27, 2026):

- `l131RingStart`: start offset of cycle `i` inside `encodeCycles Cs`, with slice and
  separation-logic splitting lemmas extracting `Cs[i].verts` and `Cs[i].edges`.
- `l131MaskRow`: the `m`-word `0/1` inner-edge mask row from a face-side array `side` and
  `edgeToCellPrefix`, together with the table-lookup equivalence to `l131PinShrunk R false i`.
- `l131PinBase_add_four_le`, `l131PinBase_add_twelve_le`, `l131PinShrunk_lt_F`, and
  `l131Cyl_traceGnd_pre`: flag-count and `traceGndFromDescSpec` preconditions derived from
  `refineOrdPrefix` and `refineCellsListDet_spec`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 1. Cycle Start Offsets and `encodeCycles` Slicing -/

@[expose] public section

/-- Word offset of cycle `i` inside `encodeCycles Cs` (after the leading count word `Cs.length`). -/
def l131RingStart (Cs : List Cycle) (i : ℕ) : ℕ :=
  1 + ((Cs.take i).map fun C => C.encode.length).sum

/-- Inner-edge mask row of length `m` from a face-side array `side` and `edgeToCellPrefix`. -/
def l131MaskRow (R : Rendition) (m : ℕ) (side : List ℕ) : List ℕ :=
  (List.range m).map fun e =>
    if side.getD (l131PinShrunk R false ((edgeToCellPrefix R.cells m R.cells.length).getD e 0)) 0 = 1
    then 1 else 0

/-- First `k` entries of `l131MaskRow R m side`. -/
def l131MaskRowPref (R : Rendition) (m : ℕ) (side : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).map fun e =>
    if side.getD (l131PinShrunk R false ((edgeToCellPrefix R.cells m R.cells.length).getD e 0)) 0 = 1
    then 1 else 0

end

public section

private lemma c1_cycle_encode_length (C : Cycle) :
    C.encode.length = 1 + C.verts.length + 1 + C.edges.length := by
  simp only [Cycle.encode, encList, List.length_append, List.length_cons]
  wr_omega

lemma flatMap_cycle_encode_length (Cs : List Cycle) :
    (Cs.flatMap Cycle.encode).length = (Cs.map fun C => C.encode.length).sum := by
  induction Cs with
  | nil => simp
  | cons c cs ih => simp [List.flatMap_cons, ih]

lemma l131RingStart_succ (Cs : List Cycle) {i : ℕ} (hi : i < Cs.length) :
    l131RingStart Cs (i + 1) =
      l131RingStart Cs i + 1 + (Cs[i]'hi).verts.length + 1 + (Cs[i]'hi).edges.length := by
  unfold l131RingStart
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
    c1_cycle_encode_length]
  wr_omega

lemma l131RingStart_end (Cs : List Cycle) :
    l131RingStart Cs Cs.length = (encodeCycles Cs).length := by
  unfold l131RingStart encodeCycles
  rw [List.take_length, List.length_cons, flatMap_cycle_encode_length]
  wr_omega

lemma l131RingStart_mono (Cs : List Cycle) {i j : ℕ} (hij : i ≤ j) :
    l131RingStart Cs i ≤ l131RingStart Cs j := by
  induction hij with
  | refl => exact le_rfl
  | @step k _ ih =>
    by_cases hk : k < Cs.length
    · rw [l131RingStart_succ Cs hk]; wr_omega
    · have h1 : Cs.take (k + 1) = Cs := List.take_of_length_le (by wr_omega)
      have h2 : Cs.take k = Cs := List.take_of_length_le (by wr_omega)
      unfold l131RingStart at ih ⊢
      rw [h2] at ih
      rw [show k.succ = k + 1 from rfl, h1]
      exact ih

lemma encodeCycles_length_ge (Cs : List Cycle) :
    2 * Cs.length + 1 ≤ (encodeCycles Cs).length := by
  rw [← l131RingStart_end]
  suffices ∀ k ≤ Cs.length, 2 * k + 1 ≤ l131RingStart Cs k from this Cs.length le_rfl
  intro k
  induction k with
  | zero => intro _; simp [l131RingStart]
  | succ k ih =>
    intro hk
    have h1 := ih (by wr_omega)
    rw [l131RingStart_succ Cs (by wr_omega)]
    wr_omega

/-- Decomposition of `encodeCycles Cs` around cycle `i < Cs.length`. -/
lemma encodeCycles_split_at (Cs : List Cycle) {i : ℕ} (hi : i < Cs.length) :
    let pref := Cs.length :: (Cs.take i).flatMap Cycle.encode
    let suf := (Cs.drop (i + 1)).flatMap Cycle.encode
    let C := Cs[i]'hi
    encodeCycles Cs =
      pref ++ [C.verts.length] ++ C.verts ++ [C.edges.length] ++ C.edges ++ suf ∧
    pref.length = l131RingStart Cs i := by
  intro pref suf C
  have hCs : Cs = Cs.take i ++ C :: Cs.drop (i + 1) := by
    have h1 : Cs = Cs.take i ++ Cs.drop i := (List.take_append_drop i Cs).symm
    have h2 : Cs.drop i = C :: Cs.drop (i + 1) := (List.cons_getElem_drop_succ (h := hi)).symm
    exact h1.trans (congrArg (Cs.take i ++ ·) h2)
  constructor
  · unfold encodeCycles
    conv_lhs => rw [hCs]
    simp only [List.flatMap_append, List.flatMap_cons, Cycle.encode, encList, pref, suf]
    rw [← hCs]
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  · simp only [pref, List.length_cons, flatMap_cycle_encode_length, l131RingStart]
    wr_omega

lemma encodeCycles_getD_vLen (Cs : List Cycle) {i : ℕ} (hi : i < Cs.length) :
    (encodeCycles Cs).getD (l131RingStart Cs i) 0 = (Cs[i]'hi).verts.length := by
  obtain ⟨hEq, hPref⟩ := encodeCycles_split_at Cs hi
  let pref := Cs.length :: (Cs.take i).flatMap Cycle.encode
  have h1 : encodeCycles Cs =
      pref ++ (Cs[i]'hi).verts.length ::
        ((Cs[i]'hi).verts ++ (Cs[i]'hi).edges.length :: ((Cs[i]'hi).edges ++ (Cs.drop (i + 1)).flatMap Cycle.encode)) := by
    simpa [pref, List.append_assoc] using hEq
  rw [h1, ← hPref]
  have hlt : pref.length < (pref ++ (Cs[i]'hi).verts.length ::
      ((Cs[i]'hi).verts ++ (Cs[i]'hi).edges.length :: ((Cs[i]'hi).edges ++ (Cs.drop (i + 1)).flatMap Cycle.encode))).length := by
    simp
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_right le_rfl]
  simp

lemma encodeCycles_getD_eLen (Cs : List Cycle) {i : ℕ} (hi : i < Cs.length) :
    (encodeCycles Cs).getD (l131RingStart Cs i + 1 + (Cs[i]'hi).verts.length) 0 =
      (Cs[i]'hi).edges.length := by
  obtain ⟨hEq, hPref⟩ := encodeCycles_split_at Cs hi
  let pref := Cs.length :: (Cs.take i).flatMap Cycle.encode
  let preV := pref ++ [(Cs[i]'hi).verts.length] ++ (Cs[i]'hi).verts
  have hPreV : preV.length = l131RingStart Cs i + 1 + (Cs[i]'hi).verts.length := by
    simp only [preV, List.length_append, List.length_singleton]; dsimp only [pref]; rw [hPref]
  have h1 : encodeCycles Cs =
      preV ++ (Cs[i]'hi).edges.length :: ((Cs[i]'hi).edges ++ (Cs.drop (i + 1)).flatMap Cycle.encode) := by
    simpa [preV, pref, List.append_assoc] using hEq
  rw [h1, ← hPreV]
  have hlt : preV.length < (preV ++ (Cs[i]'hi).edges.length ::
      ((Cs[i]'hi).edges ++ (Cs.drop (i + 1)).flatMap Cycle.encode)).length := by
    simp
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_right le_rfl]
  simp

/-- Separation-logic split of `Assn.list pC (encodeCycles Cs)` around cycle `i < Cs.length`. -/
lemma assn_encodeCycles_split (pC : ℕ) (Cs : List Cycle) {i : ℕ} (hi : i < Cs.length) :
    let st := l131RingStart Cs i
    let C := Cs[i]'hi
    let pref := Cs.length :: (Cs.take i).flatMap Cycle.encode
    let suf := (Cs.drop (i + 1)).flatMap Cycle.encode
    Assn.list pC (encodeCycles Cs) =
      Assn.list pC pref *
      (pC + st ↦ C.verts.length) *
      Assn.list (pC + st + 1) C.verts *
      (pC + st + 1 + C.verts.length ↦ C.edges.length) *
      Assn.list (pC + st + 1 + C.verts.length + 1) C.edges *
      Assn.list (pC + st + 1 + C.verts.length + 1 + C.edges.length) suf := by
  intro st C pref suf
  obtain ⟨hEq, hPref⟩ := encodeCycles_split_at Cs hi
  rw [hEq]
  simp only [Assn.list_append, Assn.list_cons, Assn.list_nil, mul_one,
    List.length_append, List.length_singleton, hPref, st, C, pref, suf, Nat.add_assoc]

/-! ## 2. `l131MaskRow` and Shrunk-Face Table Lookup -/

lemma l131MaskRow_length (R : Rendition) (m : ℕ) (side : List ℕ) :
    (l131MaskRow R m side).length = m := by
  simp [l131MaskRow]

lemma l131MaskRowPref_full (R : Rendition) (m : ℕ) (side : List ℕ) :
    l131MaskRowPref R m side m = l131MaskRow R m side := rfl

lemma l131MaskRowPref_length (R : Rendition) (m : ℕ) (side : List ℕ) (k : ℕ) :
    (l131MaskRowPref R m side k).length = k := by
  simp [l131MaskRowPref]

lemma l131MaskRowPref_succ (R : Rendition) (m : ℕ) (side : List ℕ) (k : ℕ) :
    l131MaskRowPref R m side (k + 1) =
      l131MaskRowPref R m side k ++
        [if side.getD (l131PinShrunk R false ((edgeToCellPrefix R.cells m R.cells.length).getD k 0)) 0 = 1
         then 1 else 0] := by
  simp [l131MaskRowPref, List.range_succ]

/-- The shrunk face computed from the `pPO`, `pBase`, `pFace` tables and `R.center` equals
`l131PinShrunk R false i`. -/
lemma l131PinShrunk_false_eq_tables (R : Rendition) {i : ℕ} (hi : i < R.cells.length) :
    let nC := R.cells.length
    let fP := fun k => (R.cells.getD k emptyCell).ports
    let np := (offsets nC fP).getD (i + 1) 0 - (offsets nC fP).getD i 0
    (if i = R.center then (R.cells.map Cell.face).getD i 0
     else if np = 2 then ((List.range nC).map (l131PinBase R)).getD i 0
     else if np = 3 then ((List.range nC).map (l131PinBase R)).getD i 0 + 2
     else (R.cells.map Cell.face).getD i 0) = l131PinShrunk R false i := by
  intro nC fP np
  have hnp : np = (R.cells[i]'hi).ports.length := by
    dsimp only [np]
    rw [offsets_getD fP (by wr_omega : i + 1 ≤ nC), offsets_getD fP (by wr_omega : i ≤ nC),
      start_succ, Nat.add_sub_cancel_left]
    simp only [fP, List.getD_eq_getElem _ _ hi]
  have hface : (R.cells.map Cell.face).getD i 0 = (R.cells[i]'hi).face := by
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map]
  have hbase : ((List.range nC).map (l131PinBase R)).getD i 0 = l131PinBase R i := by
    rw [List.getD_eq_getElem _ _ (by simp [nC, hi]), List.getElem_map, List.getElem_range]
  unfold l131PinShrunk
  rw [dite_eq_left hi, hnp, hface, hbase]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-! ## 3. `refineOrdPrefix` Bounds and `traceGndFromDescSpec` Preconditions -/

private lemma refineCellAtCorners_F_bounds (M : NodeMap) (cs : List (Fin M.F)) :
    M.F ≤ (refineCellAtCorners M cs).F ∧ (refineCellAtCorners M cs).F ≤ M.F + 12 := by
  match cs with
  | [x₀, x₁] => unfold refineCellAtCorners; dsimp only [NodeMap.addEdge, Map.addEdge]; wr_omega
  | [x₀, x₁, x₂] => unfold refineCellAtCorners; dsimp only [NodeMap.addEdge, Map.addEdge]; wr_omega
  | [] | [_] | _ :: _ :: _ :: _ :: _ => simp [refineCellAtCorners]

private lemma refineCellDet_F_ge (M : NodeMap) (c : Cell) : M.F ≤ (refineCellDet M c).F := by
  unfold refineCellDet; split_ifs; exact (refineCellAtCorners_F_bounds M _).1; exact le_rfl

private lemma refineCellsListDet_F_ge (M : NodeMap) (cs : List Cell) :
    M.F ≤ (refineCellsListDet M cs).F := by
  induction cs generalizing M with
  | nil => exact le_rfl
  | cons c rest ih => exact le_trans (refineCellDet_F_ge M c) (ih (refineCellDet M c))

private lemma refineOrdPrefix_succ_m (M : NodeMap) (cells : List Cell) (center : ℕ)
    {k : ℕ} (hk : k < cells.length) :
    refineOrdPrefix M cells center (k + 1) =
      if k = center then refineOrdPrefix M cells center k
      else refineCellDet (refineOrdPrefix M cells center k) (cells[k]'hk) := by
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

private lemma refineOrdPrefix_full_m (M : NodeMap) (cells : List Cell) (center : ℕ) :
    refineOrdPrefix M cells center cells.length = refineOrdCellsDet M cells center := by
  unfold refineOrdPrefix refineOrdCellsDet
  rw [List.take_of_length_le (by simp)]

private lemma refineOrdPrefix_F_mono (M : NodeMap) (cells : List Cell) (center : ℕ)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ cells.length) :
    (refineOrdPrefix M cells center j).F ≤ (refineOrdPrefix M cells center k).F := by
  induction hjk with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hm : m < cells.length := by wr_omega
    rw [refineOrdPrefix_succ_m M cells center hm]
    split_ifs
    · exact ih (by wr_omega)
    · exact le_trans (ih (by wr_omega)) (refineCellDet_F_ge _ _)

lemma l131PinMap_F_ge (R : Rendition) : R.map.F ≤ (l131PinMap R).F := by
  unfold l131PinMap refineOrdCellsDet
  exact refineCellsListDet_F_ge R.map _

private lemma refineOrdPrefix_cell_ready {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) {i : ℕ} (hi : i < R.cells.length) :
    let Mi := refineOrdPrefix R.map R.cells R.center i
    Mi.IsValid ∧ R.map.F ≤ Mi.F ∧
      ∃ hf : (R.cells[i]'hi).face < Mi.F,
        Mi.AppearsAround ⟨(R.cells[i]'hi).face, hf⟩ (R.cells[i]'hi).ports := by
  intro Mi
  let ordPref : List (Fin R.cells.length) :=
    ((List.finRange R.cells.length).take i).filter (fun j => decide (j.1 ≠ R.center))
  have hnd : ordPref.Nodup := ((List.nodup_finRange _).take).filter _
  let cs : List Cell := ordPref.map (fun j => R.cells[j])
  have hcs_len : cs.length = ordPref.length := List.length_map _
  have hcs : ∀ c ∈ cs, c.ports.Nodup ∧ c.ports.length ≤ 3 ∧
      ∃ h : c.face < R.map.F, R.map.AppearsAround ⟨c.face, h⟩ c.ports := by
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
    simp only [ordPref, List.mem_filter, decide_eq_true_eq] at hj
    obtain ⟨hnd_p, _, _, hf, happ⟩ := hR.cell_props (List.getElem_mem j.2)
    exact ⟨hnd_p, hCyl.2 j hj.2, hf, happ⟩
  have hdist : ∀ a b : Fin cs.length, a ≠ b →
      ∀ (ha : cs[a].face < R.map.F) (hb : cs[b].face < R.map.F),
        ¬ R.map.SameFace ⟨cs[a].face, ha⟩ ⟨cs[b].face, hb⟩ := by
    intro a b hab ha hb
    have ha' : a.1 < ordPref.length := hcs_len ▸ a.2
    have hb' : b.1 < ordPref.length := hcs_len ▸ b.2
    have hj_ne : ordPref[a.1]'ha' ≠ ordPref[b.1]'hb' := fun h =>
      hab (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h))
    have hca : cs[a] = R.cells[ordPref[a.1]'ha'] := by simp [cs]
    have hcb : cs[b] = R.cells[ordPref[b.1]'hb'] := by simp [cs]
    have hfa : (⟨cs[a].face, ha⟩ : Fin R.map.F) = ⟨R.cells[ordPref[a.1]'ha'].face, hca ▸ ha⟩ := by
      congr 1; exact congrArg Cell.face hca
    have hfb : (⟨cs[b].face, hb⟩ : Fin R.map.F) = ⟨R.cells[ordPref[b.1]'hb'].face, hcb ▸ hb⟩ := by
      congr 1; exact congrArg Cell.face hcb
    rw [hfa, hfb]
    exact hR.cells_face_disjoint hj_ne (hca ▸ ha) (hcb ▸ hb)
  obtain ⟨ms, hms_eq⟩ := refineCellsListDet_spec hR.map_valid cs hcs hdist
  have hMi_eq : Mi = ms.M'.toNodeMap := hms_eq.symm
  obtain ⟨_, _, _, hfi0, happ0⟩ := hR.cell_props (List.getElem_mem hi)
  have hF_le : R.map.F ≤ Mi.F := by rw [hMi_eq]; exact ms.hF
  have hfi : (R.cells[i]'hi).face < Mi.F := Nat.lt_of_lt_of_le hfi0 hF_le
  have hunt : ∀ c ∈ cs, ∀ hcf : c.face < R.map.F,
      ¬ R.map.SameFace ⟨c.face, hcf⟩ ⟨(R.cells[i]'hi).face, hfi0⟩ := by
    intro c hc hcf
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
    simp only [ordPref, List.mem_filter] at hj
    have hj_lt : j.1 < i := by
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hj.1
      have hk' : k < i := by simp at hk; wr_omega
      have hval : j.1 = k := by
        have := congrArg Fin.val hget
        simp [List.getElem_take, List.getElem_finRange] at this
        wr_omega
      wr_omega
    have hj_ne : j ≠ ⟨i, hi⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; wr_omega
    exact hR.cells_face_disjoint hj_ne hcf hfi0
  refine ⟨by rw [hMi_eq]; exact ms.valid.1, hF_le, ?_⟩
  rw [hMi_eq]
  exact ⟨Nat.lt_of_lt_of_le hfi0 ms.hF, ms.untouched_appears ⟨(R.cells[i]'hi).face, hfi0⟩ hunt _ happ0⟩

/-- For a non-centre cell with 2 terminals, `l131PinBase R i + 4 ≤ (l131PinMap R).F`. -/
lemma l131PinBase_add_four_le {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) {i : ℕ} (hi : i < R.cells.length)
    (hne : i ≠ R.center) (hp2 : (R.cells[i]'hi).ports.length = 2) :
    l131PinBase R i + 4 ≤ (l131PinMap R).F := by
  obtain ⟨hMi_val, _, hfi, happ⟩ := refineOrdPrefix_cell_ready hR hCyl hi
  obtain ⟨hnd, _, _, _, _⟩ := hR.cell_props (List.getElem_mem hi)
  have hscan := (scanFaceCornersDet_spec hMi_val hnd happ).1
  have hlen : (scanFaceCornersDet (refineOrdPrefix R.map R.cells R.center i) ⟨(R.cells[i]'hi).face, hfi⟩
      (R.cells[i]'hi).ports).length = 2 := by wr_omega
  have hstep : (refineOrdPrefix R.map R.cells R.center (i + 1)).F = l131PinBase R i + 4 := by
    rw [refineOrdPrefix_succ_m R.map R.cells R.center hi, ite_eq_right hne]
    unfold refineCellDet l131PinBase
    rw [dite_eq_left ⟨hfi, Or.inl hp2⟩]
    cases hres : scanFaceCornersDet (refineOrdPrefix R.map R.cells R.center i)
        ⟨(R.cells[i]'hi).face, hfi⟩ (R.cells[i]'hi).ports with
    | nil => simp [hres] at hlen
    | cons a l1 =>
      cases l1 with
      | nil => simp [hres] at hlen
      | cons b l2 =>
        cases l2 with
        | cons _ _ => simp [hres] at hlen
        | nil => rfl
  have hmono := refineOrdPrefix_F_mono R.map R.cells R.center (by wr_omega : i + 1 ≤ R.cells.length) le_rfl
  rw [refineOrdPrefix_full_m] at hmono
  change _ ≤ (refineOrdCellsDet R.map R.cells R.center).F
  wr_omega

/-- For a non-centre cell with 3 terminals, `l131PinBase R i + 12 ≤ (l131PinMap R).F`. -/
lemma l131PinBase_add_twelve_le {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) {i : ℕ} (hi : i < R.cells.length)
    (hne : i ≠ R.center) (hp3 : (R.cells[i]'hi).ports.length = 3) :
    l131PinBase R i + 12 ≤ (l131PinMap R).F := by
  obtain ⟨hMi_val, _, hfi, happ⟩ := refineOrdPrefix_cell_ready hR hCyl hi
  obtain ⟨hnd, _, _, _, _⟩ := hR.cell_props (List.getElem_mem hi)
  have hscan := (scanFaceCornersDet_spec hMi_val hnd happ).1
  have hlen : (scanFaceCornersDet (refineOrdPrefix R.map R.cells R.center i) ⟨(R.cells[i]'hi).face, hfi⟩
      (R.cells[i]'hi).ports).length = 3 := by wr_omega
  have hstep : (refineOrdPrefix R.map R.cells R.center (i + 1)).F = l131PinBase R i + 12 := by
    rw [refineOrdPrefix_succ_m R.map R.cells R.center hi, ite_eq_right hne]
    unfold refineCellDet l131PinBase
    rw [dite_eq_left ⟨hfi, Or.inr hp3⟩]
    cases hres : scanFaceCornersDet (refineOrdPrefix R.map R.cells R.center i)
        ⟨(R.cells[i]'hi).face, hfi⟩ (R.cells[i]'hi).ports with
    | nil => simp [hres] at hlen
    | cons a l1 =>
      cases l1 with
      | nil => simp [hres] at hlen
      | cons b l2 =>
        cases l2 with
        | nil => simp [hres] at hlen
        | cons c l3 =>
          cases l3 with
          | cons _ _ => simp [hres] at hlen
          | nil =>
            change (((_ : NodeMap).addEdge _ _).addEdge _ _).F = _
            have h1 : ∀ (N : NodeMap) (x y : Fin N.F), (N.addEdge x y).F = N.F + 4 := fun _ _ _ => rfl
            rw [h1, h1, h1]
  have hmono := refineOrdPrefix_F_mono R.map R.cells R.center (by wr_omega : i + 1 ≤ R.cells.length) le_rfl
  rw [refineOrdPrefix_full_m] at hmono
  change _ ≤ (refineOrdCellsDet R.map R.cells R.center).F
  wr_omega

lemma l131CenterFace_lt_F {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) :
    (R.cells[R.center]'hCyl.1).face < (l131PinMap R).F := by
  obtain ⟨_, _, _, hf, _⟩ := hR.cell_props (List.getElem_mem hCyl.1)
  exact Nat.lt_of_lt_of_le hf (l131PinMap_F_ge R)

lemma l131PinShrunk_lt_F {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) {i : ℕ} (hi : i < R.cells.length) :
    l131PinShrunk R false i < (l131PinMap R).F := by
  unfold l131PinShrunk
  rw [dite_eq_left hi]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  obtain ⟨_, _, _, hf, _⟩ := hR.cell_props (List.getElem_mem hi)
  have hF_ge := l131PinMap_F_ge R
  split_ifs with h1 h2 h3
  · exact Nat.lt_of_lt_of_le hf hF_ge
  · have := l131PinBase_add_four_le hR hCyl hi h1 h2; wr_omega
  · have := l131PinBase_add_twelve_le hR hCyl hi h1 h3; wr_omega
  · exact Nat.lt_of_lt_of_le hf hF_ge

lemma l131EdgeToCell_spec {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {e : ℕ} (he : e < S.graph.m) :
    let ci := (edgeToCellPrefix R.cells S.graph.m R.cells.length).getD e 0
    ∃ hci : ci < R.cells.length, e ∈ (R.cells[ci]'hci).edges := by
  obtain ⟨i, hi_mem, hi_uniq⟩ := hR.2.2.2.2.2.2.2.2.1 e he
  have hlt : ∀ c ∈ R.cells, ∀ j ∈ c.edges, j < S.graph.m := fun c hc j hj =>
    (hR.2.2.2.2.2.2.2.1 c hc j hj).1
  have hdisj : ∀ a b : Fin R.cells.length, a ≠ b → ∀ j, j ∈ R.cells[a].edges → j ∉ R.cells[b].edges := by
    intro a b hab j hja hjb
    have hj_lt : j < S.graph.m := hlt _ (List.getElem_mem a.2) _ hja
    obtain ⟨k, _, hk_uniq⟩ := hR.2.2.2.2.2.2.2.2.1 j hj_lt
    exact hab ((hk_uniq a hja).trans (hk_uniq b hjb).symm)
  have heq := edgeToCellPrefix_getD_eq hlt hdisj R.cells.length le_rfl i.1 i.2 i.2 e hi_mem
  refine ⟨by rw [heq]; exact i.2, ?_⟩
  simpa only [heq] using (show e ∈ (R.cells[i.1]'i.2).edges from hi_mem)

lemma l131PinMap_tables_lt (R : Rendition) {u : ℕ} (hu : u < (l131PinMap R).F) :
    (mapT0Table (l131PinMap R).toMap).getD u 0 < (l131PinMap R).F ∧
    (mapT1Table (l131PinMap R).toMap).getD u 0 < (l131PinMap R).F ∧
    (mapT2Table (l131PinMap R).toMap).getD u 0 < (l131PinMap R).F := by
  have h0 : (mapT0Table (l131PinMap R).toMap).getD u 0 = ((l131PinMap R).toMap.t0 ⟨u, hu⟩).1 := by
    rw [List.getD_eq_getElem _ _ (by rw [mapT0Table_length]; exact hu)]; simp [mapT0Table]
  have h1 : (mapT1Table (l131PinMap R).toMap).getD u 0 = ((l131PinMap R).toMap.t1 ⟨u, hu⟩).1 := by
    rw [List.getD_eq_getElem _ _ (by rw [mapT1Table_length]; exact hu)]; simp [mapT1Table]
  have h2 : (mapT2Table (l131PinMap R).toMap).getD u 0 = ((l131PinMap R).toMap.t2 ⟨u, hu⟩).1 := by
    rw [List.getD_eq_getElem _ _ (by rw [mapT2Table_length]; exact hu)]; simp [mapT2Table]
  rw [h0, h1, h2]
  exact ⟨((l131PinMap R).toMap.t0 ⟨u, hu⟩).2, ((l131PinMap R).toMap.t1 ⟨u, hu⟩).2,
    ((l131PinMap R).toMap.t2 ⟨u, hu⟩).2⟩

/-- All pure preconditions of `traceGndFromDescSpec` for a grounded cycle `C` avoiding `R.center`,
together with lifting the traced flag list `traceGroundedList ...` into
`List (Fin (l131PinMap R).F)`. -/
lemma l131Cyl_traceGnd_pre {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    {C : Cycle} (hG : Rendition.IsGrounded S R C) (hAv : Rendition.AvoidsCenter R C) :
    let isNode := l131IsNodeTable R.map S.graph.n
    let eToC := edgeToCellPrefix R.cells S.graph.m R.cells.length
    let ps := nodePositionsNat isNode C.verts C.verts.length
    let gamma := traceGroundedList (l131PinMap R) R.cells (l131PinBase R) eToC C.verts C.edges ps
    C.verts.length = C.edges.length ∧
    (∀ v ∈ C.verts, v < isNode.length) ∧
    (∀ e ∈ C.edges, e < eToC.length ∧ eToC.getD e 0 < R.cells.length ∧
      ((R.cells[eToC.getD e 0]?.map (fun c => c.ports.length)).getD 0 = 2 →
        l131PinBase R (eToC.getD e 0) + 4 ≤ (l131PinMap R).F) ∧
      ((R.cells[eToC.getD e 0]?.map (fun c => c.ports.length)).getD 0 = 3 →
        l131PinBase R (eToC.getD e 0) + 12 ≤ (l131PinMap R).F)) ∧
    ∃ Γ : List (Fin (l131PinMap R).F), Γ.map Fin.val = gamma := by
  intro isNode eToC ps gamma
  have hCyc := hG.1
  have hLen : C.verts.length = C.edges.length := hCyc.2.1.symm
  have hIsNLen : isNode.length = S.graph.n := l131IsNodeTable_length R.map S.graph.n
  have hECLen : eToC.length = S.graph.m := edgeToCellPrefix_length R.cells S.graph.m R.cells.length
  have hVlt : ∀ v ∈ C.verts, v < isNode.length := fun v hv => by
    rw [hIsNLen]; exact hCyc.2.2.2.2.1 v hv
  have hEdgeInfo : ∀ e ∈ C.edges,
      e < S.graph.m ∧ ∃ hci : eToC.getD e 0 < R.cells.length,
        eToC.getD e 0 ≠ R.center ∧ e ∈ (R.cells[eToC.getD e 0]'hci).edges := by
    intro e he
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem he
    have he_lt : e < S.graph.m := by
      simpa only [Fin.getElem_fin, hget] using (hCyc.2.2.2.2.2 ⟨k, hk⟩).1
    obtain ⟨hci, he_in⟩ := l131EdgeToCell_spec hR he_lt
    have hne : eToC.getD e 0 ≠ R.center := fun heq => by
      dsimp only [eToC] at heq
      have : e ∈ (R.cells[R.center]'hCyl.1).edges := by simpa only [heq] using he_in
      exact hAv hCyl.1 e he this
    exact ⟨he_lt, hci, hne, he_in⟩
  have hEok : ∀ e ∈ C.edges, e < eToC.length ∧ eToC.getD e 0 < R.cells.length ∧
      ((R.cells[eToC.getD e 0]?.map (fun c => c.ports.length)).getD 0 = 2 →
        l131PinBase R (eToC.getD e 0) + 4 ≤ (l131PinMap R).F) ∧
      ((R.cells[eToC.getD e 0]?.map (fun c => c.ports.length)).getD 0 = 3 →
        l131PinBase R (eToC.getD e 0) + 12 ≤ (l131PinMap R).F) := by
    intro e he
    obtain ⟨he_lt, hci, hne, _⟩ := hEdgeInfo e he
    have hgetP : (R.cells[eToC.getD e 0]?.map (fun c => c.ports.length)).getD 0 =
        (R.cells[eToC.getD e 0]'hci).ports.length := by
      rw [List.getElem?_eq_getElem hci]; rfl
    refine ⟨hECLen.symm ▸ he_lt, hci, fun hp2 => ?_, fun hp3 => ?_⟩
    · rw [hgetP] at hp2; exact l131PinBase_add_four_le hR hCyl hci hne hp2
    · rw [hgetP] at hp3; exact l131PinBase_add_twelve_le hR hCyl hci hne hp3
  have hGamma_lt : ∀ x ∈ gamma, x < (l131PinMap R).F := by
    intro x hx
    unfold gamma traceGroundedList at hx
    obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hidx
    have ha_mem : ps.getD idx 0 ∈ ps := by
      rw [List.getD_eq_getElem _ _ hidx]; exact List.getElem_mem hidx
    have ha_lt : ps.getD idx 0 < C.verts.length := by
      unfold ps nodePositionsNat at ha_mem
      exact List.mem_range.mp (List.mem_filter.mp ha_mem).1
    have he_mem : C.edges.getD (ps.getD idx 0) 0 ∈ C.edges := by
      have ha_e : ps.getD idx 0 < C.edges.length := hLen ▸ ha_lt
      rw [List.getD_eq_getElem _ _ ha_e]; exact List.getElem_mem ha_e
    obtain ⟨_, hci, hne, _⟩ := hEdgeInfo _ he_mem
    generalize C.verts.getD (ps.getD idx 0) 0 = va
    generalize C.verts.getD (ps.getD (if idx + 1 < ps.length then idx + 1 else 0) 0) 0 = vb
    unfold diskRefineChord
    rw [dite_eq_left hci]
    by_cases hp2 : (R.cells[eToC.getD (C.edges.getD (ps.getD idx 0) 0) 0]'hci).ports.length = 2
    · rw [ite_eq_left hp2]
      have h4 := l131PinBase_add_four_le hR hCyl hci hne hp2
      split_ifs <;> wr_omega
    · rw [ite_eq_right hp2]
      by_cases hp3 : (R.cells[eToC.getD (C.edges.getD (ps.getD idx 0) 0) 0]'hci).ports.length = 3
      · rw [ite_eq_left hp3]
        have h12 := l131PinBase_add_twelve_le hR hCyl hci hne hp3
        dsimp only; split_ifs <;> wr_omega
      · rw [ite_eq_right hp3]
        obtain ⟨_, _, _, hf, _⟩ := hR.cell_props (List.getElem_mem hci)
        exact Nat.lt_of_lt_of_le hf (l131PinMap_F_ge R)
  refine ⟨hLen, hVlt, hEok, gamma.pmap (fun x hx => ⟨x, hx⟩) hGamma_lt, ?_⟩
  rw [List.map_pmap]
  exact List.pmap_eq_self.mpr fun _ _ => rfl

end

end MinorDecomp.Wall
