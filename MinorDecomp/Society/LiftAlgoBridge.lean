module

public import MinorDecomp.Society.LiftAlgoEmit
public import MinorDecomp.Society.LiftAlgoFrame2
public import MinorDecomp.Society.LiftAlgoMath3
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.7 — Pure list-to-mathematics bridge for Phases 1–4

This file proves the pure list-level equivalence lemmas connecting the array outputs of the
Word-RAM procedures in `LiftAlgoPhase1`, `LiftAlgoFrame`, `LiftAlgoFrame2`, and `LiftAlgoEmit` to
the mathematical definitions of **Lemma 8.7 (`Lift`)** in `LiftAlgoMath1`, `LiftAlgoMath2`,
`LiftAlgoCycle`, and `LiftAlgoMath3`:

1. **Rendition encoding decomposition** (`rendition_encode_parts`, `diskMap_encode_props`,
   `cell_bounds_of_rendition`).
2. **Phase 1 bridge** (`phase1_extArr_spec`, `phase1_S_cap_encode`).
3. **Disk output bridge** (`disk_result_extract`).
4. **Phase 2 bridge** (`phase2_isRemV_iff`, `phase2_isMark_iff`, `phase2_isOuter_iff`,
   `phase2_notSurv_iff`, `phase2_bfs1_iff`, `phase2_inCompV_and_isCompE_iff`,
   `phase2_t1Comp_spec`).
5. **Phase 3 bridge** (`phase3_findLab_spec`, `phase3_bfs2_iff`, `phase3_onW_rep_spec`,
   `phase3_start_onOmega_valid`, `phase3_start_bfs3_valid`, `phase3_rot_and_erase_valid`).
6. **Phase 4 bridge** (`phase4_cdT1_onCD_spec`, `phase4_bfs4_iff`, `phase4_kept_newFlag_spec`,
   `phase4_emit_bounds`, `phase4_output_eq_R_G_algo`).
-/

@[expose] public section

namespace MinorDecomp

/-! ## Section 1: `Rendition.encode` memory layout and `IsDiskMap` bounds -/

/-- The 4 `F`-word tables `(t0, t1, t2, lab)` inside `R.map.encode`. -/
def rendT0 (R : Rendition) : List ℕ := List.ofFn fun z : Fin R.map.F => (R.map.t0 z : ℕ)
def rendT1 (R : Rendition) : List ℕ := List.ofFn fun z : Fin R.map.F => (R.map.t1 z : ℕ)
def rendT2 (R : Rendition) : List ℕ := List.ofFn fun z : Fin R.map.F => (R.map.t2 z : ℕ)
def rendLab (R : Rendition) : List ℕ :=
  List.ofFn fun z : Fin R.map.F => match R.map.lab z with | some v => v + 1 | none => 0

theorem rendT0_length (R : Rendition) : (rendT0 R).length = R.map.F := List.length_ofFn
theorem rendT1_length (R : Rendition) : (rendT1 R).length = R.map.F := List.length_ofFn
theorem rendT2_length (R : Rendition) : (rendT2 R).length = R.map.F := List.length_ofFn
theorem rendLab_length (R : Rendition) : (rendLab R).length = R.map.F := List.length_ofFn

theorem rendT0_getD (R : Rendition) (z : Fin R.map.F) : (rendT0 R).getD z.1 0 = (R.map.t0 z).1 := by
  rw [List.getD_eq_getElem _ _ (by rw [rendT0_length]; exact z.2)]; simp [rendT0]

theorem rendT1_getD (R : Rendition) (z : Fin R.map.F) : (rendT1 R).getD z.1 0 = (R.map.t1 z).1 := by
  rw [List.getD_eq_getElem _ _ (by rw [rendT1_length]; exact z.2)]; simp [rendT1]

theorem rendT2_getD (R : Rendition) (z : Fin R.map.F) : (rendT2 R).getD z.1 0 = (R.map.t2 z).1 := by
  rw [List.getD_eq_getElem _ _ (by rw [rendT2_length]; exact z.2)]; simp [rendT2]

theorem rendLab_getD (R : Rendition) (z : Fin R.map.F) :
    (rendLab R).getD z.1 0 = match R.map.lab z with | some v => v + 1 | none => 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [rendLab_length]; exact z.2)]; simp [rendLab]

theorem rendition_encode_parts (R : Rendition) :
    R.encode =
      [R.map.F] ++ rendT0 R ++ rendT1 R ++ rendT2 R ++ rendLab R ++
      [R.outer, R.cells.length] ++ R.cells.flatMap Cell.encode ++ [R.center] := by
  unfold Rendition.encode NodeMap.encode Map.encode rendT0 rendT1 rendT2 rendLab
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rfl

theorem rendition_encode_length_eq (R : Rendition) :
    R.encode.length = 4 + 4 * R.map.F + (R.cells.flatMap Cell.encode).length := by
  rw [rendition_encode_parts]
  simp only [List.length_append, List.length_cons, List.length_nil,
    rendT0_length, rendT1_length, rendT2_length, rendLab_length]
  wr_omega

theorem diskMap_encode_props {S : Society} {B : Finset ℕ} {R : Rendition}
    (hR : R.IsRendition S) (hDM : IsDiskMap S B R) :
    R.outer < R.map.F ∧
    (∀ z : Fin R.map.F,
      R.map.lab z = some (LiftInputData.flagLab R z) ∧
      (rendLab R).getD z.1 0 = LiftInputData.flagLab R z + 1 ∧
      0 < (rendLab R).getD z.1 0 ∧
      (rendLab R).getD z.1 0 - 1 < S.graph.n) := by
  refine ⟨hDM.2.1.choose, fun z => ?_⟩
  have hsome := hDM.1 z
  cases hl : R.map.lab z with
  | none => simp [hl] at hsome
  | some v =>
    have hlt : v < S.graph.n := hR.2.2.1 v ⟨z, hl⟩
    have hfl : LiftInputData.flagLab R z = v := by simp [LiftInputData.flagLab, hl]
    have hgl : (rendLab R).getD z.1 0 = v + 1 := by rw [rendLab_getD, hl]
    exact ⟨by rw [hfl], by rw [hgl, hfl], by wr_omega, by wr_omega⟩

theorem cell_bounds_of_rendition {S : Society} {R : Rendition}
    (hR : R.IsRendition S) :
    ∀ c ∈ R.cells,
      c.face < R.map.F ∧
      (∀ p ∈ c.ports, p < S.graph.n) ∧
      (∀ v ∈ c.verts, v < S.graph.n) ∧
      (∀ e ∈ c.edges, e < S.graph.m) := by
  intro c hc
  have hcv := hR.2.2.2.2.1 c hc
  have hce := hR.2.2.2.2.2.2.2.1 c hc
  exact ⟨hcv.2.2.2.choose, fun p hp => hcv.2.2.1 p (hcv.2.1 p hp), hcv.2.2.1, fun e he => (hce e he).1⟩

private theorem faceLength_le_F {M : Map} (hM : M.IsClosed) (x : Fin M.F) :
    M.faceLength x ≤ M.F := by
  classical
  rw [← hM.card_faceOrbit_eq_faceLength x, Nat.card_eq_fintype_card]
  have hle := Fintype.card_le_of_injective
    (fun y : {y : Fin M.F // M.SameFaceOrbit x y} => y.1) Subtype.val_injective
  simpa using hle

/-! ## Section 2: Phase 1 pure bridge -/

theorem phase1_extArr_spec (D : LiftInputData) (hD : D.IsValid) :
    let inHV := markListFun D.cH.verts 1 (List.replicate D.J.n 0)
    let inC := markListFun D.cH.ports 1 (List.replicate D.J.n 0)
    let ext0 := List.replicate D.k 1
    let ext1 := markExtByOwnerFun D.cH.edges D.ownerEJ ext0
    let ext2 := markExtByOwnerFun D.cH.verts D.ownerVJ ext1
    let ext3 := markExtByPortsPrefix D.portsList inHV inC ext2 D.portsList.length
    ext3 = (List.range D.k).map (fun i => if D.extFlag i then 1 else 0) ∧
    ext3.length = D.k ∧
    (∀ i < D.k, (ext3.getD i 0 ≠ 0 ↔ D.extFlag i = true) ∧
      (ext3.getD i 0 = 0 ↔ D.extFlag i = false)) := by
  obtain ⟨hlen, hget⟩ := phase1_extArr_eq_extFlag D hD
  unfold LiftInputData.C at hlen hget
  dsimp only at hlen hget ⊢
  refine ⟨List.ext_getElem (by simp [hlen]) fun i hi _ => ?_, hlen, fun i hi => ?_⟩
  · have hlt : i < D.k := by rw [hlen] at hi; exact hi
    rw [← List.getD_eq_getElem _ 0 hi, hget i hlt]; simp
  · rw [hget i hi]
    cases D.extFlag i <;> simp

theorem phase1_S_cap_encode (D : LiftInputData) :
    D.S_cap_algo.encode =
      [D.nCap, D.capEdgesTagged.length] ++
      liftFlatPairs (D.capEdgesTagged.map Prod.fst) ++
      encList D.Ω ∧
    D.capEdgesTagged.map (fun x => x.2.1) = D.capKind ∧
    D.capEdgesTagged.map (fun x => x.2.2) = D.capOrig ∧
    D.capEdgesTagged.length = D.G_cap_algo.m ∧
    D.S_cap_algo.encode.length = 2 + 2 * D.G_cap_algo.m + (encList D.Ω).length := by
  have hm : D.capEdgesTagged.length = D.G_cap_algo.m := by
    simp [LiftInputData.G_cap_algo, Graph.m]
  have hS : D.S_cap_algo.encode =
      [D.nCap, D.capEdgesTagged.length] ++
      liftFlatPairs (D.capEdgesTagged.map Prod.fst) ++
      encList D.Ω := by
    unfold LiftInputData.S_cap_algo Society.encode
    rw [graph_encode_eq_liftFlatPairs]
    simp [LiftInputData.G_cap_algo, Graph.m]
  refine ⟨hS, rfl, rfl, hm, ?_⟩
  rw [hS]
  simp only [List.length_append, List.length_cons, List.length_nil,
    length_liftFlatPairs, List.length_map, hm]
  wr_omega

/-! ## Section 3: `Disk` output extraction -/

theorem disk_result_extract (D : LiftInputData) (hD : D.IsValid)
    {B_cap : Finset ℕ} {res : Option Rendition} {C_disk : ℕ}
    (hRes : DiskResult D.S_cap_algo B_cap res)
    (hLen : (diskWords res).length ≤ C_disk * (D.S_cap_algo.size + 1)) :
    ∃ R_cap : Rendition,
      res = some R_cap ∧
      diskWords res = R_cap.encode ∧
      R_cap.IsRendition D.S_cap_algo ∧
      R_cap.IsOrdinary ∧
      DiskCellStructure D.S_cap_algo B_cap R_cap ∧
      IsDiskMap D.S_cap_algo B_cap R_cap ∧
      R_cap.encode.length ≤ 7 * C_disk * (D.inputSize + 1) := by
  cases res with
  | none =>
    exact (D.S_cap_algo_not_hasProperCross hD hRes).elim
  | some R_cap =>
    have hΩ4 : 4 ≤ D.S_cap_algo.sites.length := (D.four_le_Ω_and_C hD).1
    obtain ⟨hRend, hOrd, _, _, h4⟩ := hRes
    obtain ⟨hDCS, hDM⟩ := h4 hΩ4
    have hSz := D.S_cap_algo_size_le hD
    have hEncLe : R_cap.encode.length ≤ 7 * C_disk * (D.inputSize + 1) := by
      have h1 : D.S_cap_algo.size + 1 ≤ 7 * (D.inputSize + 1) := by wr_omega
      calc R_cap.encode.length ≤ C_disk * (D.S_cap_algo.size + 1) := hLen
        _ ≤ C_disk * (7 * (D.inputSize + 1)) := Nat.mul_le_mul_left C_disk h1
        _ = 7 * C_disk * (D.inputSize + 1) := by ring
    exact ⟨R_cap, rfl, rfl, hRend, hOrd, hDCS, hDM, hEncLe⟩

/-! ## Section 4: Phase 2 pure bridge -/

theorem phase2_isRemV_iff (D : LiftInputData) (hD : D.IsValid)
    (extArr : List ℕ)
    (hext_iff : ∀ i < D.k, extArr.getD i 0 = 0 ↔ D.extFlag i = false) :
    let isRem1 := markRemPrivPrefix D.ownerVJ extArr (List.replicate D.J.n 0) D.J.n
    let isRemV := markRemPortsPrefix D.portsList extArr isRem1 D.k
    isRemV.length = D.J.n ∧
    (∀ v < D.J.n, isRemV.getD v 0 ≠ 0 ↔ D.isRemVAlgo v = true) := by
  have hArr := hD.2.2.2.2.2.2.2.2.2.2
  dsimp only
  wr_set isRem1 := markRemPrivPrefix D.ownerVJ extArr (List.replicate D.J.n 0) D.J.n
  wr_set isRemV := markRemPortsPrefix D.portsList extArr isRem1 D.k
  have hlen1 : isRem1.length = D.J.n := by rw [markRemPrivPrefix_length, List.length_replicate]
  have hlenV : isRemV.length = D.J.n := by rw [markRemPortsPrefix_length, hlen1]
  refine ⟨hlenV, fun v hv => ?_⟩
  rw [markRemPortsPrefix_getD _ _ _ D.k v (by wr_omega),
    markRemPrivPrefix_getD _ _ _ D.J.n v (by simp; exact hv)]
  have h0 : (List.replicate D.J.n 0).getD v 0 = 0 := by
    rw [List.getD_eq_getElem _ _ (by simp; exact hv), List.getElem_replicate]
  rw [h0]
  have how_le : D.ownerVJ.getD v 0 ≤ D.k := by
    by_cases hR : v ∈ D.R
    · have := (hArr.2.2.2.2.2.1 v hv).1.mpr hR; wr_omega
    · rcases D.A_J.vert_cover v hv with hR' | ⟨i, x, hx, hxv⟩
      · exact (hR hR').elim
      · have := ((hArr.2.2.2.2.2.1 v hv).2 i).mpr ⟨hR, x, hx, hxv⟩; wr_omega
  have hpriv_iff : (v < D.J.n ∧ 0 < D.ownerVJ.getD v 0 ∧ extArr.getD (D.ownerVJ.getD v 0 - 1) 0 = 0) ↔
      (0 < D.ownerVJ.getD v 0 ∧ D.extFlag (D.ownerVJ.getD v 0 - 1) = false) := by
    constructor
    · rintro ⟨_, hpos, he0⟩
      exact ⟨hpos, (hext_iff _ (by wr_omega)).mp he0⟩
    · rintro ⟨hpos, hef⟩
      exact ⟨hv, hpos, (hext_iff _ (by wr_omega)).mpr hef⟩
  have hports_iff : (∃ i < D.k, extArr.getD i 0 = 0 ∧ v ∈ D.portsList.getD i []) ↔
      (∃ i < D.k, D.extFlag i = false ∧ v ∈ D.portsList.getD i []) := by
    constructor
    · rintro ⟨i, hi, he0, hvm⟩; exact ⟨i, hi, (hext_iff i hi).mp he0, hvm⟩
    · rintro ⟨i, hi, hef, hvm⟩; exact ⟨i, hi, (hext_iff i hi).mpr hef, hvm⟩
  unfold LiftInputData.isRemVAlgo
  rw [decide_eq_true_eq]
  split_ifs with h1 h2
  · exact ⟨fun _ => ⟨hv, Or.inr (hports_iff.mp h1)⟩, fun _ => Nat.one_ne_zero⟩
  · exact ⟨fun _ => ⟨hv, Or.inl (hpriv_iff.mp h2)⟩, fun _ => Nat.one_ne_zero⟩
  · constructor
    · intro h; exact (h rfl).elim
    · rintro ⟨_, hp | hpt⟩
      · exact (h2 (hpriv_iff.mpr hp)).elim
      · exact (h1 (hports_iff.mpr hpt)).elim

theorem phase2_isMark_iff (D : LiftInputData)
    {R_cap : Rendition}
    (isRemV : List ℕ) (hRem_len : isRemV.length = D.J.n)
    (hRem_iff : ∀ v < D.J.n, isRemV.getD v 0 ≠ 0 ↔ D.isRemVAlgo v = true) :
    let isMark0 := isRemV ++ List.replicate (D.nCap - D.J.n) 0
    let isMark1 := markListFun D.cH.ports 1 isMark0
    let isMark2 := (markCellsRemPrefix R_cap.cells D.capKind isRemV isMark1
      (List.replicate D.nCap 0) D.J.n R_cap.cells.length).1
    isMark2.length = D.nCap ∧
    (∀ v < D.nCap, (isMark2.getD v 0 ≠ 0 ↔ D.isMarkAlgo R_cap v = true) ∧
      (isMark2.getD v 0 = 0 ↔ D.isMarkAlgo R_cap v = false)) := by
  have hnJ_le : D.J.n ≤ D.nCap := by unfold LiftInputData.nCap; wr_omega
  dsimp only
  wr_set isMark0 := isRemV ++ List.replicate (D.nCap - D.J.n) 0
  wr_set isMark1 := markListFun D.cH.ports 1 isMark0
  wr_set isMark2 := (markCellsRemPrefix R_cap.cells D.capKind isRemV isMark1
    (List.replicate D.nCap 0) D.J.n R_cap.cells.length).1
  have hm0_len : isMark0.length = D.nCap := by simp [isMark0, hRem_len]; wr_omega
  have hm1_len : isMark1.length = D.nCap := by rw [markListFun_length, hm0_len]
  have hseen0 : ∀ v < (List.replicate D.nCap 0).length, (List.replicate D.nCap 0).getD v 0 = 0 := by
    intro v hv; rw [List.getD_eq_getElem _ _ hv, List.getElem_replicate]
  obtain ⟨hm2_len, _, _, hm2_get⟩ :=
    markCellsRemPrefix_props R_cap.cells D.capKind isRemV isMark1
      (List.replicate D.nCap 0) D.J.n hseen0 R_cap.cells.length
  rw [hm1_len] at hm2_len hm2_get
  have hcell_eq : ∀ c ∈ R_cap.cells,
      cellMeetsRemList c D.capKind isRemV D.J.n = D.cellMeetsRemAlgo c := by
    intro c _
    unfold cellMeetsRemList LiftInputData.cellMeetsRemAlgo
    rw [decide_eq_decide]
    constructor
    · rintro (⟨v, hv, hvJ, hrv, hvp⟩ | ⟨e, he, hck⟩)
      · exact Or.inr ⟨v, hv, (hRem_iff v hvJ).mp hrv, hvp⟩
      · exact Or.inl ⟨e, he, hck⟩
    · rintro (⟨e, he, hck⟩ | ⟨v, hv, hrv, hvp⟩)
      · exact Or.inr ⟨e, he, hck⟩
      · have hvJ : v < D.J.n := by
          unfold LiftInputData.isRemVAlgo at hrv; rw [decide_eq_true_eq] at hrv; exact hrv.1
        exact Or.inl ⟨v, hv, hvJ, (hRem_iff v hvJ).mpr hrv, hvp⟩
  refine ⟨hm2_len, fun v hv => ?_⟩
  have hiff_true : isMark2.getD v 0 ≠ 0 ↔ D.isMarkAlgo R_cap v = true := by
    rw [hm2_get v hv, markListFun_getD _ _ _ v (by wr_omega)]
    have hm0_get : isMark0.getD v 0 ≠ 0 ↔ D.isRemVAlgo v = true := by
      dsimp only [isMark0]
      by_cases hvJ : v < D.J.n
      · rw [List.getD_eq_getElem _ _ (by simp [hRem_len]; wr_omega),
          List.getElem_append_left (by wr_omega), ← List.getD_eq_getElem isRemV 0 (by wr_omega)]
        exact hRem_iff v hvJ
      · rw [List.getD_eq_getElem _ _ (by simp [hRem_len]; wr_omega),
          List.getElem_append_right (by wr_omega), List.getElem_replicate]
        simp only [ne_eq, not_true_eq_false, false_iff]
        unfold LiftInputData.isRemVAlgo; rw [decide_eq_true_eq]; intro h; wr_omega
    have hcells_iff :
        (∃ i < R_cap.cells.length,
          cellMeetsRemList (R_cap.cells.getD i ⟨[], [], [], 0⟩) D.capKind isRemV D.J.n = true ∧
          v ∈ (R_cap.cells.getD i ⟨[], [], [], 0⟩).ports) ↔
        (∃ c ∈ R_cap.cells, D.cellMeetsRemAlgo c = true ∧ v ∈ c.ports) := by
      constructor
      · rintro ⟨i, hi, hc, hvp⟩
        rw [List.getD_eq_getElem _ _ hi] at hc hvp
        have hmem : R_cap.cells[i]'hi ∈ R_cap.cells := List.getElem_mem hi
        exact ⟨R_cap.cells[i]'hi, hmem, by rw [← hcell_eq _ hmem]; exact hc, hvp⟩
      · rintro ⟨c, hc, hcr, hvp⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
        refine ⟨i, hi, ?_, ?_⟩
        · rw [List.getD_eq_getElem _ _ hi, hcell_eq _ (List.getElem_mem hi)]; exact hcr
        · rw [List.getD_eq_getElem _ _ hi]; exact hvp
    unfold LiftInputData.isMarkAlgo LiftInputData.C
    rw [decide_eq_true_eq]
    split_ifs with h1 h2
    · exact ⟨fun _ => Or.inr (Or.inr (hcells_iff.mp h1)), fun _ => Nat.one_ne_zero⟩
    · exact ⟨fun _ => Or.inl h2, fun _ => Nat.one_ne_zero⟩
    · rw [hm0_get]
      constructor
      · intro h; exact Or.inr (Or.inl h)
      · rintro (hc | hr | hce)
        · exact (h2 hc).elim
        · exact hr
        · exact (h1 (hcells_iff.mpr hce)).elim
  refine ⟨hiff_true, ?_⟩
  cases h : D.isMarkAlgo R_cap v with
  | true =>
    have hne : isMark2.getD v 0 ≠ 0 := hiff_true.mpr h
    exact ⟨fun h0 => (hne h0).elim, fun hf => by cases hf⟩
  | false =>
    have h0 : isMark2.getD v 0 = 0 := by
      by_contra hne; have := hiff_true.mp hne; rw [h] at this; cases this
    exact ⟨fun _ => rfl, fun _ => h0⟩

theorem phase2_isOuter_iff {S : Society} {B : Finset ℕ} {R_cap : Rendition}
    (hR : R_cap.IsRendition S) (hDM : IsDiskMap S B R_cap) :
    let isOuter := (markOuterRimSteps (rendT0 R_cap) (rendT1 R_cap) (rendT2 R_cap)
      R_cap.outer (List.replicate R_cap.map.F 0) R_cap.map.F).2
    isOuter.length = R_cap.map.F ∧
    (∀ z : Fin R_cap.map.F, isOuter.getD z.1 0 ≠ 0 ↔ LiftInputData.isOuterRimFlag R_cap z) := by
  have houter : R_cap.outer < R_cap.map.F := hDM.2.1.choose
  dsimp only
  wr_set isOuter := (markOuterRimSteps (rendT0 R_cap) (rendT1 R_cap) (rendT2 R_cap)
    R_cap.outer (List.replicate R_cap.map.F 0) R_cap.map.F).2
  refine ⟨by rw [markOuterRimSteps_length, List.length_replicate], fun z => ?_⟩
  have hget := markOuterRimSteps_getD R_cap.map.toMap hR.1.1 ⟨R_cap.outer, houter⟩ R_cap.map.F z
  change isOuter.getD z.1 0 = _ at hget
  rw [hget]
  constructor
  · intro hne
    have hex : ∃ k < R_cap.map.F, R_cap.map.SameEdge (R_cap.map.faceStep^[k] ⟨R_cap.outer, houter⟩) z := by
      by_contra h; rw [ite_eq_right h] at hne; exact hne rfl
    obtain ⟨k, _, hse⟩ := hex
    exact ⟨houter, R_cap.map.faceStep^[k] ⟨R_cap.outer, houter⟩,
      R_cap.map.sameFace_faceStep_iterate ⟨R_cap.outer, houter⟩ k, hse⟩
  · rintro ⟨_, w, hsf, hse⟩
    have hfl_le : R_cap.map.faceLength ⟨R_cap.outer, houter⟩ ≤ R_cap.map.F :=
      faceLength_le_F hR.1.1 ⟨R_cap.outer, houter⟩
    have hfl_pos : 0 < R_cap.map.faceLength ⟨R_cap.outer, houter⟩ :=
      hR.1.1.faceLength_pos ⟨R_cap.outer, houter⟩
    have hex : ∃ k < R_cap.map.F, R_cap.map.SameEdge (R_cap.map.faceStep^[k] ⟨R_cap.outer, houter⟩) z := by
      rcases hR.1.1.sameFace_iff_orbits.mp hsf with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hmod := R_cap.map.toMap.faceStep_iterate_mod_faceLength ⟨R_cap.outer, houter⟩ k
        have hr : k % R_cap.map.faceLength ⟨R_cap.outer, houter⟩ < R_cap.map.faceLength ⟨R_cap.outer, houter⟩ :=
          Nat.mod_lt _ hfl_pos
        refine ⟨k % R_cap.map.faceLength ⟨R_cap.outer, houter⟩, by wr_omega, ?_⟩
        rw [hmod, hk]; exact hse
      · obtain ⟨k', hk'⟩ := hR.1.1.sameFaceOrbit_t0_iff.mp ⟨k, hk⟩
        have hmod := R_cap.map.toMap.faceStep_iterate_mod_faceLength ⟨R_cap.outer, houter⟩ k'
        have hr : k' % R_cap.map.faceLength ⟨R_cap.outer, houter⟩ < R_cap.map.faceLength ⟨R_cap.outer, houter⟩ :=
          Nat.mod_lt _ hfl_pos
        refine ⟨k' % R_cap.map.faceLength ⟨R_cap.outer, houter⟩, by wr_omega, ?_⟩
        rw [hmod, hk']
        exact (R_cap.map.sameEdge_t0 w).symm.trans hse
    rw [ite_eq_left hex]; exact Nat.one_ne_zero

theorem phase2_notSurv_iff (D : LiftInputData)
    {B_cap : Finset ℕ} {R_cap : Rendition}
    (hR : R_cap.IsRendition D.S_cap_algo) (hDM : IsDiskMap D.S_cap_algo B_cap R_cap)
    (isOuter isMark : List ℕ)
    (hOuter_iff : ∀ z : Fin R_cap.map.F, isOuter.getD z.1 0 ≠ 0 ↔ LiftInputData.isOuterRimFlag R_cap z)
    (hMark_iff : ∀ v < D.nCap, isMark.getD v 0 = 0 ↔ D.isMarkAlgo R_cap v = false) :
    let notSurv := (List.range R_cap.map.F).map
      (notSurvEntry (rendT0 R_cap) (rendLab R_cap) isOuter isMark D.J.n D.baseG)
    notSurv.length = R_cap.map.F ∧
    (∀ z : Fin R_cap.map.F, notSurv.getD z.1 0 = 0 ↔ D.isSurvFlag R_cap z) := by
  have hDMp := diskMap_encode_props hR hDM
  dsimp only
  wr_set notSurv := (List.range R_cap.map.F).map
    (notSurvEntry (rendT0 R_cap) (rendLab R_cap) isOuter isMark D.J.n D.baseG)
  refine ⟨by simp [notSurv], fun z => ?_⟩
  have hz_lt : z.1 < notSurv.length := by simp [notSurv]
  rw [List.getD_eq_getElem _ _ hz_lt]
  simp only [notSurv, List.getElem_map, List.getElem_range]
  unfold notSurvEntry LiftInputData.isSurvFlag
  rw [rendT0_getD, (hDMp.2 z).2.1, (hDMp.2 (R_cap.map.t0 z)).2.1]
  simp only [Nat.add_sub_cancel]
  have hu_lt : LiftInputData.flagLab R_cap z < D.nCap := by
    have h1 := (hDMp.2 z).2.2.2; rw [(hDMp.2 z).2.1] at h1; exact h1
  have hv_lt : LiftInputData.flagLab R_cap (R_cap.map.t0 z) < D.nCap := by
    have h1 := (hDMp.2 (R_cap.map.t0 z)).2.2.2; rw [(hDMp.2 (R_cap.map.t0 z)).2.1] at h1; exact h1
  by_cases h1 : isOuter.getD z.1 0 ≠ 0
  · rw [ite_eq_left h1]
    exact ⟨fun _ => Or.inl ((hOuter_iff z).mp h1), fun _ => rfl⟩
  · rw [ite_eq_right h1]
    have hnotO : ¬ LiftInputData.isOuterRimFlag R_cap z := fun h => h1 ((hOuter_iff z).mpr h)
    have hcond_iff :
        (LiftInputData.flagLab R_cap z ≠ LiftInputData.flagLab R_cap (R_cap.map.t0 z) ∧
          isMark.getD (LiftInputData.flagLab R_cap z) 0 = 0 ∧
          isMark.getD (LiftInputData.flagLab R_cap (R_cap.map.t0 z)) 0 = 0 ∧
          ¬ (D.J.n ≤ LiftInputData.flagLab R_cap z ∧ LiftInputData.flagLab R_cap z < D.baseG) ∧
          ¬ (D.J.n ≤ LiftInputData.flagLab R_cap (R_cap.map.t0 z) ∧
            LiftInputData.flagLab R_cap (R_cap.map.t0 z) < D.baseG)) ↔
        (LiftInputData.flagLab R_cap z ≠ LiftInputData.flagLab R_cap (R_cap.map.t0 z) ∧
          D.isMarkAlgo R_cap (LiftInputData.flagLab R_cap z) = false ∧
          D.isMarkAlgo R_cap (LiftInputData.flagLab R_cap (R_cap.map.t0 z)) = false ∧
          ¬ (D.J.n ≤ LiftInputData.flagLab R_cap z ∧ LiftInputData.flagLab R_cap z < D.baseG) ∧
          ¬ (D.J.n ≤ LiftInputData.flagLab R_cap (R_cap.map.t0 z) ∧
            LiftInputData.flagLab R_cap (R_cap.map.t0 z) < D.baseG)) := by
      rw [hMark_iff _ hu_lt, hMark_iff _ hv_lt]
    by_cases h2 : LiftInputData.flagLab R_cap z ≠ LiftInputData.flagLab R_cap (R_cap.map.t0 z) ∧
        isMark.getD (LiftInputData.flagLab R_cap z) 0 = 0 ∧
        isMark.getD (LiftInputData.flagLab R_cap (R_cap.map.t0 z)) 0 = 0 ∧
        ¬ (D.J.n ≤ LiftInputData.flagLab R_cap z ∧ LiftInputData.flagLab R_cap z < D.baseG) ∧
        ¬ (D.J.n ≤ LiftInputData.flagLab R_cap (R_cap.map.t0 z) ∧
          LiftInputData.flagLab R_cap (R_cap.map.t0 z) < D.baseG)
    · rw [ite_eq_left h2]
      exact ⟨fun _ => Or.inr (hcond_iff.mp h2), fun _ => rfl⟩
    · rw [ite_eq_right h2]
      constructor
      · intro h; exact (Nat.one_ne_zero h).elim
      · rintro (ho | hs); exact (hnotO ho).elim; exact (h2 (hcond_iff.mpr hs)).elim

theorem phase2_bfs1_iff (D : LiftInputData)
    {B_cap : Finset ℕ} {R_cap : Rendition}
    (hR : R_cap.IsRendition D.S_cap_algo) (hDM : IsDiskMap D.S_cap_algo B_cap R_cap)
    (notSurv vis1 : List ℕ)
    (hNS_iff : ∀ z : Fin R_cap.map.F, notSurv.getD z.1 0 = 0 ↔ D.isSurvFlag R_cap z)
    (hvis01 : ∀ z < R_cap.map.F, vis1.getD z 0 = 0 ∨ vis1.getD z 0 = 1)
    (hvis_iff : ∀ z < R_cap.map.F, vis1.getD z 0 = 1 ↔
      Relation.ReflTransGen (bfs3Step (rendT1 R_cap) (rendT2 R_cap) (rendT0 R_cap) notSurv) R_cap.outer z) :
    ∀ z : Fin R_cap.map.F, vis1.getD z.1 0 ≠ 0 ↔ D.inCompΩFlag R_cap z := by
  have houter : R_cap.outer < R_cap.map.F := hDM.2.1.choose
  have hsurv_t0 : ∀ u : Fin R_cap.map.F, D.isSurvFlag R_cap (R_cap.map.t0 u) ↔ D.isSurvFlag R_cap u := by
    intro u
    unfold LiftInputData.isSurvFlag LiftInputData.isOuterRimFlag
    have hor : (∃ h, ∃ w, R_cap.map.SameFace ⟨R_cap.outer, h⟩ w ∧ R_cap.map.SameEdge w (R_cap.map.t0 u)) ↔
        (∃ h, ∃ w, R_cap.map.SameFace ⟨R_cap.outer, h⟩ w ∧ R_cap.map.SameEdge w u) := by
      constructor
      · rintro ⟨h, w, hsf, hse⟩; exact ⟨h, w, hsf, hse.trans (R_cap.map.sameEdge_t0 u).symm⟩
      · rintro ⟨h, w, hsf, hse⟩; exact ⟨h, w, hsf, hse.trans (R_cap.map.sameEdge_t0 u)⟩
    rw [hor, hR.1.1.t0_t0]
    constructor
    · rintro (ho | ⟨hne, h1, h2, h3, h4⟩); exact Or.inl ho; exact Or.inr ⟨hne.symm, h2, h1, h4, h3⟩
    · rintro (ho | ⟨hne, h1, h2, h3, h4⟩); exact Or.inl ho; exact Or.inr ⟨hne.symm, h2, h1, h4, h3⟩
  have hR_sym : ∀ u v : Fin R_cap.map.F, D.CompStep R_cap u v → D.CompStep R_cap v u := by
    intro u v h
    rcases h with rfl | rfl | ⟨rfl, hs⟩
    · exact Or.inl (hR.1.1.t1_t1 u).symm
    · exact Or.inr (Or.inl (hR.1.1.t2_t2 u).symm)
    · exact Or.inr (Or.inr ⟨(hR.1.1.t0_t0 u).symm, (hsurv_t0 u).mpr hs⟩)
  have hR_iff : ∀ u v : Fin R_cap.map.F, D.CompStep R_cap u v ↔
      bfs3Step (rendT1 R_cap) (rendT2 R_cap) (rendT0 R_cap) notSurv u.1 v.1 := by
    intro u v
    unfold LiftInputData.CompStep bfs3Step
    rw [rendT1_getD, rendT2_getD, rendT0_getD, hNS_iff u]
    simp only [Fin.ext_iff]; tauto
  intro z
  have hne1 : vis1.getD z.1 0 ≠ 0 ↔ vis1.getD z.1 0 = 1 := by
    rcases hvis01 z.1 z.2 with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  rw [hne1, hvis_iff z.1 z.2]
  have hb := bfs3Step_reflTransGen_iff_eqvGen_fin
    (F := R_cap.map.F) (A := rendT1 R_cap) (B := rendT2 R_cap) (C := rendT0 R_cap) (blockC := notSurv)
    (R := D.CompStep R_cap)
    (fun u => by rw [rendT1_getD]; exact (R_cap.map.t1 u).2)
    (fun u => by rw [rendT2_getD]; exact (R_cap.map.t2 u).2)
    (fun u => by rw [rendT0_getD]; exact (R_cap.map.t0 u).2)
    hR_iff hR_sym ⟨R_cap.outer, houter⟩ z
  rw [hb]
  exact ⟨fun h => ⟨houter, h⟩, fun ⟨_, h⟩ => h⟩

theorem phase2_inCompV_and_isCompE_iff (D : LiftInputData)
    {B_cap : Finset ℕ} {R_cap : Rendition}
    (hR : R_cap.IsRendition D.S_cap_algo) (hDM : IsDiskMap D.S_cap_algo B_cap R_cap)
    (notSurv vis1 : List ℕ)
    (hNS_iff : ∀ z : Fin R_cap.map.F, notSurv.getD z.1 0 = 0 ↔ D.isSurvFlag R_cap z)
    (hvis1_iff : ∀ z : Fin R_cap.map.F, vis1.getD z.1 0 ≠ 0 ↔ D.inCompΩFlag R_cap z) :
    let inCompV := markFlagVertsPrefix (rendLab R_cap) vis1 (List.replicate D.nCap 0) R_cap.map.F
    let isCompE := (List.range R_cap.map.F).map
      (compEEntry (rendT0 R_cap) (rendLab R_cap) notSurv inCompV)
    inCompV.length = D.nCap ∧ isCompE.length = R_cap.map.F ∧
    (∀ v < D.nCap, inCompV.getD v 0 ≠ 0 ↔ D.inCompΩ R_cap v) ∧
    (∀ z : Fin R_cap.map.F, isCompE.getD z.1 0 ≠ 0 ↔ D.isCompEdge R_cap z) ∧
    (∀ x < R_cap.map.F, isCompE.getD ((rendT0 R_cap).getD x 0) 0 ≠ 0 ↔ isCompE.getD x 0 ≠ 0) ∧
    (∀ x < R_cap.map.F, isCompE.getD ((rendT2 R_cap).getD x 0) 0 ≠ 0 ↔ isCompE.getD x 0 ≠ 0) := by
  have hDMp := diskMap_encode_props hR hDM
  dsimp only
  wr_set inCompV := markFlagVertsPrefix (rendLab R_cap) vis1 (List.replicate D.nCap 0) R_cap.map.F
  wr_set isCompE := (List.range R_cap.map.F).map
    (compEEntry (rendT0 R_cap) (rendLab R_cap) notSurv inCompV)
  have hinV_len : inCompV.length = D.nCap := by rw [markFlagVertsPrefix_length, List.length_replicate]
  have hisCE_len : isCompE.length = R_cap.map.F := by simp [isCompE]
  have hinV_iff : ∀ v < D.nCap, inCompV.getD v 0 ≠ 0 ↔ D.inCompΩ R_cap v := by
    intro v hv
    rw [markFlagVertsPrefix_getD _ _ _ R_cap.map.F v (by simp; exact hv)]
    have h0 : (List.replicate D.nCap 0).getD v 0 = 0 := by
      rw [List.getD_eq_getElem _ _ (by simp; exact hv), List.getElem_replicate]
    rw [h0]
    have hex_iff : (∃ z < R_cap.map.F, vis1.getD z 0 ≠ 0 ∧ (rendLab R_cap).getD z 0 - 1 = v) ↔
        D.inCompΩ R_cap v := by
      unfold LiftInputData.inCompΩ
      constructor
      · rintro ⟨z, hz, hv1, hlz⟩
        have hfl : LiftInputData.flagLab R_cap ⟨z, hz⟩ = v := by
          have h1 := (hDMp.2 ⟨z, hz⟩).2.1; rw [h1] at hlz; wr_omega
        exact ⟨⟨z, hz⟩, hfl ▸ (hDMp.2 ⟨z, hz⟩).1, (hvis1_iff ⟨z, hz⟩).mp hv1⟩
      · rintro ⟨z, hlz, hinf⟩
        refine ⟨z.1, z.2, (hvis1_iff z).mpr hinf, ?_⟩
        rw [rendLab_getD, hlz]; exact Nat.add_sub_cancel v 1
    split_ifs with h1
    · exact ⟨fun _ => hex_iff.mp h1, fun _ => Nat.one_ne_zero⟩
    · exact ⟨fun h => (h rfl).elim, fun h => (h1 (hex_iff.mpr h)).elim⟩
  have hisCE_iff : ∀ z : Fin R_cap.map.F, isCompE.getD z.1 0 ≠ 0 ↔ D.isCompEdge R_cap z := by
    intro z
    rw [List.getD_eq_getElem _ _ (by rw [hisCE_len]; exact z.2)]
    simp only [isCompE, List.getElem_map, List.getElem_range]
    unfold compEEntry LiftInputData.isCompEdge
    rw [rendT0_getD, (hDMp.2 z).2.1, (hDMp.2 (R_cap.map.t0 z)).2.1]
    simp only [Nat.add_sub_cancel]
    have hu_lt : LiftInputData.flagLab R_cap z < D.nCap := by
      have h1 := (hDMp.2 z).2.2.2; rw [(hDMp.2 z).2.1] at h1; exact h1
    have hv_lt : LiftInputData.flagLab R_cap (R_cap.map.t0 z) < D.nCap := by
      have h1 := (hDMp.2 (R_cap.map.t0 z)).2.2.2; rw [(hDMp.2 (R_cap.map.t0 z)).2.1] at h1; exact h1
    have hcond_iff :
        (notSurv.getD z.1 0 = 0 ∧
          inCompV.getD (LiftInputData.flagLab R_cap z) 0 ≠ 0 ∧
          inCompV.getD (LiftInputData.flagLab R_cap (R_cap.map.t0 z)) 0 ≠ 0) ↔
        (D.isSurvFlag R_cap z ∧
          D.inCompΩ R_cap (LiftInputData.flagLab R_cap z) ∧
          D.inCompΩ R_cap (LiftInputData.flagLab R_cap (R_cap.map.t0 z))) := by
      rw [hNS_iff z, hinV_iff _ hu_lt, hinV_iff _ hv_lt]
    by_cases h1 : notSurv.getD z.1 0 = 0 ∧
        inCompV.getD (LiftInputData.flagLab R_cap z) 0 ≠ 0 ∧
        inCompV.getD (LiftInputData.flagLab R_cap (R_cap.map.t0 z)) 0 ≠ 0
    · rw [ite_eq_left h1]
      exact ⟨fun _ => hcond_iff.mp h1, fun _ => Nat.one_ne_zero⟩
    · rw [ite_eq_right h1]
      exact ⟨fun h => (h rfl).elim, fun h => (h1 (hcond_iff.mpr h)).elim⟩
  have hfl_t2 : ∀ z : Fin R_cap.map.F,
      LiftInputData.flagLab R_cap (R_cap.map.t2 z) = LiftInputData.flagLab R_cap z := fun z =>
    Option.some.inj (((hDMp.2 (R_cap.map.t2 z)).1).symm.trans
      ((hR.1.2.1 z).2.trans (hDMp.2 z).1))
  have hsurv_t0 : ∀ z : Fin R_cap.map.F, D.isSurvFlag R_cap (R_cap.map.t0 z) ↔ D.isSurvFlag R_cap z := by
    intro z; unfold LiftInputData.isSurvFlag LiftInputData.isOuterRimFlag
    have hor : (∃ h, ∃ w, R_cap.map.SameFace ⟨R_cap.outer, h⟩ w ∧ R_cap.map.SameEdge w (R_cap.map.t0 z)) ↔
        (∃ h, ∃ w, R_cap.map.SameFace ⟨R_cap.outer, h⟩ w ∧ R_cap.map.SameEdge w z) :=
      ⟨fun ⟨h, w, hsf, hse⟩ => ⟨h, w, hsf, hse.trans (R_cap.map.sameEdge_t0 z).symm⟩,
       fun ⟨h, w, hsf, hse⟩ => ⟨h, w, hsf, hse.trans (R_cap.map.sameEdge_t0 z)⟩⟩
    rw [hor, hR.1.1.t0_t0]
    constructor
    · rintro (ho | ⟨hne, h1, h2, h3, h4⟩); exact Or.inl ho; exact Or.inr ⟨hne.symm, h2, h1, h4, h3⟩
    · rintro (ho | ⟨hne, h1, h2, h3, h4⟩); exact Or.inl ho; exact Or.inr ⟨hne.symm, h2, h1, h4, h3⟩
  have hsurv_t2 : ∀ z : Fin R_cap.map.F, D.isSurvFlag R_cap (R_cap.map.t2 z) ↔ D.isSurvFlag R_cap z := by
    intro z; unfold LiftInputData.isSurvFlag LiftInputData.isOuterRimFlag
    have hor : (∃ h, ∃ w, R_cap.map.SameFace ⟨R_cap.outer, h⟩ w ∧ R_cap.map.SameEdge w (R_cap.map.t2 z)) ↔
        (∃ h, ∃ w, R_cap.map.SameFace ⟨R_cap.outer, h⟩ w ∧ R_cap.map.SameEdge w z) :=
      ⟨fun ⟨h, w, hsf, hse⟩ => ⟨h, w, hsf, hse.trans (R_cap.map.sameEdge_t2 z).symm⟩,
       fun ⟨h, w, hsf, hse⟩ => ⟨h, w, hsf, hse.trans (R_cap.map.sameEdge_t2 z)⟩⟩
    rw [hor, hfl_t2 z, hR.1.1.t0_t2, hfl_t2 (R_cap.map.t0 z)]
  refine ⟨hinV_len, hisCE_len, hinV_iff, hisCE_iff, fun x hx => ?_, fun x hx => ?_⟩
  · rw [rendT0_getD R_cap ⟨x, hx⟩, hisCE_iff (R_cap.map.t0 ⟨x, hx⟩), hisCE_iff ⟨x, hx⟩]
    unfold LiftInputData.isCompEdge; rw [hsurv_t0, hR.1.1.t0_t0]; tauto
  · rw [rendT2_getD R_cap ⟨x, hx⟩, hisCE_iff (R_cap.map.t2 ⟨x, hx⟩), hisCE_iff ⟨x, hx⟩]
    unfold LiftInputData.isCompEdge; rw [hsurv_t2, hfl_t2, hR.1.1.t0_t2, hfl_t2]

theorem t1CompLoopList_eq (M : Map) (isCompE : List ℕ) (keep : Fin M.F → Bool)
    (hkeep : ∀ z : Fin M.F, keep z = true ↔ isCompE.getD z.1 0 ≠ 0) :
    ∀ (fuel : ℕ) (y : Fin M.F),
      t1CompLoopList (List.ofFn fun z => (M.t1 z : ℕ)) (List.ofFn fun z => (M.t2 z : ℕ))
        isCompE fuel y.1 = (LiftInputData.t1CompLoop M keep fuel y).1 := by
  intro fuel; induction fuel with
  | zero => intro y; rfl
  | succ fuel ih =>
    intro y
    unfold t1CompLoopList LiftInputData.t1CompLoop
    have ht2 : (List.ofFn fun z : Fin M.F => (M.t2 z : ℕ)).getD y.1 0 = (M.t2 y).1 := by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    have ht1 : (List.ofFn fun z : Fin M.F => (M.t1 z : ℕ)).getD (M.t2 y).1 0 = (M.t1 (M.t2 y)).1 := by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    by_cases hk : isCompE.getD y.1 0 ≠ 0
    · rw [ite_eq_left hk, (hkeep y).mpr hk]; rfl
    · have hkf : keep y = false := by
        cases h : keep y with
        | false => rfl
        | true => exact (hk ((hkeep y).mp h)).elim
      rw [ite_eq_right hk, hkf, ht2, ht1]; exact ih (M.t1 (M.t2 y))

theorem phase2_t1Comp_spec {S : Society} {B : Finset ℕ} {R_cap : Rendition}
    (hR : R_cap.IsRendition S) (hDM : IsDiskMap S B R_cap)
    (isCompE : List ℕ)
    (hce_t2 : ∀ x < R_cap.map.F, isCompE.getD ((rendT2 R_cap).getD x 0) 0 ≠ 0 ↔ isCompE.getD x 0 ≠ 0) :
    let F := R_cap.map.F
    let t1Comp := (List.range F).map
      (t1CompEntry (rendT1 R_cap) (rendT2 R_cap) isCompE (List.replicate F 0) F)
    let keep : Fin F → Bool := fun z => decide (isCompE.getD z.1 0 ≠ 0)
    t1Comp.length = F ∧
    (∀ x < F, t1Comp.getD x 0 < F) ∧
    (∀ z : Fin F, isCompE.getD z.1 0 ≠ 0 →
      t1Comp.getD z.1 0 = (LiftInputData.t1CompLoop R_cap.map.toMap keep F (R_cap.map.t1 z)).1) ∧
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
      (rendLab R_cap).getD ((rendT0 R_cap).getD z 0) 0) := by
  have hM := hR.1.1
  have hDMp := diskMap_encode_props hR hDM
  dsimp only
  wr_set F := R_cap.map.F
  wr_set t1Comp := (List.range F).map
    (t1CompEntry (rendT1 R_cap) (rendT2 R_cap) isCompE (List.replicate F 0) F)
  let keep : Fin F → Bool := fun z => decide (isCompE.getD z.1 0 ≠ 0)
  have ht1c_len : t1Comp.length = F := by simp [t1Comp]
  have hkeep_iff : ∀ z : Fin F, keep z = true ↔ isCompE.getD z.1 0 ≠ 0 := fun z => by
    simp [keep]
  have ht1_inv : ∀ x < F, (rendT1 R_cap).getD x 0 < F ∧ (rendT1 R_cap).getD ((rendT1 R_cap).getD x 0) 0 = x := by
    intro x hx; rw [rendT1_getD R_cap ⟨x, hx⟩, rendT1_getD R_cap (R_cap.map.t1 ⟨x, hx⟩), hM.t1_t1]
    exact ⟨(R_cap.map.t1 ⟨x, hx⟩).2, rfl⟩
  have ht2_inv : ∀ x < F, (rendT2 R_cap).getD x 0 < F ∧ (rendT2 R_cap).getD ((rendT2 R_cap).getD x 0) 0 = x := by
    intro x hx; rw [rendT2_getD R_cap ⟨x, hx⟩, rendT2_getD R_cap (R_cap.map.t2 ⟨x, hx⟩), hM.t2_t2]
    exact ⟨(R_cap.map.t2 ⟨x, hx⟩).2, rfl⟩
  have hrot_b := rotSteps_bounds ht1_inv ht2_inv hce_t2
  have ht1c_eq_loop : ∀ z : Fin F, isCompE.getD z.1 0 ≠ 0 →
      t1Comp.getD z.1 0 = (LiftInputData.t1CompLoop R_cap.map.toMap keep F (R_cap.map.t1 z)).1 := by
    intro z hkz
    rw [List.getD_eq_getElem _ _ (by rw [ht1c_len]; exact z.2)]
    simp only [t1Comp, List.getElem_map, List.getElem_range]
    unfold t1CompEntry
    rw [ite_eq_left hkz, rendT1_getD]
    exact t1CompLoopList_eq R_cap.map.toMap isCompE keep hkeep_iff F (R_cap.map.t1 z)
  have ht1c_lt : ∀ x < F, t1Comp.getD x 0 < F := by
    intro x hx
    by_cases hkx : isCompE.getD x 0 ≠ 0
    · rw [ht1c_eq_loop ⟨x, hx⟩ hkx]; exact (LiftInputData.t1CompLoop _ _ _ _).2
    · rw [List.getD_eq_getElem _ _ (by rw [ht1c_len]; exact hx)]
      simp only [t1Comp, List.getElem_map, List.getElem_range]
      unfold t1CompEntry; rw [ite_eq_right hkx, List.getD_eq_getElem _ _ (by simp; exact hx), List.getElem_replicate]
      wr_omega
  -- Define `σ : Fin F → Fin F := t1 ∘ t2` (vertex rotation bijection).
  let σ : Fin F → Fin F := fun z => R_cap.map.t1 (R_cap.map.t2 z)
  have hσ_val : ∀ (n : ℕ) (z : Fin F),
      (σ^[n] z).1 = (fun x => (rendT1 R_cap).getD ((rendT2 R_cap).getD x 0) 0)^[n] z.1 := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih z,
        rendT2_getD, rendT1_getD]
  have hσ_sv : ∀ (n : ℕ) (z : Fin F), R_cap.map.SameVertex z (σ^[n] z) := by
    intro n; induction n with
    | zero => intro z; exact R_cap.map.sameVertex_refl z
    | succ n ih =>
      intro z; rw [Function.iterate_succ_apply']
      exact (ih z).trans ((R_cap.map.sameVertex_t2 _).trans (R_cap.map.sameVertex_t1 _))
  have hσ_inj : Function.Injective σ := by
    intro a b hab
    have h1 := congrArg R_cap.map.t1 hab
    simp only [σ, hM.t1_t1] at h1
    have h2 := congrArg R_cap.map.t2 h1
    simpa only [hM.t2_t2] using h2
  -- First-return characterization of `σC(z) = t1Comp[t2[z]]` on kept flags `z`:
  let σC : ℕ → ℕ := fun x => t1Comp.getD ((rendT2 R_cap).getD x 0) 0
  have hσC_first : ∀ z : Fin F, isCompE.getD z.1 0 ≠ 0 →
      let s := rotStepsAux (rendT1 R_cap) (rendT2 R_cap) isCompE F (σ z).1
      s < F ∧ σC z.1 = (σ^[s + 1] z).1 ∧ isCompE.getD (σC z.1) 0 ≠ 0 ∧
      ∀ j, 0 < j → j < s + 1 → isCompE.getD (σ^[j] z).1 0 = 0 := by
    intro z hkz
    have hkz2 : isCompE.getD (R_cap.map.t2 z).1 0 ≠ 0 := by
      have := (hce_t2 z.1 z.2).mpr hkz; rwa [rendT2_getD] at this
    have hrs_lt : rotSteps (rendT1 R_cap) (rendT2 R_cap) isCompE F (R_cap.map.t2 z).1 < F :=
      hrot_b.1 (R_cap.map.t2 z).1 (R_cap.map.t2 z).2 hkz2
    unfold rotSteps at hrs_lt
    rw [ite_eq_left hkz2, rendT1_getD] at hrs_lt
    have hspec := rotStepsAux_spec (rendT1 R_cap) (rendT2 R_cap) isCompE F (σ z).1
    have hval : σC z.1 = (σ^[rotStepsAux (rendT1 R_cap) (rendT2 R_cap) isCompE F (σ z).1 + 1] z).1 := by
      dsimp only [σC]
      rw [rendT2_getD, List.getD_eq_getElem _ _ (by rw [ht1c_len]; exact (R_cap.map.t2 z).2)]
      simp only [t1Comp, List.getElem_map, List.getElem_range]
      unfold t1CompEntry
      rw [ite_eq_left hkz2, rendT1_getD, hspec.2.2, ← hσ_val, ← Function.iterate_succ_apply]
    refine ⟨hrs_lt, hval, ?_, fun j hj0 hjlt => ?_⟩
    · rw [hval, Function.iterate_succ_apply, hσ_val]; exact hspec.2.1 hrs_lt
    · have hj1 : j - 1 < rotStepsAux (rendT1 R_cap) (rendT2 R_cap) isCompE F (σ z).1 := by wr_omega
      have h1 := hspec.1 (j - 1) hj1
      rw [← hσ_val, ← Function.iterate_succ_apply, show (j - 1).succ = j by wr_omega] at h1
      exact h1
  have hσ_cl : ∀ z < F, isCompE.getD z 0 ≠ 0 →
      let y := σC z
      y < F ∧ isCompE.getD y 0 ≠ 0 ∧ (rendLab R_cap).getD y 0 = (rendLab R_cap).getD z 0 := by
    intro z hz hkz
    obtain ⟨_, hval, hky, _⟩ := hσC_first ⟨z, hz⟩ hkz
    let s := rotStepsAux (rendT1 R_cap) (rendT2 R_cap) isCompE F (σ ⟨z, hz⟩).1
    have hlt : σC z < F := by rw [hval]; exact (σ^[s + 1] ⟨z, hz⟩).2
    have hlab : (rendLab R_cap).getD (σC z) 0 = (rendLab R_cap).getD z 0 := by
      rw [hval, rendLab_getD R_cap (σ^[s + 1] ⟨z, hz⟩), rendLab_getD R_cap ⟨z, hz⟩]
      have hsv := hσ_sv (s + 1) ⟨z, hz⟩
      rw [hR.1.lab_eq_of_sameVertex hsv]
    exact ⟨hlt, hky, hlab⟩
  have hσ_inj_ce : ∀ a b, a < F → b < F → isCompE.getD a 0 ≠ 0 → isCompE.getD b 0 ≠ 0 →
      σC a = σC b → a = b := by
    intro a b ha hb hka hkb hEq
    obtain ⟨_, hval_a, _, hmin_a⟩ := hσC_first ⟨a, ha⟩ hka
    obtain ⟨_, hval_b, _, hmin_b⟩ := hσC_first ⟨b, hb⟩ hkb
    wr_set sa := rotStepsAux (rendT1 R_cap) (rendT2 R_cap) isCompE F (σ ⟨a, ha⟩).1
    wr_set sb := rotStepsAux (rendT1 R_cap) (rendT2 R_cap) isCompE F (σ ⟨b, hb⟩).1
    have hfin : σ^[sa + 1] ⟨a, ha⟩ = σ^[sb + 1] ⟨b, hb⟩ := Fin.ext (hval_a.symm.trans (hEq.trans hval_b))
    have hcontra : ∀ (x y : Fin F) (sx sy : ℕ), isCompE.getD x.1 0 ≠ 0 →
        (∀ j, 0 < j → j < sy + 1 → isCompE.getD (σ^[j] y).1 0 = 0) →
        sx < sy → σ^[sx + 1] x = σ^[sy + 1] y → False := by
      intro x y sx sy hkx hminy hlt hE
      have h1 : x = σ^[sy - sx] y := by
        apply hσ_inj.iterate (sx + 1)
        rw [← Function.iterate_add_apply, show sx + 1 + (sy - sx) = sy + 1 by wr_omega]
        exact hE
      have h0 := hminy (sy - sx) (by wr_omega) (by wr_omega)
      rw [← h1] at h0; exact hkx h0
    rcases Nat.lt_trichotomy sa sb with hlt | hse | hlt
    · exact (hcontra ⟨a, ha⟩ ⟨b, hb⟩ sa sb hka hmin_b hlt hfin).elim
    · rw [hse] at hfin
      exact congrArg Fin.val (hσ_inj.iterate (sb + 1) hfin)
    · exact (hcontra ⟨b, hb⟩ ⟨a, ha⟩ sb sa hkb hmin_a hlt hfin.symm).elim
  -- Every kept flag in the same `σ`-orbit as `z1` is an iterate of `z1` under `σC`:
  have hσC_orbit : ∀ (n : ℕ) (z : Fin F), isCompE.getD z.1 0 ≠ 0 →
      isCompE.getD (σ^[n] z).1 0 ≠ 0 → ∃ k, σC^[k] z.1 = (σ^[n] z).1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro z hkz hkn
      cases n with
      | zero => exact ⟨0, rfl⟩
      | succ n' =>
        obtain ⟨_, hval, hky, hmin⟩ := hσC_first z hkz
        wr_set s := rotStepsAux (rendT1 R_cap) (rendT2 R_cap) isCompE F (σ z).1
        have hle : s + 1 ≤ n' + 1 := by
          by_contra hgt
          have h0 := hmin (n' + 1) (by wr_omega) (by wr_omega)
          exact hkn h0
        have hlt_rem : (n' + 1) - (s + 1) < n' + 1 := by wr_omega
        have hy_lt : σC z.1 < F := (hσ_cl z.1 z.2 hkz).1
        have hnext : σ^[(n' + 1) - (s + 1)] ⟨σC z.1, hy_lt⟩ = σ^[n' + 1] z := by
          have hze : (⟨σC z.1, hy_lt⟩ : Fin F) = σ^[s + 1] z := Fin.ext hval
          rw [hze, ← Function.iterate_add_apply, Nat.sub_add_cancel hle]
        have hkn' : isCompE.getD (σ^[(n' + 1) - (s + 1)] ⟨σC z.1, hy_lt⟩).1 0 ≠ 0 := by
          rw [hnext]; exact hkn
        obtain ⟨k, hk⟩ := ih ((n' + 1) - (s + 1)) hlt_rem ⟨σC z.1, hy_lt⟩ hky hkn'
        refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply, hk, hnext]
  have hσ_cov : ∀ z1 z2, z1 < F → z2 < F → isCompE.getD z1 0 ≠ 0 → isCompE.getD z2 0 ≠ 0 →
      (rendLab R_cap).getD z1 0 = (rendLab R_cap).getD z2 0 →
      ∃ k, σC^[k] z1 = z2 ∨ σC^[k] z1 = (rendT2 R_cap).getD z2 0 := by
    intro z1 z2 hz1 hz2 hk1 hk2 hlab
    have hlab_eq : R_cap.map.lab ⟨z1, hz1⟩ = R_cap.map.lab ⟨z2, hz2⟩ := by
      have h1 := (hDMp.2 ⟨z1, hz1⟩).1
      have h2 := (hDMp.2 ⟨z2, hz2⟩).1
      have h3 := (hDMp.2 ⟨z1, hz1⟩).2.1
      have h4 := (hDMp.2 ⟨z2, hz2⟩).2.1
      rw [h3, h4] at hlab
      rw [h1, h2]; congr 1; wr_omega
    have hsv : R_cap.map.SameVertex ⟨z1, hz1⟩ ⟨z2, hz2⟩ :=
      hR.1.2.2 ⟨z1, hz1⟩ ⟨z2, hz2⟩ _ (hDMp.2 ⟨z1, hz1⟩).1 (hlab_eq.symm.trans (hDMp.2 ⟨z1, hz1⟩).1)
    have hper : ∀ x : Fin F, ∃ p, 0 < p ∧ σ^[p] x = x := by
      intro x
      have hnot : ¬ Function.Injective (fun k : Fin (F + 1) => σ^[k.1] x) := by
        intro hi; have := Fintype.card_le_of_injective _ hi; simp at this
      rw [Function.Injective] at hnot; push Not at hnot
      obtain ⟨i, j, hij, hne⟩ := hnot
      rcases Nat.lt_trichotomy i.1 j.1 with hlt | hEq | hlt
      · refine ⟨j.1 - i.1, by wr_omega, hσ_inj.iterate i.1 ?_⟩
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]; exact hij.symm
      · exact (hne (Fin.ext hEq)).elim
      · refine ⟨i.1 - j.1, by wr_omega, hσ_inj.iterate j.1 ?_⟩
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]; exact hij
    have hmul_per : ∀ (x : Fin F) (p : ℕ), σ^[p] x = x → ∀ q, σ^[p * q] x = x := by
      intro x p hp q; induction q with
      | zero => rfl
      | succ q ihq => rw [Nat.mul_succ, Function.iterate_add_apply, hp, ihq]
    have hconj : ∀ (n : ℕ) (x : Fin F), R_cap.map.t2 (σ^[n] (R_cap.map.t2 (σ^[n] x))) = x := by
      intro n; induction n with
      | zero => intro x; exact hM.t2_t2 x
      | succ n ih =>
        intro x
        rw [Function.iterate_succ_apply' σ n x, Function.iterate_succ_apply σ n]
        have hstep1 : σ (R_cap.map.t2 (σ (σ^[n] x))) = R_cap.map.t2 (σ^[n] x) := by
          dsimp only [σ]; rw [hM.t2_t2, hM.t1_t1]
        rw [hstep1]; exact ih x
    have hstep' : ∀ x y : Fin F, R_cap.map.vStep x y → ∃ n, σ^[n] x = y ∨ σ^[n] x = R_cap.map.t2 y := by
      intro x y hxy
      rcases hxy with rfl | rfl
      · obtain ⟨p, hp0, hp⟩ := hper x
        refine ⟨p - 1, Or.inr ?_⟩
        have h1 : σ (σ^[p - 1] x) = x := by
          rw [← Function.iterate_succ_apply' σ, show (p - 1).succ = p by wr_omega]; exact hp
        have h2 := congrArg R_cap.map.t1 h1
        simp only [σ, hM.t1_t1] at h2
        have h3 := congrArg R_cap.map.t2 h2
        simpa only [hM.t2_t2] using h3
      · exact ⟨0, Or.inr (hM.t2_t2 x).symm⟩
    have hsym_orb : ∀ x y : Fin F, (∃ n, σ^[n] x = y ∨ σ^[n] x = R_cap.map.t2 y) →
        ∃ m, σ^[m] y = x ∨ σ^[m] y = R_cap.map.t2 x := by
      rintro x y ⟨n, rfl | heq⟩
      · obtain ⟨p, hp0, hp⟩ := hper x
        let r := n % p
        have hmod : σ^[n] x = σ^[r] x := by
          have hdiv : n = r + p * (n / p) := by have := Nat.div_add_mod n p; wr_omega
          conv_lhs => rw [hdiv, Function.iterate_add_apply, hmul_per x p hp]
        refine ⟨p - r, Or.inl ?_⟩
        rw [hmod, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt (Nat.mod_lt n hp0)), hp]
      · refine ⟨n, Or.inr ?_⟩
        have hy : y = R_cap.map.t2 (σ^[n] x) := by
          have := congrArg R_cap.map.t2 heq; simpa [hM.t2_t2] using this.symm
        rw [hy]
        have := congrArg R_cap.map.t2 (hconj n x)
        simpa [hM.t2_t2] using this
    have htrans_orb : ∀ x y z : Fin F,
        (∃ n, σ^[n] x = y ∨ σ^[n] x = R_cap.map.t2 y) →
        (∃ m, σ^[m] y = z ∨ σ^[m] y = R_cap.map.t2 z) →
        ∃ k, σ^[k] x = z ∨ σ^[k] x = R_cap.map.t2 z := by
      rintro x y z ⟨n, rfl | h1⟩ ⟨m, rfl | h2⟩
      · exact ⟨m + n, Or.inl (by rw [Function.iterate_add_apply])⟩
      · exact ⟨m + n, Or.inr (by rw [Function.iterate_add_apply]; exact h2)⟩
      · have hy : y = R_cap.map.t2 (σ^[n] x) := by
          have := congrArg R_cap.map.t2 h1; simpa [hM.t2_t2] using this.symm
        obtain ⟨p, hp0, hp⟩ := hper x
        let k := p * (m + 1) - m + n
        refine ⟨k, Or.inr ?_⟩
        have hge : m ≤ p * (m + 1) := by wr_nlinarith
        have hkey : σ^[m] (σ^[k] x) = σ^[n] x := by
          rw [← Function.iterate_add_apply, show m + k = n + p * (m + 1) by wr_omega,
            Function.iterate_add_apply, hmul_per x p hp]
        have hcj := hconj m (σ^[k] x)
        rw [hkey, ← hy] at hcj
        exact hcj.symm
      · have hy : y = R_cap.map.t2 (σ^[n] x) := by
          have := congrArg R_cap.map.t2 h1; simpa [hM.t2_t2] using this.symm
        obtain ⟨p, hp0, hp⟩ := hper x
        let k := p * (m + 1) - m + n
        refine ⟨k, Or.inl ?_⟩
        have hge : m ≤ p * (m + 1) := by wr_nlinarith
        have hkey : σ^[m] (σ^[k] x) = σ^[n] x := by
          rw [← Function.iterate_add_apply, show m + k = n + p * (m + 1) by wr_omega,
            Function.iterate_add_apply, hmul_per x p hp]
        have hcj := hconj m (σ^[k] x)
        rw [hkey, ← hy, h2, hM.t2_t2] at hcj
        exact hcj.symm
    have horbit_sv : ∀ a b : Fin F, R_cap.map.SameVertex a b →
        ∃ n, σ^[n] a = b ∨ σ^[n] a = R_cap.map.t2 b := by
      intro a b hab
      have hgen := Map.sameVertex_iff_eqvGen.mp hab
      clear hab
      induction hgen with
      | refl _ => exact ⟨0, Or.inl rfl⟩
      | rel _ _ hr => exact hstep' _ _ hr
      | symm _ _ _ ih => exact hsym_orb _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact htrans_orb _ _ _ ih1 ih2
    rcases horbit_sv ⟨z1, hz1⟩ ⟨z2, hz2⟩ hsv with ⟨n, h1 | h2⟩
    · have hkn : isCompE.getD (σ^[n] ⟨z1, hz1⟩).1 0 ≠ 0 := by rw [h1]; exact hk2
      obtain ⟨k, hk⟩ := hσC_orbit n ⟨z1, hz1⟩ hk1 hkn
      exact ⟨k, Or.inl (by rw [hk, h1])⟩
    · have ht2z2 : (rendT2 R_cap).getD z2 0 = (R_cap.map.t2 ⟨z2, hz2⟩).1 := rendT2_getD R_cap ⟨z2, hz2⟩
      have hkn : isCompE.getD (σ^[n] ⟨z1, hz1⟩).1 0 ≠ 0 := by
        rw [h2, ← ht2z2]; exact (hce_t2 z2 hz2).mpr hk2
      obtain ⟨k, hk⟩ := hσC_orbit n ⟨z1, hz1⟩ hk1 hkn
      exact ⟨k, Or.inr (by rw [hk, h2, ht2z2])⟩
  have ht2_t0 : ∀ z < F,
      (rendLab R_cap).getD ((rendT0 R_cap).getD ((rendT2 R_cap).getD z 0) 0) 0 =
      (rendLab R_cap).getD ((rendT0 R_cap).getD z 0) 0 := by
    intro z hz
    rw [rendT2_getD R_cap ⟨z, hz⟩, rendT0_getD R_cap (R_cap.map.t2 ⟨z, hz⟩),
      rendT0_getD R_cap ⟨z, hz⟩, hM.t0_t2, rendLab_getD, rendLab_getD, (hR.1.2.1 _).2]
  exact ⟨ht1c_len, ht1c_lt, ht1c_eq_loop, hσ_cl, hσ_inj_ce, hσ_cov, ht2_t0⟩

/-! ## Section 5: Phase 3 pure bridge -/

theorem phase3_findLab_spec (D : LiftInputData) (hD : D.IsValid)
    {B_cap : Finset ℕ} {R_cap : Rendition}
    (hBG : DiskBagGuarantees D.S_cap_algo B_cap)
    (hDCS : DiskCellStructure D.S_cap_algo B_cap R_cap) :
    let fIn := findLabFlagPrefix (rendLab R_cap) (D.J.n + 1) R_cap.map.F
    ∃ hlt : fIn < R_cap.map.F, R_cap.map.lab ⟨fIn, hlt⟩ = some D.J.n := by
  obtain ⟨f0, hf0⟩ := D.exists_f_in_cap hD hBG hDCS
  have hex : ∃ z < R_cap.map.F, (rendLab R_cap).getD z 0 = D.J.n + 1 :=
    ⟨f0.1, f0.2, by rw [rendLab_getD, hf0]⟩
  obtain ⟨hlt, hlab⟩ := findLabFlagPrefix_spec (rendLab R_cap) (D.J.n + 1) R_cap.map.F
    (by rw [rendLab_length]) hex
  refine ⟨hlt, ?_⟩
  rw [rendLab_getD R_cap ⟨_, hlt⟩] at hlab
  cases hl : R_cap.map.lab ⟨_, hlt⟩ with
  | none => rw [hl] at hlab; exact (Nat.succ_ne_zero D.J.n hlab.symm).elim
  | some v => rw [hl] at hlab; congr 1; exact Nat.succ.inj hlab

theorem phase3_bfs2_iff (D : LiftInputData)
    {R_cap : Rendition} (hR : R_cap.IsRendition D.S_cap_algo)
    (f_in : Fin R_cap.map.F)
    (isCompE inR : List ℕ)
    (hCE_iff : ∀ z : Fin R_cap.map.F, isCompE.getD z.1 0 ≠ 0 ↔ D.isCompEdge R_cap z)
    (hCE_t2 : ∀ z : Fin R_cap.map.F, D.isCompEdge R_cap (R_cap.map.t2 z) ↔ D.isCompEdge R_cap z)
    (hinR01 : ∀ z < R_cap.map.F, inR.getD z 0 = 0 ∨ inR.getD z 0 = 1)
    (hinR_iff : ∀ z < R_cap.map.F, inR.getD z 0 = 1 ↔
      Relation.ReflTransGen (bfs3Step (rendT0 R_cap) (rendT1 R_cap) (rendT2 R_cap) isCompE) f_in.1 z) :
    ∀ z : Fin R_cap.map.F, inR.getD z.1 0 ≠ 0 ↔ D.ReachIn R_cap f_in z := by
  have hM := hR.1.1
  have hsym : ∀ u v : Fin R_cap.map.F,
      R_cap.map.toMap.faceStepOff (D.isCompEdge R_cap) u v →
      R_cap.map.toMap.faceStepOff (D.isCompEdge R_cap) v u := by
    intro u v h
    rcases h with (rfl | rfl) | ⟨rfl, hno⟩
    · exact Or.inl (Or.inl (hM.t0_t0 u).symm)
    · exact Or.inl (Or.inr (hM.t1_t1 u).symm)
    · exact Or.inr ⟨(hM.t2_t2 u).symm, fun h => hno ((hCE_t2 u).mp h)⟩
  have hiff : ∀ u v : Fin R_cap.map.F,
      R_cap.map.toMap.faceStepOff (D.isCompEdge R_cap) u v ↔
      bfs3Step (rendT0 R_cap) (rendT1 R_cap) (rendT2 R_cap) isCompE u.1 v.1 := by
    intro u v
    unfold Map.faceStepOff Map.fStep bfs3Step
    rw [rendT0_getD, rendT1_getD, rendT2_getD]
    have h0 : isCompE.getD u.1 0 = 0 ↔ ¬ D.isCompEdge R_cap u := by
      rw [← hCE_iff u]; simp
    rw [h0]; simp only [Fin.ext_iff]; tauto
  intro z
  have hne1 : inR.getD z.1 0 ≠ 0 ↔ inR.getD z.1 0 = 1 := by
    rcases hinR01 z.1 z.2 with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  rw [hne1, hinR_iff z.1 z.2]
  exact bfs3Step_reflTransGen_iff_eqvGen_fin
    (fun u => by rw [rendT0_getD]; exact (R_cap.map.t0 u).2)
    (fun u => by rw [rendT1_getD]; exact (R_cap.map.t1 u).2)
    (fun u => by rw [rendT2_getD]; exact (R_cap.map.t2 u).2)
    hiff hsym f_in z

theorem phase3_onW_rep_spec (D : LiftInputData)
    {B_cap : Finset ℕ} {R_cap : Rendition}
    (hR : R_cap.IsRendition D.S_cap_algo) (hDM : IsDiskMap D.S_cap_algo B_cap R_cap)
    (f_in : Fin R_cap.map.F) (isCompE inR : List ℕ)
    (hCE_iff : ∀ z : Fin R_cap.map.F, isCompE.getD z.1 0 ≠ 0 ↔ D.isCompEdge R_cap z)
    (hinR_iff : ∀ z : Fin R_cap.map.F, inR.getD z.1 0 ≠ 0 ↔ D.ReachIn R_cap f_in z) :
    let F := R_cap.map.F
    let onW := markOnWPrefix (rendLab R_cap) isCompE inR (List.replicate D.nCap 0) F
    let repFlag := markRepPrefix (rendLab R_cap) isCompE (List.replicate D.nCap 0) F
    onW.length = D.nCap ∧ repFlag.length = D.nCap ∧
    (∀ u < D.nCap, onW.getD u 0 ≠ 0 ↔ D.onW R_cap f_in u) ∧
    (∀ u < D.nCap, repFlag.getD u 0 ≠ 0 →
      repFlag.getD u 0 - 1 < F ∧ isCompE.getD (repFlag.getD u 0 - 1) 0 ≠ 0 ∧
      (rendLab R_cap).getD (repFlag.getD u 0 - 1) 0 - 1 = u) ∧
    (∀ z < F, isCompE.getD z 0 ≠ 0 → repFlag.getD ((rendLab R_cap).getD z 0 - 1) 0 ≠ 0) := by
  have hDMp := diskMap_encode_props hR hDM
  dsimp only
  wr_set F := R_cap.map.F
  wr_set onW := markOnWPrefix (rendLab R_cap) isCompE inR (List.replicate D.nCap 0) F
  wr_set repFlag := markRepPrefix (rendLab R_cap) isCompE (List.replicate D.nCap 0) F
  have hB : ∀ z < F, (rendLab R_cap).getD z 0 - 1 < (List.replicate D.nCap 0).length := fun z hz => by
    rw [List.length_replicate]; exact (hDMp.2 ⟨z, hz⟩).2.2.2
  refine ⟨by rw [markOnWPrefix_length, List.length_replicate],
    by rw [markRepPrefix_length, List.length_replicate], fun u hu => ?_, fun u hu hne => ?_, fun z hz hkz => ?_⟩
  · rw [markOnWPrefix_getD_ne_zero _ _ _ _ F hB (by simp; exact hu)]
    have h0 : (List.replicate D.nCap 0).getD u 0 = 0 := by
      rw [List.getD_eq_getElem _ _ (by simp; exact hu), List.getElem_replicate]
    simp only [h0, ne_eq, not_true_eq_false, false_or]
    unfold LiftInputData.onW
    constructor
    · rintro ⟨z, hz, hce, hin, hlz⟩
      have hfl : LiftInputData.flagLab R_cap ⟨z, hz⟩ = u := by
        have h1 := (hDMp.2 ⟨z, hz⟩).2.1; rw [h1] at hlz; wr_omega
      exact ⟨⟨z, hz⟩, (hCE_iff ⟨z, hz⟩).mp hce, (hinR_iff ⟨z, hz⟩).mp hin, hfl ▸ (hDMp.2 ⟨z, hz⟩).1⟩
    · rintro ⟨z, hce, hin, hlz⟩
      refine ⟨z.1, z.2, (hCE_iff z).mpr hce, (hinR_iff z).mpr hin, ?_⟩
      rw [rendLab_getD, hlz]; exact Nat.add_sub_cancel u 1
  · obtain ⟨h1, _⟩ := markRepPrefix_spec (rendLab R_cap) isCompE (List.replicate D.nCap 0) F hB (by simp; exact hu)
    rcases h1 hne with h0 | ⟨z, hz, heq, hce, hlz⟩
    · have hz0 : (List.replicate D.nCap 0).getD u 0 = 0 := by
        rw [List.getD_eq_getElem _ _ (by simp; exact hu), List.getElem_replicate]
      rw [hz0] at h0; exact (hne h0).elim
    · rw [heq]; exact ⟨by wr_omega, by simpa using hce, by simpa using hlz⟩
  · have hu_lt : (rendLab R_cap).getD z 0 - 1 < D.nCap := (hDMp.2 ⟨z, hz⟩).2.2.2
    exact (markRepPrefix_spec (rendLab R_cap) isCompE (List.replicate D.nCap 0) F hB
      (by simp; exact hu_lt)).2 ⟨z, hz, hkz, rfl⟩

theorem phase3_start_onOmega_valid (D : LiftInputData) (hD : D.IsValid)
    {B_cap : Finset ℕ} {R_cap : Rendition}
    (hR : R_cap.IsRendition D.S_cap_algo) (hDM : IsDiskMap D.S_cap_algo B_cap R_cap)
    (f_in : Fin R_cap.map.F) (onW : List ℕ)
    (honW_iff : ∀ u < D.nCap, onW.getD u 0 ≠ 0 ↔ D.onW R_cap f_in u) :
    let res := findOnWOmegaPrefix D.Ω onW D.Ω.length
    (res.1 ≠ 0 →
      let zIn := (findOuterFlagPrefix (rendT0 R_cap) (rendT1 R_cap) (rendLab R_cap)
        R_cap.outer (res.2 + 1) R_cap.map.F).2
      ∃ hlt : zIn < R_cap.map.F, res.2 < D.nCap ∧ D.IsBfsStart R_cap f_in res.2 ⟨zIn, hlt⟩) ∧
    (res.1 = 0 → ∀ i < D.Ω.length, D.Ω.getD i 0 < D.nCap ∧ onW.getD (D.Ω.getD i 0) 0 = 0) := by
  have houter : R_cap.outer < R_cap.map.F := hDM.2.1.choose
  have hΩ_len : R_cap.map.faceLength ⟨R_cap.outer, houter⟩ = D.Ω.length := hDM.2.1.choose_spec.1
  have hΩ_lab : ∀ i : Fin D.Ω.length,
      R_cap.map.lab (R_cap.map.faceStep^[i.1] ⟨R_cap.outer, houter⟩) = some D.Ω[i] := hDM.2.1.choose_spec.2
  have hΩ_lt : ∀ i < D.Ω.length, D.Ω.getD i 0 < D.nCap := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]
    have h1 : D.Ω[i]'hi < D.J.n := hD.2.1.2.2 _ (List.getElem_mem hi)
    unfold LiftInputData.nCap; wr_omega
  have hfs_val : ∀ k : ℕ,
      (fun y => (rendT1 R_cap).getD ((rendT0 R_cap).getD y 0) 0)^[k] R_cap.outer =
        (R_cap.map.faceStep^[k] ⟨R_cap.outer, houter⟩).1 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, rendT0_getD, rendT1_getD]; rfl
  dsimp only
  rcases findOnWOmegaPrefix_spec D.Ω onW D.Ω.length (le_refl _) with ⟨h1, i, hi, heq, hon⟩ | ⟨h0, hall⟩
  · refine ⟨fun _ => ?_, fun h => by wr_omega⟩
    have hv0_lt : (findOnWOmegaPrefix D.Ω onW D.Ω.length).2 < D.nCap := by rw [← heq]; exact hΩ_lt i hi
    have hv0_Ω : (findOnWOmegaPrefix D.Ω onW D.Ω.length).2 ∈ D.Ω := by
      rw [← heq, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    have hfl_le : D.Ω.length ≤ R_cap.map.F := by
      rw [← hΩ_len]; exact faceLength_le_F hR.1.1 ⟨R_cap.outer, houter⟩
    have hex : ∃ k < R_cap.map.F,
        (rendLab R_cap).getD ((fun y => (rendT1 R_cap).getD ((rendT0 R_cap).getD y 0) 0)^[k] R_cap.outer) 0 =
        (findOnWOmegaPrefix D.Ω onW D.Ω.length).2 + 1 := by
      refine ⟨i, by wr_omega, ?_⟩
      rw [hfs_val i, rendLab_getD, hΩ_lab ⟨i, hi⟩, ← heq, List.getD_eq_getElem D.Ω 0 hi]; rfl
    obtain ⟨k, _, hkeq, hklab⟩ :=
      (findOuterFlagPrefix_spec (rendT0 R_cap) (rendT1 R_cap) (rendLab R_cap) R_cap.outer
        ((findOnWOmegaPrefix D.Ω onW D.Ω.length).2 + 1) R_cap.map.F).2 hex
    wr_set zIn := (findOuterFlagPrefix (rendT0 R_cap) (rendT1 R_cap) (rendLab R_cap) R_cap.outer
      ((findOnWOmegaPrefix D.Ω onW D.Ω.length).2 + 1) R_cap.map.F).2
    have hz_eq : zIn = (R_cap.map.faceStep^[k] ⟨R_cap.outer, houter⟩).1 := by rw [hkeq, hfs_val]
    have hlt : zIn < R_cap.map.F := by rw [hz_eq]; exact (R_cap.map.faceStep^[k] ⟨R_cap.outer, houter⟩).2
    have hsf : R_cap.map.SameFace ⟨R_cap.outer, houter⟩ ⟨zIn, hlt⟩ := by
      have hfin : (⟨zIn, hlt⟩ : Fin R_cap.map.F) = R_cap.map.faceStep^[k] ⟨R_cap.outer, houter⟩ :=
        Fin.ext hz_eq
      rw [hfin]; exact R_cap.map.sameFace_faceStep_iterate _ k
    have hlab_z : R_cap.map.lab ⟨zIn, hlt⟩ = some (findOnWOmegaPrefix D.Ω onW D.Ω.length).2 := by
      rw [rendLab_getD R_cap ⟨zIn, hlt⟩] at hklab
      cases hl : R_cap.map.lab ⟨zIn, hlt⟩ with
      | none => rw [hl] at hklab; exact (Nat.succ_ne_zero _ hklab.symm).elim
      | some v => rw [hl] at hklab; congr 1; exact Nat.succ.inj hklab
    have hsurv_z : D.isSurvFlag R_cap ⟨zIn, hlt⟩ :=
      Or.inl ⟨houter, ⟨zIn, hlt⟩, hsf, R_cap.map.sameEdge_refl _⟩
    have hfs_inComp : ∀ n, D.inCompΩFlag R_cap (R_cap.map.faceStep^[n] ⟨R_cap.outer, houter⟩) := by
      intro n; induction n with
      | zero => exact ⟨houter, .refl _⟩
      | succ n ih =>
        obtain ⟨_, hg⟩ := ih
        rw [Function.iterate_succ_apply']
        refine ⟨houter, .trans _ (R_cap.map.t0 (R_cap.map.faceStep^[n] ⟨R_cap.outer, houter⟩)) _
          (.trans _ (R_cap.map.faceStep^[n] ⟨R_cap.outer, houter⟩) _ hg
            (.rel _ _ (Or.inr (Or.inr ⟨rfl, Or.inl ⟨houter, _, R_cap.map.sameFace_faceStep_iterate _ n,
              R_cap.map.sameEdge_refl _⟩⟩))))
          (.rel _ _ (Or.inl rfl))⟩
    have hin_z : D.inCompΩFlag R_cap ⟨zIn, hlt⟩ := by
      have hfin : (⟨zIn, hlt⟩ : Fin R_cap.map.F) = R_cap.map.faceStep^[k] ⟨R_cap.outer, houter⟩ :=
        Fin.ext hz_eq
      rw [hfin]; exact hfs_inComp k
    have hin_t0z : D.inCompΩFlag R_cap (R_cap.map.t0 ⟨zIn, hlt⟩) := by
      obtain ⟨_, hg⟩ := hin_z
      exact ⟨houter, .trans _ ⟨zIn, hlt⟩ _ hg (.rel _ _ (Or.inr (Or.inr ⟨rfl, hsurv_z⟩)))⟩
    have hDMp := diskMap_encode_props hR hDM
    have hce_z : D.isCompEdge R_cap ⟨zIn, hlt⟩ :=
      ⟨hsurv_z, ⟨⟨zIn, hlt⟩, (hDMp.2 _).1, hin_z⟩, ⟨R_cap.map.t0 ⟨zIn, hlt⟩, (hDMp.2 _).1, hin_t0z⟩⟩
    exact ⟨hlt, hv0_lt, hce_z, hlab_z, (honW_iff _ hv0_lt).mp hon, Or.inl ⟨hv0_Ω, houter, hsf⟩⟩
  · exact ⟨fun h => (h h0).elim, fun _ i hi => ⟨hΩ_lt i hi, hall i hi⟩⟩

theorem phase3_start_bfs3_valid (D : LiftInputData) (hD : D.IsValid)
    {B_cap : Finset ℕ} {R_cap : Rendition}
    (hBG : DiskBagGuarantees D.S_cap_algo B_cap)
    (hR : R_cap.IsRendition D.S_cap_algo)
    (hDCS : DiskCellStructure D.S_cap_algo B_cap R_cap)
    (hDM : IsDiskMap D.S_cap_algo B_cap R_cap)
    (f_in : Fin R_cap.map.F) (hf_in : R_cap.map.lab f_in = some D.J.n)
    (isCompE onW visV qV out : List ℕ) (tail : ℕ)
    (hCE_iff : ∀ z : Fin R_cap.map.F, isCompE.getD z.1 0 ≠ 0 ↔ D.isCompEdge R_cap z)
    (honW_iff : ∀ u < D.nCap, onW.getD u 0 ≠ 0 ↔ D.onW R_cap f_in u)
    (hΩ_not_onW : ∀ w0 ∈ D.Ω, onW.getD w0 0 = 0)
    (hΩ_vis : ∀ w0 ∈ D.Ω, visV.getD w0 0 ≠ 0)
    (hInv : Bfs3VInv R_cap.map.F D.nCap (rendT0 R_cap) (rendLab R_cap) isCompE onW D.Ω
      visV qV tail tail (out.getD 2 0) (out.getD 0 0) (out.getD 1 0)) :
    out.getD 2 0 ≠ 0 ∧
    ∃ hlt : out.getD 1 0 < R_cap.map.F,
      out.getD 0 0 < D.nCap ∧
      D.IsBfsStart R_cap f_in (out.getD 0 0) ⟨out.getD 1 0, hlt⟩ := by
  classical
  have hDMp := diskMap_encode_props hR hDM
  let keep : Fin R_cap.map.F → Bool := fun z => decide (isCompE.getD z.1 0 ≠ 0)
  let inR_b : Fin R_cap.map.F → Bool := fun z => decide (D.ReachIn R_cap f_in z)
  have hex_start := (D.algoCycle_correct hD hBG hR hDCS hDM f_in hf_in keep
    (fun z => by dsimp only [keep]; rw [decide_eq_true_eq, hCE_iff z])
    inR_b (fun z => by dsimp only [inR_b]; exact iff_of_eq (@decide_eq_true_eq (D.ReachIn R_cap f_in z) _))).1
  obtain ⟨vS, zS, hceS, hlabS, honS, hcaseS⟩ := hex_start
  have hfound_ne : out.getD 2 0 ≠ 0 := by
    rcases hcaseS with ⟨hvΩ, _⟩ | ⟨uS, hlabU, hnotU, w0, hw0Ω, hpath⟩
    · have hv_lt : vS < D.nCap := by
        have h1 : vS < D.J.n := hD.2.1.2.2 _ hvΩ
        unfold LiftInputData.nCap; wr_omega
      have h1 := (honW_iff vS hv_lt).mpr honS
      have h2 := hΩ_not_onW vS hvΩ
      exact (h1 h2).elim
    · have hu_vis : visV.getD uS 0 ≠ 0 := by
        have hw0_vis : visV.getD w0 0 ≠ 0 := hΩ_vis w0 hw0Ω
        clear hΩ_vis hnotU hlabU hceS hlabS honS
        induction hpath with
        | refl => exact hw0_vis
        | @tail a b _ hstep ih =>
          obtain ⟨hna, hnb, z, hce, hla, hlb⟩ := hstep
          have ha_lt : a < D.nCap := hR.2.2.1 a ⟨z, hla⟩
          have hb_lt : b < D.nCap := hR.2.2.1 b ⟨R_cap.map.t0 z, hlb⟩
          have ha_mem : a ∈ qV.take tail := (hInv.2.2.2.2.2.1 a ha_lt).mp ih
          obtain ⟨i, hi, hget_i⟩ := List.mem_iff_getElem.mp ha_mem
          have hi_tail : i < tail := by rw [List.length_take] at hi; wr_omega
          have hqi : qV.getD i 0 = a := by
            rw [List.getD_eq_getElem qV 0 (by have := hInv.2.1; have := hInv.2.2.2.1; wr_omega)]
            rwa [List.getElem_take] at hget_i
          have hlz : (rendLab R_cap).getD z.1 0 - 1 = a := by
            rw [rendLab_getD, hla]; exact Nat.add_sub_cancel a 1
          have hlt0z : (rendLab R_cap).getD ((rendT0 R_cap).getD z.1 0) 0 - 1 = b := by
            rw [rendT0_getD, rendLab_getD, hlb]; exact Nat.add_sub_cancel b 1
          have hnb' : onW.getD b 0 = 0 := by
            by_contra hne; exact hnb ((honW_iff b hb_lt).mp hne)
          have hstep_done := (hInv.2.2.2.2.2.2.2.2 i hi_tail z.1 z.2 ((hCE_iff z).mpr hce) (by rw [hlz, hqi])).2
          rw [hlt0z] at hstep_done
          exact hstep_done hnb'
      have hu_lt : uS < D.nCap := hR.2.2.1 uS ⟨R_cap.map.t0 zS, hlabU⟩
      have hu_mem : uS ∈ qV.take tail := (hInv.2.2.2.2.2.1 uS hu_lt).mp hu_vis
      obtain ⟨i, hi, hget_i⟩ := List.mem_iff_getElem.mp hu_mem
      have hi_tail : i < tail := by rw [List.length_take] at hi; wr_omega
      have hqi : qV.getD i 0 = uS := by
        rw [List.getD_eq_getElem qV 0 (by have := hInv.2.1; have := hInv.2.2.2.1; wr_omega)]
        rwa [List.getElem_take] at hget_i
      have ht0_ce : D.isCompEdge R_cap (R_cap.map.t0 zS) := by
        have hsurv : D.isSurvFlag R_cap (R_cap.map.t0 zS) := by
          unfold LiftInputData.isSurvFlag
          rcases hceS.1 with ⟨h, w, hsf, hse⟩ | ⟨hne, h1, h2, h3, h4⟩
          · exact Or.inl ⟨h, w, hsf, hse.trans (R_cap.map.sameEdge_t0 zS)⟩
          · rw [hR.1.1.t0_t0]; exact Or.inr ⟨hne.symm, h2, h1, h4, h3⟩
        exact ⟨hsurv, hceS.2.2, by rw [hR.1.1.t0_t0]; exact hceS.2.1⟩
      have hl_t0 : (rendLab R_cap).getD (R_cap.map.t0 zS).1 0 - 1 = uS := by
        rw [rendLab_getD, hlabU]; exact Nat.add_sub_cancel uS 1
      have hl_zS : (rendLab R_cap).getD ((rendT0 R_cap).getD (R_cap.map.t0 zS).1 0) 0 - 1 = vS := by
        rw [rendT0_getD, hR.1.1.t0_t0, rendLab_getD, hlabS]; exact Nat.add_sub_cancel vS 1
      have hv_lt : vS < D.nCap := hR.2.2.1 vS ⟨zS, hlabS⟩
      have honS' : onW.getD vS 0 ≠ 0 := (honW_iff vS hv_lt).mpr honS
      have hstep_done := (hInv.2.2.2.2.2.2.2.2 i hi_tail (R_cap.map.t0 zS).1 (R_cap.map.t0 zS).2
        ((hCE_iff _).mpr ht0_ce) (by rw [hl_t0, hqi])).1
      rw [hl_zS] at hstep_done
      exact hstep_done honS'
  obtain ⟨hz_lt, hz_ce, hz_lab, hv_lt, hv_onW, hu_in_q⟩ := hInv.2.2.2.2.2.2.2.1 hfound_ne
  refine ⟨hfound_ne, hz_lt, hv_lt, (hCE_iff ⟨out.getD 1 0, hz_lt⟩).mp hz_ce, ?_, (honW_iff _ hv_lt).mp hv_onW, Or.inr ?_⟩
  · have h1 := (hDMp.2 ⟨out.getD 1 0, hz_lt⟩).1
    have h2 := (hDMp.2 ⟨out.getD 1 0, hz_lt⟩).2.1
    have hfl : LiftInputData.flagLab R_cap ⟨out.getD 1 0, hz_lt⟩ = out.getD 0 0 := by rw [h2] at hz_lab; wr_omega
    rwa [hfl] at h1
  · wr_set u := (rendLab R_cap).getD ((rendT0 R_cap).getD (out.getD 1 0) 0) 0 - 1
    obtain ⟨hu_lt, hu_notW, w0, hw0Ω, hrt⟩ := hInv.2.2.2.2.2.2.1 u hu_in_q
    refine ⟨u, ?_, fun h => (honW_iff u hu_lt).mpr h hu_notW, w0, hw0Ω, ?_⟩
    · have ht0 := rendT0_getD R_cap ⟨out.getD 1 0, hz_lt⟩
      have h1 := (hDMp.2 (R_cap.map.t0 ⟨out.getD 1 0, hz_lt⟩)).1
      have h2 := (hDMp.2 (R_cap.map.t0 ⟨out.getD 1 0, hz_lt⟩)).2.1
      have hfl : LiftInputData.flagLab R_cap (R_cap.map.t0 ⟨out.getD 1 0, hz_lt⟩) = u := by
        dsimp only [u]; rw [ht0, h2]; exact (Nat.add_sub_cancel _ 1).symm
      rwa [hfl] at h1
    · unfold LiftInputData.CompPathAvoidOnW
      clear hu_in_q hu_notW hw0Ω hz_ce hz_lab hv_onW hu_lt
      generalize u = u0 at hrt ⊢
      induction hrt with
      | refl => exact .refl
      | @tail a b _ hstep ih =>
        obtain ⟨ha_lt, hb_lt, ha0, hb0, z, hzF, hce, hla, hlb⟩ := hstep
        refine ih.tail ⟨fun h => (honW_iff a ha_lt).mpr h ha0, fun h => (honW_iff b hb_lt).mpr h hb0,
          ⟨z, hzF⟩, (hCE_iff ⟨z, hzF⟩).mp hce, ?_, ?_⟩
        · have h1 := (hDMp.2 ⟨z, hzF⟩).1; have h2 := (hDMp.2 ⟨z, hzF⟩).2.1
          have : LiftInputData.flagLab R_cap ⟨z, hzF⟩ = a := by rw [h2] at hla; wr_omega
          rwa [this] at h1
        · have ht0 := rendT0_getD R_cap ⟨z, hzF⟩
          have h1 := (hDMp.2 (R_cap.map.t0 ⟨z, hzF⟩)).1; have h2 := (hDMp.2 (R_cap.map.t0 ⟨z, hzF⟩)).2.1
          have : LiftInputData.flagLab R_cap (R_cap.map.t0 ⟨z, hzF⟩) = b := by rw [ht0, h2] at hlb; wr_omega
          rwa [this] at h1

theorem phase3_rot_and_erase_valid (D : LiftInputData) (hD : D.IsValid)
    {B_cap : Finset ℕ} {R_cap : Rendition}
    (hBG : DiskBagGuarantees D.S_cap_algo B_cap)
    (hR : R_cap.IsRendition D.S_cap_algo)
    (hDCS : DiskCellStructure D.S_cap_algo B_cap R_cap)
    (hDM : IsDiskMap D.S_cap_algo B_cap R_cap)
    (f_in : Fin R_cap.map.F) (hf_in : R_cap.map.lab f_in = some D.J.n)
    (isCompE t1Comp inR : List ℕ)
    (hCE_iff : ∀ z : Fin R_cap.map.F, isCompE.getD z.1 0 ≠ 0 ↔ D.isCompEdge R_cap z)
    (hCE_t0 : ∀ z : Fin R_cap.map.F, isCompE.getD (R_cap.map.t0 z).1 0 ≠ 0 ↔ isCompE.getD z.1 0 ≠ 0)
    (hCE_t2 : ∀ z : Fin R_cap.map.F, isCompE.getD (R_cap.map.t2 z).1 0 ≠ 0 ↔ isCompE.getD z.1 0 ≠ 0)
    (ht1C_eq : ∀ z : Fin R_cap.map.F, isCompE.getD z.1 0 ≠ 0 →
      t1Comp.getD z.1 0 = (LiftInputData.t1CompLoop R_cap.map.toMap
        (fun x => decide (isCompE.getD x.1 0 ≠ 0)) R_cap.map.F (R_cap.map.t1 z)).1)
    (ht1C_ce : ∀ z : Fin R_cap.map.F, isCompE.getD z.1 0 ≠ 0 →
      isCompE.getD (t1Comp.getD (R_cap.map.t2 z).1 0) 0 ≠ 0)
    (hinR_iff : ∀ z : Fin R_cap.map.F, inR.getD z.1 0 ≠ 0 ↔ D.ReachIn R_cap f_in z)
    (v0 : ℕ) (z_in : Fin R_cap.map.F) (hStart : D.IsBfsStart R_cap f_in v0 z_in) :
    let F := R_cap.map.F
    let a := rotToReachInList (rendT2 R_cap) t1Comp inR F z_in.1
    let res := stackLoopEraseList (rendT0 R_cap) (rendLab R_cap) t1Comp v0 F a []
    a < F ∧
    ∃ (C_D : List (Fin F)) (D_algo : List ℕ),
      res.map Prod.fst = C_D.map Fin.val ∧
      res.map Prod.snd = D_algo ∧
      res.length = C_D.length ∧
      D_algo.length = C_D.length ∧
      0 < C_D.length ∧ C_D.length ≤ F ∧
      D.AlgoCycleValid R_cap f_in C_D D_algo := by
  have hDMp := diskMap_encode_props hR hDM
  let F := R_cap.map.F
  let keep : Fin F → Bool := fun x => decide (isCompE.getD x.1 0 ≠ 0)
  let inRBool : Fin F → Bool := fun x => decide (inR.getD x.1 0 ≠ 0)
  let t1C : Fin F → Fin F := fun z => LiftInputData.t1CompLoop R_cap.map.toMap keep F (R_cap.map.t1 z)
  have hkeep_iff : ∀ z, keep z = true ↔ D.isCompEdge R_cap z := fun z => by
    dsimp only [keep]; rw [decide_eq_true_eq, hCE_iff z]
  have hinR_b_iff : ∀ z, inRBool z = true ↔ D.ReachIn R_cap f_in z := fun z => by
    dsimp only [inRBool]; rw [decide_eq_true_eq, hinR_iff z]
  have ht1C_ce_any : ∀ z : Fin F, isCompE.getD z.1 0 ≠ 0 → isCompE.getD (t1C z).1 0 ≠ 0 := by
    intro z hkz
    have h1 := ht1C_ce (R_cap.map.t2 z) ((hCE_t2 z).mpr hkz)
    rw [hR.1.1.t2_t2] at h1
    rwa [ht1C_eq z hkz] at h1
  have hrot_aux : ∀ (fuel : ℕ) (z : Fin F), isCompE.getD z.1 0 ≠ 0 →
      rotToReachInList (rendT2 R_cap) t1Comp inR fuel z.1 =
        (LiftInputData.rotToReachInLoop R_cap.map.toMap t1C inRBool fuel z).1 ∧
      isCompE.getD (LiftInputData.rotToReachInLoop R_cap.map.toMap t1C inRBool fuel z).1 0 ≠ 0 := by
    intro fuel; induction fuel with
    | zero =>
      intro z hkz
      unfold rotToReachInList LiftInputData.rotToReachInLoop
      rw [rendT2_getD]; exact ⟨rfl, (hCE_t2 z).mpr hkz⟩
    | succ fuel ih =>
      intro z hkz
      unfold rotToReachInList LiftInputData.rotToReachInLoop
      rw [rendT2_getD]
      by_cases hr : inR.getD (R_cap.map.t2 z).1 0 ≠ 0
      · have hrb : inRBool (R_cap.map.t2 z) = true := by dsimp only [inRBool]; exact decide_eq_true hr
        rw [ite_eq_left hr, hrb]; exact ⟨rfl, (hCE_t2 z).mpr hkz⟩
      · have hrb : inRBool (R_cap.map.t2 z) = false := by dsimp only [inRBool]; exact decide_eq_false hr
        rw [ite_eq_right hr, hrb, ht1C_eq (R_cap.map.t2 z) ((hCE_t2 z).mpr hkz)]
        exact ih (t1C (R_cap.map.t2 z)) (ht1C_ce_any _ ((hCE_t2 z).mpr hkz))
  have hz_ce : isCompE.getD z_in.1 0 ≠ 0 := (hCE_iff z_in).mpr hStart.1
  let aFin := LiftInputData.rotToReachInLoop R_cap.map.toMap t1C inRBool F z_in
  obtain ⟨ha_eq, ha_ce⟩ := hrot_aux F z_in hz_ce
  have hstk_aux : ∀ (fuel : ℕ) (cur : Fin F) (stk : List (Fin F × ℕ)),
      isCompE.getD cur.1 0 ≠ 0 →
      stackLoopEraseList (rendT0 R_cap) (rendLab R_cap) t1Comp v0 fuel cur.1
          (stk.map fun p : Fin F × ℕ => (p.1.1, p.2)) =
        (LiftInputData.stackLoopEraseAux F (fun z => t1C (R_cap.map.t0 z))
          (LiftInputData.flagLab R_cap) v0 fuel cur stk).map fun p : Fin F × ℕ => (p.1.1, p.2) := by
    intro fuel; induction fuel with
    | zero => intro _ _ _; rfl
    | succ fuel ih =>
      intro cur stk hcur_ce
      unfold stackLoopEraseList LiftInputData.stackLoopEraseAux
      have hlab_cur : (rendLab R_cap).getD cur.1 0 - 1 = LiftInputData.flagLab R_cap cur := by
        rw [(hDMp.2 cur).2.1]; exact Nat.add_sub_cancel _ 1
      have hfind : (stk.map fun p : Fin F × ℕ => (p.1.1, p.2)).findIdx?
            (fun p => p.2 == LiftInputData.flagLab R_cap cur) =
          stk.findIdx? (fun p => p.2 == LiftInputData.flagLab R_cap cur) := by
        clear ih
        induction stk with
        | nil => rfl
        | cons x xs ixs =>
          simp only [List.map_cons, List.findIdx?_cons]
          cases (x.2 == LiftInputData.flagLab R_cap cur) <;> simp [ixs]
      have hnxt_eq : t1Comp.getD ((rendT0 R_cap).getD cur.1 0) 0 = (t1C (R_cap.map.t0 cur)).1 := by
        rw [rendT0_getD, ht1C_eq (R_cap.map.t0 cur) ((hCE_t0 cur).mpr hcur_ce)]
      have hnxt_ce : isCompE.getD (t1C (R_cap.map.t0 cur)).1 0 ≠ 0 :=
        ht1C_ce_any _ ((hCE_t0 cur).mpr hcur_ce)
      have hlab_nxt : (rendLab R_cap).getD (t1C (R_cap.map.t0 cur)).1 0 - 1 =
          LiftInputData.flagLab R_cap (t1C (R_cap.map.t0 cur)) := by
        rw [(hDMp.2 _).2.1]; exact Nat.add_sub_cancel _ 1
      dsimp only
      rw [hlab_cur, hfind, hnxt_eq, hlab_nxt]
      cases hfd : stk.findIdx? (fun p : Fin F × ℕ => p.2 == LiftInputData.flagLab R_cap cur) with
      | none =>
        dsimp only
        have hstk'_eq : (stk.map fun p : Fin F × ℕ => (p.1.1, p.2)) ++ [(cur.1, LiftInputData.flagLab R_cap cur)] =
            (stk ++ [(cur, LiftInputData.flagLab R_cap cur)]).map fun p : Fin F × ℕ => (p.1.1, p.2) := by simp
        by_cases hdone : LiftInputData.flagLab R_cap (t1C (R_cap.map.t0 cur)) = v0
        · have hdec : (LiftInputData.flagLab R_cap (t1C (R_cap.map.t0 cur)) == v0) = true := beq_iff_eq.mpr hdone
          rw [ite_eq_left hdone, hdec]; exact hstk'_eq
        · have hdec : (LiftInputData.flagLab R_cap (t1C (R_cap.map.t0 cur)) == v0) = false := beq_false_of_ne hdone
          rw [ite_eq_right hdone, hdec, hstk'_eq]
          exact ih (t1C (R_cap.map.t0 cur)) _ hnxt_ce
      | some idx =>
        dsimp only
        have hstk'_eq : (stk.map fun p : Fin F × ℕ => (p.1.1, p.2)).take idx ++ [(cur.1, LiftInputData.flagLab R_cap cur)] =
            (stk.take idx ++ [(cur, LiftInputData.flagLab R_cap cur)]).map fun p : Fin F × ℕ => (p.1.1, p.2) := by
          simp [List.map_take]
        by_cases hdone : LiftInputData.flagLab R_cap (t1C (R_cap.map.t0 cur)) = v0
        · have hdec : (LiftInputData.flagLab R_cap (t1C (R_cap.map.t0 cur)) == v0) = true := beq_iff_eq.mpr hdone
          rw [ite_eq_left hdone, hdec]; exact hstk'_eq
        · have hdec : (LiftInputData.flagLab R_cap (t1C (R_cap.map.t0 cur)) == v0) = false := beq_false_of_ne hdone
          rw [ite_eq_right hdone, hdec, hstk'_eq]
          exact ih (t1C (R_cap.map.t0 cur)) _ hnxt_ce
  have hACV := (D.algoCycle_correct hD hBG hR hDCS hDM f_in hf_in keep hkeep_iff inRBool hinR_b_iff).2
    v0 z_in hStart
  wr_set resFin := LiftInputData.stackLoopEraseAux F (fun z => t1C (R_cap.map.t0 z))
    (LiftInputData.flagLab R_cap) v0 F aFin []
  have hres_eq : stackLoopEraseList (rendT0 R_cap) (rendLab R_cap) t1Comp v0 F
      (rotToReachInList (rendT2 R_cap) t1Comp inR F z_in.1) [] =
      resFin.map fun p : Fin F × ℕ => (p.1.1, p.2) := by
    rw [ha_eq]
    simpa using hstk_aux F aFin [] ha_ce
  have hres_le : resFin.length ≤ F := by
    have haux_le : ∀ (fuel : ℕ) (cur : Fin F) (stk : List (Fin F × ℕ)),
        (LiftInputData.stackLoopEraseAux F (fun z => t1C (R_cap.map.t0 z))
          (LiftInputData.flagLab R_cap) v0 fuel cur stk).length ≤ stk.length + fuel := by
      intro fuel; induction fuel with
      | zero => intro _ _; simp [LiftInputData.stackLoopEraseAux]
      | succ fuel ih =>
        intro cur stk
        unfold LiftInputData.stackLoopEraseAux; dsimp only
        let stk' : List (Fin F × ℕ) :=
          match stk.findIdx? (fun p : Fin F × ℕ => p.2 == LiftInputData.flagLab R_cap cur) with
          | some idx => stk.take idx ++ [(cur, LiftInputData.flagLab R_cap cur)]
          | none => stk ++ [(cur, LiftInputData.flagLab R_cap cur)]
        have hlen' : stk'.length ≤ stk.length + 1 := by
          dsimp only [stk']
          cases stk.findIdx? _ with
          | none => simp
          | some idx => simp only [List.length_append, List.length_take, List.length_singleton]; wr_omega
        change (if (LiftInputData.flagLab R_cap (t1C (R_cap.map.t0 cur)) == v0) = true then stk'
          else LiftInputData.stackLoopEraseAux F (fun z => t1C (R_cap.map.t0 z))
            (LiftInputData.flagLab R_cap) v0 fuel (t1C (R_cap.map.t0 cur)) stk').length ≤ stk.length + (fuel + 1)
        split_ifs
        · wr_omega
        · have h1 := ih (t1C (R_cap.map.t0 cur)) stk'; wr_omega
    simpa using haux_le F aFin []
  dsimp only
  refine ⟨by rw [ha_eq]; exact aFin.2, resFin.map Prod.fst, resFin.map Prod.snd, ?_, ?_, ?_, ?_, ?_, ?_, hACV⟩
  · rw [hres_eq, List.map_map, List.map_map]; rfl
  · rw [hres_eq, List.map_map]; rfl
  · rw [hres_eq, List.length_map, List.length_map]
  · simp
  · exact lt_of_lt_of_le (by decide : 0 < 2) hACV.hCD_len
  · rw [List.length_map]; exact hres_le

/-! ## Section 6: Phase 4 pure bridge -/

theorem phase4_cdT1_onCD_spec {S : Society} {R_cap : Rendition}
    (hR : R_cap.IsRendition S)
    (C_D : List (Fin R_cap.map.F)) (hCyc : R_cap.map.toMap.IsCycle C_D)
    (hLen : 0 < C_D.length) :
    let F := R_cap.map.F
    let cd := C_D.map Fin.val
    let cdT1 := cdT1PatchPrefix (rendT0 R_cap) cd (rendT1 R_cap) cd.length
    let onCD := onCDMarkPrefix (rendT0 R_cap) (rendT2 R_cap) cd (List.replicate F 0) cd.length
    cdT1.length = F ∧ onCD.length = F ∧
    (∀ z : Fin F, cdT1.getD z.1 0 = (LiftInputData.cdT1Aux R_cap.map.toMap C_D z).1) ∧
    (∀ z : Fin F, onCD.getD z.1 0 ≠ 0 ↔ R_cap.map.toMap.OnCycle C_D z) := by
  have hM := hR.1.1
  dsimp only
  let F := R_cap.map.F
  wr_set cd := C_D.map Fin.val
  wr_set cdT1 := cdT1PatchPrefix (rendT0 R_cap) cd (rendT1 R_cap) cd.length
  wr_set onCD := onCDMarkPrefix (rendT0 R_cap) (rendT2 R_cap) cd (List.replicate F 0) cd.length
  have hcd_len : cd.length = C_D.length := List.length_map _
  have hcd_get : ∀ i (hi : i < C_D.length), cd.getD i 0 = (C_D[i]'hi).1 := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]; simp [cd]
  have hcdT1_len : cdT1.length = F := by rw [cdT1PatchPrefix_length, rendT1_length]
  have honCD_len : onCD.length = F := by rw [onCDMarkPrefix_length, List.length_replicate]
  have hne_se : ∀ i j (hi : i < C_D.length) (hj : j < C_D.length), i ≠ j →
      ¬ R_cap.map.SameEdge (C_D[i]'hi) (C_D[j]'hj) :=
    fun i j hi hj hij => hCyc.2.2.1 ⟨i, hi⟩ ⟨j, hj⟩ (fun h => hij (congrArg Fin.val h))
  have hdisj : ∀ i j (hi : i < C_D.length) (hj : j < C_D.length),
      R_cap.map.t0 (C_D[i]'hi) ≠ C_D[j]'hj := by
    intro i j hi hj hEq
    by_cases hij : i = j
    · subst hij; exact hM.t0_ne _ hEq
    · exact hne_se i j hi hj hij ((R_cap.map.sameEdge_t0 _).trans (hEq ▸ R_cap.map.sameEdge_refl _))
  have hinj_c : ∀ i j (hi : i < C_D.length) (hj : j < C_D.length),
      C_D[i]'hi = C_D[j]'hj → i = j := by
    intro i j hi hj hEq
    by_contra hij
    exact hne_se i j hi hj hij (hEq ▸ R_cap.map.sameEdge_refl _)
  have hinj_t0 : ∀ i j (hi : i < C_D.length) (hj : j < C_D.length),
      R_cap.map.t0 (C_D[i]'hi) = R_cap.map.t0 (C_D[j]'hj) → i = j := by
    intro i j hi hj hEq
    apply hinj_c i j hi hj
    have := congrArg R_cap.map.t0 hEq; simpa [hM.t0_t0] using this
  have hpatch_k : ∀ k (hk : k ≤ C_D.length) (z : Fin F),
      (cdT1PatchPrefix (rendT0 R_cap) cd (rendT1 R_cap) k).getD z.1 0 =
        if h1 : ∃ i, ∃ hi : i < k, R_cap.map.t0 (C_D[i]'(by wr_omega)) = z then
          (C_D[(h1.choose + 1) % C_D.length]'(Nat.mod_lt _ hLen)).1
        else if h2 : ∃ i, ∃ hi : i < k, C_D[(i + 1) % C_D.length]'(Nat.mod_lt _ hLen) = z then
          (R_cap.map.t0 (C_D[h2.choose]'(by have := h2.choose_spec.choose; wr_omega))).1
        else (R_cap.map.t1 z).1 := by
    intro k; induction k with
    | zero =>
      intro _ z
      have h0 : ¬ ∃ i, ∃ _ : i < 0, R_cap.map.t0 (C_D[i]'(by wr_omega)) = z := by rintro ⟨_, hi, _⟩; wr_omega
      have h1 : ¬ ∃ i, ∃ _ : i < 0, C_D[(i + 1) % C_D.length]'(Nat.mod_lt _ hLen) = z := by rintro ⟨_, hi, _⟩; wr_omega
      rw [dite_eq_right h0, dite_eq_right h1]
      exact rendT1_getD R_cap z
    | succ k ih =>
      intro hk z
      have hlen_k : (cdT1PatchPrefix (rendT0 R_cap) cd (rendT1 R_cap) k).length = F := by
        rw [cdT1PatchPrefix_length, rendT1_length]
      have hck : cd.getD k 0 = (C_D[k]'(by wr_omega)).1 := hcd_get k (by wr_omega)
      have ht0k : (rendT0 R_cap).getD (cd.getD k 0) 0 = (R_cap.map.t0 (C_D[k]'(by wr_omega))).1 := by
        rw [hck, rendT0_getD]
      have hnxt_eq : (if k + 1 = cd.length then 0 else k + 1) = (k + 1) % C_D.length := by
        rw [hcd_len]; split_ifs with h
        · rw [h, Nat.mod_self]
        · exact (Nat.mod_eq_of_lt (by wr_omega)).symm
      have hcnxt : cd.getD (if k + 1 = cd.length then 0 else k + 1) 0 =
          (C_D[(k + 1) % C_D.length]'(Nat.mod_lt _ hLen)).1 := by
        rw [hnxt_eq]; exact hcd_get _ (Nat.mod_lt _ hLen)
      unfold cdT1PatchPrefix; dsimp only
      rw [ht0k, hcnxt]
      rw [List.getD_eq_getElem _ _ (by simp [hlen_k, z.2]), List.getElem_set, List.getElem_set]
      by_cases hz_nxt : (C_D[(k + 1) % C_D.length]'(Nat.mod_lt _ hLen)).1 = z.1
      · have hz_nxt' : C_D[(k + 1) % C_D.length]'(Nat.mod_lt _ hLen) = z := Fin.ext hz_nxt
        rw [ite_eq_left hz_nxt]
        have hnot1 : ¬ ∃ i, ∃ hi : i < k + 1, R_cap.map.t0 (C_D[i]'(by wr_omega)) = z := by
          rintro ⟨i, hi, hEq⟩; exact hdisj i ((k + 1) % C_D.length) (by wr_omega) (Nat.mod_lt _ hLen) (hEq.trans hz_nxt'.symm)
        have h2 : ∃ i, ∃ hi : i < k + 1, C_D[(i + 1) % C_D.length]'(Nat.mod_lt _ hLen) = z :=
          ⟨k, Nat.lt_succ_self k, hz_nxt'⟩
        rw [dite_eq_right hnot1, dite_eq_left h2]
        have hch_eq : h2.choose = k := by
          have hidx := hinj_c ((h2.choose + 1) % C_D.length) ((k + 1) % C_D.length)
            (Nat.mod_lt _ hLen) (Nat.mod_lt _ hLen) (h2.choose_spec.choose_spec.trans hz_nxt'.symm)
          have hc_lt : h2.choose < k + 1 := h2.choose_spec.choose
          by_cases h1 : h2.choose + 1 = C_D.length <;> by_cases hk1 : k + 1 = C_D.length
          · wr_omega
          · have hm1 : (h2.choose + 1) % C_D.length = 0 := by rw [h1, Nat.mod_self]
            have hm2 : (k + 1) % C_D.length = k + 1 := Nat.mod_eq_of_lt (by wr_omega)
            rw [hm1, hm2] at hidx; wr_omega
          · have hm1 : (h2.choose + 1) % C_D.length = h2.choose + 1 := Nat.mod_eq_of_lt (by wr_omega)
            have hm2 : (k + 1) % C_D.length = 0 := by rw [hk1, Nat.mod_self]
            rw [hm1, hm2] at hidx; wr_omega
          · have hm1 : (h2.choose + 1) % C_D.length = h2.choose + 1 := Nat.mod_eq_of_lt (by wr_omega)
            have hm2 : (k + 1) % C_D.length = k + 1 := Nat.mod_eq_of_lt (by wr_omega)
            rw [hm1, hm2] at hidx; wr_omega
        simp only [hch_eq]
      · rw [ite_eq_right hz_nxt]
        by_cases hz_t0 : (R_cap.map.t0 (C_D[k]'(by wr_omega))).1 = z.1
        · have hz_t0' : R_cap.map.t0 (C_D[k]'(by wr_omega)) = z := Fin.ext hz_t0
          rw [ite_eq_left hz_t0]
          have h1 : ∃ i, ∃ hi : i < k + 1, R_cap.map.t0 (C_D[i]'(by wr_omega)) = z :=
            ⟨k, Nat.lt_succ_self k, hz_t0'⟩
          rw [dite_eq_left h1]
          have hch_eq : h1.choose = k :=
            hinj_t0 h1.choose k (by have := h1.choose_spec.choose; wr_omega) (by wr_omega)
              (h1.choose_spec.choose_spec.trans hz_t0'.symm)
          simp only [hch_eq]
        · rw [ite_eq_right hz_t0, ← List.getD_eq_getElem _ _ (by wr_omega), ih (by wr_omega) z]
          have h1_iff : (∃ i, ∃ hi : i < k, R_cap.map.t0 (C_D[i]'(by wr_omega)) = z) ↔
              (∃ i, ∃ hi : i < k + 1, R_cap.map.t0 (C_D[i]'(by wr_omega)) = z) := by
            constructor
            · rintro ⟨i, hi, hE⟩; exact ⟨i, by wr_omega, hE⟩
            · rintro ⟨i, hi, hE⟩
              by_cases hik : i = k
              · subst hik; exact (hz_t0 (congrArg Fin.val hE)).elim
              · exact ⟨i, by wr_omega, hE⟩
          have h2_iff : (∃ i, ∃ hi : i < k, C_D[(i + 1) % C_D.length]'(Nat.mod_lt _ hLen) = z) ↔
              (∃ i, ∃ hi : i < k + 1, C_D[(i + 1) % C_D.length]'(Nat.mod_lt _ hLen) = z) := by
            constructor
            · rintro ⟨i, hi, hE⟩; exact ⟨i, by wr_omega, hE⟩
            · rintro ⟨i, hi, hE⟩
              by_cases hik : i = k
              · subst hik; exact (hz_nxt (congrArg Fin.val hE)).elim
              · exact ⟨i, by wr_omega, hE⟩
          by_cases ha : ∃ i, ∃ hi : i < k, R_cap.map.t0 (C_D[i]'(by wr_omega)) = z
          · have ha' := h1_iff.mp ha
            rw [dite_eq_left ha, dite_eq_left ha']
            have hch : ha.choose = ha'.choose :=
              hinj_t0 ha.choose ha'.choose (by have := ha.choose_spec.choose; wr_omega)
                (by have := ha'.choose_spec.choose; wr_omega)
                (ha.choose_spec.choose_spec.trans ha'.choose_spec.choose_spec.symm)
            simp only [hch]
          · rw [dite_eq_right ha, dite_eq_right (mt h1_iff.mpr ha)]
            by_cases hb : ∃ i, ∃ hi : i < k, C_D[(i + 1) % C_D.length]'(Nat.mod_lt _ hLen) = z
            · have hb' := h2_iff.mp hb
              rw [dite_eq_left hb, dite_eq_left hb']
              have hch : hb.choose = hb'.choose := by
                have hidx := hinj_c ((hb.choose + 1) % C_D.length) ((hb'.choose + 1) % C_D.length)
                  (Nat.mod_lt _ hLen) (Nat.mod_lt _ hLen)
                  (hb.choose_spec.choose_spec.trans hb'.choose_spec.choose_spec.symm)
                have hlt1 : hb.choose < k := hb.choose_spec.choose
                have hlt2 : hb'.choose < k + 1 := hb'.choose_spec.choose
                rw [Nat.mod_eq_of_lt (by wr_omega)] at hidx
                by_cases hwrap : hb'.choose + 1 = C_D.length
                · rw [hwrap, Nat.mod_self] at hidx; wr_omega
                · rw [Nat.mod_eq_of_lt (by wr_omega)] at hidx; wr_omega
              simp only [hch]
            · rw [dite_eq_right hb, dite_eq_right (mt h2_iff.mpr hb)]
  refine ⟨hcdT1_len, honCD_len, fun z => ?_, fun z => ?_⟩
  · dsimp only [cdT1]
    rw [hcd_len, hpatch_k C_D.length (le_refl _) z]
    unfold LiftInputData.cdT1Aux
    rw [dite_eq_left hLen]
    cases hf1 : C_D.findIdx? (fun c => decide (R_cap.map.t0 c = z)) with
    | some i =>
      obtain ⟨hi, hEq_b, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hf1
      have hEq : R_cap.map.t0 (C_D[i]'hi) = z := of_decide_eq_true hEq_b
      have h1 : ∃ i, ∃ hi : i < C_D.length, R_cap.map.t0 (C_D[i]'hi) = z := ⟨i, hi, hEq⟩
      rw [dite_eq_left h1]
      have hch : h1.choose = i := hinj_t0 h1.choose i h1.choose_spec.choose hi
        (h1.choose_spec.choose_spec.trans hEq.symm)
      simp only [hch]
    | none =>
      have hnot1 : ¬ ∃ i, ∃ hi : i < C_D.length, R_cap.map.t0 (C_D[i]'hi) = z := by
        rintro ⟨i, hi, hEq⟩
        have hfalse := List.findIdx?_eq_none_iff.mp hf1 (C_D[i]'hi) (List.getElem_mem hi)
        simp [hEq] at hfalse
      rw [dite_eq_right hnot1]
      cases hf2 : C_D.findIdx? (fun c => decide (c = z)) with
      | some j =>
        obtain ⟨hj, hEq_b, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hf2
        have hEq : C_D[j]'hj = z := of_decide_eq_true hEq_b
        let prev := (j + C_D.length - 1) % C_D.length
        have hprev_lt : prev < C_D.length := Nat.mod_lt _ hLen
        have hprev_nxt : (prev + 1) % C_D.length = j := by
          dsimp only [prev]
          by_cases hj0 : j = 0
          · subst hj0
            have hlt1 : 0 + C_D.length - 1 < C_D.length := by wr_omega
            rw [Nat.mod_eq_of_lt hlt1, show 0 + C_D.length - 1 + 1 = C_D.length by wr_omega, Nat.mod_self]
          · have hlt1 : j - 1 < C_D.length := by wr_omega
            have hm : (j + C_D.length - 1) % C_D.length = j - 1 := by
              rw [show j + C_D.length - 1 = (j - 1) + C_D.length by wr_omega, Nat.add_mod_right]
              exact Nat.mod_eq_of_lt hlt1
            rw [hm, Nat.sub_add_cancel (by wr_omega), Nat.mod_eq_of_lt hj]
        have h2 : ∃ i, ∃ hi : i < C_D.length, C_D[(i + 1) % C_D.length]'(Nat.mod_lt _ hLen) = z :=
          ⟨prev, hprev_lt, by simpa only [hprev_nxt] using hEq⟩
        rw [dite_eq_left h2]
        have hch : h2.choose = (j + C_D.length - 1) % C_D.length := by
          have hidx := hinj_c ((h2.choose + 1) % C_D.length) j (Nat.mod_lt _ hLen) hj
            (h2.choose_spec.choose_spec.trans hEq.symm)
          have hlt := h2.choose_spec.choose
          by_cases hj0 : j = 0
          · subst hj0
            by_cases hwrap : h2.choose + 1 = C_D.length
            · have hlt1 : 0 + C_D.length - 1 < C_D.length := by wr_omega
              rw [Nat.mod_eq_of_lt hlt1]; wr_omega
            · have hm : (h2.choose + 1) % C_D.length = h2.choose + 1 := Nat.mod_eq_of_lt (by wr_omega)
              rw [hm] at hidx; wr_omega
          · by_cases hwrap : h2.choose + 1 = C_D.length
            · have hm : (h2.choose + 1) % C_D.length = 0 := by rw [hwrap, Nat.mod_self]
              rw [hm] at hidx; wr_omega
            · have hm1 : (h2.choose + 1) % C_D.length = h2.choose + 1 := Nat.mod_eq_of_lt (by wr_omega)
              have hlt1 : j - 1 < C_D.length := by wr_omega
              have hm2 : (j + C_D.length - 1) % C_D.length = j - 1 := by
                rw [show j + C_D.length - 1 = (j - 1) + C_D.length by wr_omega, Nat.add_mod_right]
                exact Nat.mod_eq_of_lt hlt1
              rw [hm1] at hidx; rw [hm2]; wr_omega
        simp only [hch]
      | none =>
        have hnot2 : ¬ ∃ i, ∃ hi : i < C_D.length, C_D[(i + 1) % C_D.length]'(Nat.mod_lt _ hLen) = z := by
          rintro ⟨i, _, hEq⟩
          have hfalse := List.findIdx?_eq_none_iff.mp hf2 (C_D[(i + 1) % C_D.length]'(Nat.mod_lt _ hLen))
            (List.getElem_mem (Nat.mod_lt (i + 1) hLen))
          simp [hEq] at hfalse
        rw [dite_eq_right hnot2]
  · have hB_on : ∀ i < cd.length, cd.getD i 0 < (List.replicate F 0).length ∧
        (rendT0 R_cap).getD (cd.getD i 0) 0 < (List.replicate F 0).length ∧
        (rendT2 R_cap).getD (cd.getD i 0) 0 < (List.replicate F 0).length ∧
        (rendT0 R_cap).getD ((rendT2 R_cap).getD (cd.getD i 0) 0) 0 < (List.replicate F 0).length := by
      intro i hi
      rw [hcd_get i (by wr_omega), rendT0_getD, rendT2_getD, rendT0_getD, List.length_replicate]
      exact ⟨(C_D[i]'(by wr_omega)).2, (R_cap.map.t0 _).2, (R_cap.map.t2 _).2, (R_cap.map.t0 _).2⟩
    rw [onCDMarkPrefix_getD_ne_zero _ _ _ _ _ hB_on (by simp; exact z.2)]
    have h0 : (List.replicate F 0).getD z.1 0 = 0 := by
      rw [List.getD_eq_getElem _ _ (by simp; exact z.2), List.getElem_replicate]
    simp only [h0, ne_eq, not_true_eq_false, false_or]
    unfold Map.OnCycle
    constructor
    · rintro ⟨i, hi, hdis⟩
      have hi' : i < C_D.length := by wr_omega
      rw [hcd_get i hi', rendT0_getD, rendT2_getD, rendT0_getD] at hdis
      refine ⟨C_D[i]'hi', List.getElem_mem hi', (R_cap.map.sameEdge_iff hM).mpr ?_⟩
      rcases hdis with h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
    · rintro ⟨c, hc, hse⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      refine ⟨i, by wr_omega, ?_⟩
      rw [hcd_get i hi, rendT0_getD, rendT2_getD, rendT0_getD]
      rcases (R_cap.map.sameEdge_iff hM).mp hse with h | h | h | h
      · exact Or.inl (congrArg Fin.val h)
      · exact Or.inr (Or.inl (congrArg Fin.val h))
      · exact Or.inr (Or.inr (Or.inl (congrArg Fin.val h)))
      · exact Or.inr (Or.inr (Or.inr (congrArg Fin.val h)))

theorem phase4_bfs4_iff {S : Society} {B : Finset ℕ} {R_cap : Rendition}
    (hR : R_cap.IsRendition S) (hDM : IsDiskMap S B R_cap)
    (C_D : List (Fin R_cap.map.F)) (onCD isSideOut : List ℕ)
    (honCD_iff : ∀ z : Fin R_cap.map.F, onCD.getD z.1 0 ≠ 0 ↔ R_cap.map.toMap.OnCycle C_D z)
    (hso01 : ∀ z < R_cap.map.F, isSideOut.getD z 0 = 0 ∨ isSideOut.getD z 0 = 1)
    (hso_iff : ∀ z < R_cap.map.F, isSideOut.getD z 0 = 1 ↔
      Relation.ReflTransGen (bfs3Step (rendT0 R_cap) (rendT1 R_cap) (rendT2 R_cap) onCD) R_cap.outer z) :
    ∀ z : Fin R_cap.map.F, isSideOut.getD z.1 0 ≠ 0 ↔ LiftInputData.sideOutProp R_cap C_D z := by
  have hM := hR.1.1
  have houter : R_cap.outer < R_cap.map.F := hDM.2.1.choose
  have hon_t2 : ∀ z : Fin R_cap.map.F,
      R_cap.map.toMap.OnCycle C_D (R_cap.map.t2 z) ↔ R_cap.map.toMap.OnCycle C_D z := by
    intro z; unfold Map.OnCycle
    exact ⟨fun ⟨c, hc, hse⟩ => ⟨c, hc, hse.trans (R_cap.map.sameEdge_t2 z).symm⟩,
           fun ⟨c, hc, hse⟩ => ⟨c, hc, hse.trans (R_cap.map.sameEdge_t2 z)⟩⟩
  have hsym : ∀ u v : Fin R_cap.map.F,
      R_cap.map.toMap.faceStepOff (R_cap.map.toMap.OnCycle C_D) u v →
      R_cap.map.toMap.faceStepOff (R_cap.map.toMap.OnCycle C_D) v u := by
    intro u v h
    rcases h with (rfl | rfl) | ⟨rfl, hno⟩
    · exact Or.inl (Or.inl (hM.t0_t0 u).symm)
    · exact Or.inl (Or.inr (hM.t1_t1 u).symm)
    · exact Or.inr ⟨(hM.t2_t2 u).symm, fun h => hno ((hon_t2 u).mp h)⟩
  have hiff : ∀ u v : Fin R_cap.map.F,
      R_cap.map.toMap.faceStepOff (R_cap.map.toMap.OnCycle C_D) u v ↔
      bfs3Step (rendT0 R_cap) (rendT1 R_cap) (rendT2 R_cap) onCD u.1 v.1 := by
    intro u v
    unfold Map.faceStepOff Map.fStep bfs3Step
    rw [rendT0_getD, rendT1_getD, rendT2_getD]
    have h0 : onCD.getD u.1 0 = 0 ↔ ¬ R_cap.map.toMap.OnCycle C_D u := by
      rw [← honCD_iff u]; simp
    rw [h0]; simp only [Fin.ext_iff]; tauto
  intro z
  have hne1 : isSideOut.getD z.1 0 ≠ 0 ↔ isSideOut.getD z.1 0 = 1 := by
    rcases hso01 z.1 z.2 with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  rw [hne1, hso_iff z.1 z.2]
  have hb := bfs3Step_reflTransGen_iff_eqvGen_fin
    (fun u => by rw [rendT0_getD]; exact (R_cap.map.t0 u).2)
    (fun u => by rw [rendT1_getD]; exact (R_cap.map.t1 u).2)
    (fun u => by rw [rendT2_getD]; exact (R_cap.map.t2 u).2)
    hiff hsym ⟨R_cap.outer, houter⟩ z
  rw [hb]
  exact ⟨fun h => ⟨houter, h⟩, fun ⟨_, h⟩ => h⟩

theorem phase4_kept_newFlag_spec {R_cap : Rendition} (isSideOut : List ℕ) :
    let F := R_cap.map.F
    let isSO : Fin F → Bool := fun z => decide (isSideOut.getD z.1 0 ≠ 0)
    let ks := keptOutPrefix (rendT2 R_cap) isSideOut F
    let newFlag := newFlagPrefix (rendT2 R_cap) isSideOut (List.replicate F 0) F
    ks = (LiftInputData.keptOutFlags R_cap.map.toMap isSO).map Fin.val ∧
    ks.length = (LiftInputData.keptOutFlags R_cap.map.toMap isSO).length ∧
    newFlag.length = F ∧
    (∀ z : Fin F, (isSO z || isSO (R_cap.map.t2 z)) = true →
      newFlag.getD z.1 0 = LiftInputData.newFlagOf R_cap.map.toMap isSO z) := by
  dsimp only
  wr_set F := R_cap.map.F
  let isSO : Fin F → Bool := fun z => decide (isSideOut.getD z.1 0 ≠ 0)
  wr_set ks := keptOutPrefix (rendT2 R_cap) isSideOut F
  wr_set newFlag := newFlagPrefix (rendT2 R_cap) isSideOut (List.replicate F 0) F
  have hks_eq : ks = (LiftInputData.keptOutFlags R_cap.map.toMap isSO).map Fin.val := by
    dsimp only [ks, LiftInputData.keptOutFlags]
    rw [keptOutPrefix_eq_filter]
    have hrange : List.range F = (List.finRange F).map Fin.val := by
      apply List.ext_getElem (by simp)
      intro i hi _; simp
    rw [hrange, List.filter_map]
    congr 1
    apply List.filter_congr
    intro z _
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_def, isSO, rendT2_getD, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨hks_eq, by rw [hks_eq, List.length_map], by rw [newFlagPrefix_length, List.length_replicate], fun z hz => ?_⟩
  have hcz : isSideOut.getD z.1 0 ≠ 0 ∨ isSideOut.getD ((rendT2 R_cap).getD z.1 0) 0 ≠ 0 := by
    rw [rendT2_getD]
    simpa [isSO] using hz
  have hnf := newFlagPrefix_idxOf (rendT2 R_cap) isSideOut (List.replicate F 0) F (by simp) z.1 z.2 hcz
  rw [hnf]
  change ks.idxOf z.1 = _
  rw [hks_eq]
  unfold LiftInputData.newFlagOf
  have hidx_map : ∀ (l : List (Fin F)) (x : Fin F), (l.map Fin.val).idxOf x.1 = l.idxOf x := by
    intro l x; induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons, List.idxOf_cons]
      by_cases hax : a = x
      · subst hax; simp
      · have hne : a.1 ≠ x.1 := fun h => hax (Fin.ext h)
        simp [beq_false_of_ne hne, beq_false_of_ne hax, ih]
  exact hidx_map _ z

theorem phase4_emit_bounds (D : LiftInputData) (hD : D.IsValid)
    {B_cap : Finset ℕ} {R_cap : Rendition}
    (hBG : DiskBagGuarantees D.S_cap_algo B_cap)
    (hR : R_cap.IsRendition D.S_cap_algo)
    (hDCS : DiskCellStructure D.S_cap_algo B_cap R_cap)
    (hDM : IsDiskMap D.S_cap_algo B_cap R_cap)
    {f_in : Fin R_cap.map.F} {C_D : List (Fin R_cap.map.F)} {D_algo : List ℕ}
    (hACV : D.AlgoCycleValid R_cap f_in C_D D_algo)
    (isSideOut : List ℕ)
    (hSO_iff : ∀ z : Fin R_cap.map.F, isSideOut.getD z.1 0 ≠ 0 ↔ LiftInputData.sideOutProp R_cap C_D z) :
    let F := R_cap.map.F
    let isSO : Fin F → Bool := fun z => decide (isSideOut.getD z.1 0 ≠ 0)
    let ks := keptOutPrefix (rendT2 R_cap) isSideOut F
    let R_G := D.R_G_algo R_cap C_D D_algo isSO
    (R_G.IsRendition ⟨D.G, D.Ω⟩ ∧ R_G.IsCylindrical ∧
      R_G.DepthAtMost ⟨D.G, D.Ω⟩ (D.d + 2 * (D.s / 2) + 6)) ∧
    (∀ i < ks.length,
      let v := (rendLab R_cap).getD (ks.getD i 0) 0 - 1
      (D.J.n ≤ v → D.baseG ≤ v) ∧ toGNum D.J.n D.baseG v < D.G.n) ∧
    (∀ c ∈ R_cap.cells, isSideOut.getD c.face 0 ≠ 0 ∧ 0 < c.ports.length →
      (∀ v ∈ c.ports, (D.J.n ≤ v → D.baseG ≤ v) ∧ toGNum D.J.n D.baseG v < D.G.n) ∧
      (∀ v ∈ c.verts, (D.J.n ≤ v → D.baseG ≤ v) ∧ toGNum D.J.n D.baseG v < D.G.n) ∧
      (∀ e ∈ c.edges, e < D.capKind.length ∧
        ((D.capKind.getD e 0 = 0 ∨ D.capKind.getD e 0 = 2) → D.capOrig.getD e 0 < D.G.m))) ∧
    (∀ v ∈ D_algo, D.J.n ≤ v → D.baseG ≤ v) := by
  have hDMp := diskMap_encode_props hR hDM
  have houter : R_cap.outer < R_cap.map.F := hDM.2.1.choose
  dsimp only
  let F := R_cap.map.F
  let isSO : Fin F → Bool := fun z => decide (isSideOut.getD z.1 0 ≠ 0)
  have hisSO_iff : ∀ z : Fin F, isSO z = true ↔ LiftInputData.sideOutProp R_cap C_D z := fun z => by
    dsimp only [isSO]; rw [decide_eq_true_eq, hSO_iff z]
  have hRG_corr := D.R_G_algo_correct hD hBG hR hDCS hDM hACV isSO hisSO_iff
  wr_set R_G := D.R_G_algo R_cap C_D D_algo isSO
  have hRG_rend := hRG_corr.1
  have htoG_eq : ∀ v, toGNum D.J.n D.baseG v = D.toG v := fun _ => rfl
  have hsideOut_nC' : ∀ z : Fin F, LiftInputData.sideOutProp R_cap C_D z →
      D.J.n ≤ LiftInputData.flagLab R_cap z → D.baseG ≤ LiftInputData.flagLab R_cap z := by
    intro z ⟨_, hs⟩ hge
    by_contra hlt
    have h1 := hACV.hC'_in z ⟨hge, by wr_omega⟩
    obtain ⟨_, hsep⟩ := hACV.hCD_sep
    exact hsep (Relation.EqvGen.trans _ z _ h1 hs.symm)
  have hks_spec := phase4_kept_newFlag_spec (R_cap := R_cap) isSideOut
  wr_set ks := keptOutPrefix (rendT2 R_cap) isSideOut F
  have hkept_b : ∀ i < ks.length,
      let v := (rendLab R_cap).getD (ks.getD i 0) 0 - 1
      (D.J.n ≤ v → D.baseG ≤ v) ∧ toGNum D.J.n D.baseG v < D.G.n := by
    intro i hi
    have hi' : i < (LiftInputData.keptOutFlags R_cap.map.toMap isSO).length := by
      rw [← hks_spec.2.1]; exact hi
    let z : Fin F := (LiftInputData.keptOutFlags R_cap.map.toMap isSO)[i]'hi'
    have hks_i : ks.getD i 0 = z.1 := by
      rw [List.getD_eq_getElem _ _ hi]
      have h1 : ks[i]'hi = ((LiftInputData.keptOutFlags R_cap.map.toMap isSO).map Fin.val)[i]'(by rw [← hks_spec.1]; exact hi) := by
        congr 1; exact hks_spec.1
      rw [h1, List.getElem_map]
    have hv_eq : (rendLab R_cap).getD (ks.getD i 0) 0 - 1 = LiftInputData.flagLab R_cap z := by
      rw [hks_i, (hDMp.2 z).2.1]; exact Nat.add_sub_cancel _ 1
    have hz_mem : z ∈ LiftInputData.keptOutFlags R_cap.map.toMap isSO := List.getElem_mem hi'
    have hz_so : LiftInputData.sideOutProp R_cap C_D z ∨
        LiftInputData.sideOutProp R_cap C_D (R_cap.map.t2 z) := by
      unfold LiftInputData.keptOutFlags at hz_mem
      rw [List.mem_filter, Bool.or_eq_true] at hz_mem
      rcases hz_mem.2 with h1 | h2
      · exact Or.inl ((hisSO_iff z).mp h1)
      · exact Or.inr ((hisSO_iff (R_cap.map.t2 z)).mp h2)
    have hfl_t2 : LiftInputData.flagLab R_cap (R_cap.map.t2 z) = LiftInputData.flagLab R_cap z :=
      Option.some.inj (((hDMp.2 (R_cap.map.t2 z)).1).symm.trans ((hR.1.2.1 z).2.trans (hDMp.2 z).1))
    dsimp only; rw [hv_eq, htoG_eq]
    refine ⟨fun hge => ?_, ?_⟩
    · rcases hz_so with h1 | h2
      · exact hsideOut_nC' z h1 hge
      · exact hfl_t2 ▸ hsideOut_nC' (R_cap.map.t2 z) h2 (hfl_t2.symm ▸ hge)
    · exact hRG_rend.2.2.1 (D.toG (LiftInputData.flagLab R_cap z)) ⟨⟨i, hi'⟩, rfl⟩
  have hcell_b : ∀ c ∈ R_cap.cells, isSideOut.getD c.face 0 ≠ 0 ∧ 0 < c.ports.length →
      (∀ v ∈ c.ports, (D.J.n ≤ v → D.baseG ≤ v) ∧ toGNum D.J.n D.baseG v < D.G.n) ∧
      (∀ v ∈ c.verts, (D.J.n ≤ v → D.baseG ≤ v) ∧ toGNum D.J.n D.baseG v < D.G.n) ∧
      (∀ e ∈ c.edges, e < D.capKind.length ∧
        ((D.capKind.getD e 0 = 0 ∨ D.capKind.getD e 0 = 2) → D.capOrig.getD e 0 < D.G.m)) := by
    intro c hc ⟨hcf_so, hcp_pos⟩
    have hcv := hR.2.2.2.2.1 c hc
    have hcf_lt : c.face < F := hcv.2.2.2.choose
    have hcf_app : R_cap.map.AppearsAround ⟨c.face, hcf_lt⟩ c.ports := hcv.2.2.2.choose_spec
    have hcf_so_b : isSO ⟨c.face, hcf_lt⟩ = true := by dsimp only [isSO]; exact decide_eq_true hcf_so
    let cG : Cell :=
      { ports := c.ports.map D.toG
        verts := c.verts.map D.toG
        edges := (c.edges.filter fun e => decide (D.capKind.getD e 0 = 0 ∨ D.capKind.getD e 0 = 2)).map
          fun e => D.capOrig.getD e 0
        face := LiftInputData.newFlagOf R_cap.map.toMap isSO ⟨c.face, hcf_lt⟩ }
    have hcG_mem : cG ∈ R_G.cells := by
      dsimp only [R_G, LiftInputData.R_G_algo]
      apply List.mem_append_left
      unfold LiftInputData.ordCells_G
      rw [List.mem_filterMap]
      refine ⟨c, hc, ?_⟩
      rw [dite_eq_left hcf_lt]
      simp [hcf_so_b, hcp_pos, cG]
    have hcG_val := hRG_rend.2.2.2.2.1 cG hcG_mem
    have hcG_edg := hRG_rend.2.2.2.2.2.2.2.1 cG hcG_mem
    have hp_nC' : ∀ p ∈ c.ports, D.J.n ≤ p → D.baseG ≤ p := by
      intro p hp hge
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
      obtain ⟨r, hsf_r, pos, _, _, hlab_app⟩ := hcf_app
      let w := R_cap.map.faceStep^[pos ⟨j, hj⟩] r
      have hsf : R_cap.map.SameFace ⟨c.face, hcf_lt⟩ w :=
        hsf_r.trans (R_cap.map.sameFace_faceStep_iterate r (pos ⟨j, hj⟩))
      have hlw : R_cap.map.lab w = some (c.ports[j]'hj) := hlab_app ⟨j, hj⟩
      have hsf_side : R_cap.map.toMap.SameFaceSide C_D ⟨c.face, hcf_lt⟩ w :=
        @Relation.EqvGen.mono _ _ (R_cap.map.toMap.faceStepOff (R_cap.map.toMap.OnCycle C_D))
          (fun _ _ h => Or.inl h) _ _ (Map.sameFace_iff_eqvGen.mp hsf)
      obtain ⟨houter', hcf_out⟩ := (hSO_iff ⟨c.face, hcf_lt⟩).mp hcf_so
      have hw_out : LiftInputData.sideOutProp R_cap C_D w :=
        ⟨houter', Relation.EqvGen.trans (r := R_cap.map.toMap.faceStepOff (R_cap.map.toMap.OnCycle C_D))
          ⟨R_cap.outer, houter'⟩ ⟨c.face, hcf_lt⟩ w hcf_out hsf_side⟩
      have hfl : LiftInputData.flagLab R_cap w = c.ports[j]'hj :=
        Option.some.inj (((hDMp.2 w).1).symm.trans hlw)
      exact hfl ▸ hsideOut_nC' w hw_out (hfl.symm ▸ hge)
    have hC'_sub := (D.disk_bag_transport hD hBG).2.2.2.2.2.1
    have hv_nC' : ∀ v ∈ c.verts, D.J.n ≤ v → D.baseG ≤ v := by
      intro v hv hge
      by_cases hvp : v ∈ c.ports
      · exact hp_nC' v hvp hge
      · by_contra hlt
        have hvC' : v ∈ D.C' := by
          simp only [LiftInputData.C', List.mem_map, List.mem_range]
          exact ⟨v - D.J.n, by unfold LiftInputData.baseG LiftInputData.mC at *; wr_omega, by wr_omega⟩
        have hvB : v ∈ B_cap := hC'_sub v hvC'
        have hv_node : R_cap.map.IsNode v := (hDCS.1 v).mpr hvB
        exact hvp (hR.2.2.2.2.2.2.2.2.2.2.1 c hc v hv hv_node)
    refine ⟨fun v hv => ⟨hp_nC' v hv, ?_⟩, fun v hv => ⟨hv_nC' v hv, ?_⟩, fun e he => ⟨?_, ?_⟩⟩
    · rw [htoG_eq]; exact hcG_val.2.2.1 (D.toG v) (hcG_val.2.1 _ (List.mem_map_of_mem hv))
    · rw [htoG_eq]; exact hcG_val.2.2.1 (D.toG v) (List.mem_map_of_mem hv)
    · have he_lt : e < D.G_cap_algo.m := (hR.2.2.2.2.2.2.2.1 c hc e he).1
      simpa [LiftInputData.capKind, LiftInputData.G_cap_algo, Graph.m] using he_lt
    · intro hkd
      have heG_mem : D.capOrig.getD e 0 ∈ cG.edges := by
        dsimp only [cG]
        exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true hkd⟩, rfl⟩
      exact (hcG_edg _ heG_mem).1
  have hD_nC' : ∀ v ∈ D_algo, D.J.n ≤ v → D.baseG ≤ v := fun v hv hge => by
    have := hACV.hD_not_C' v hv; wr_omega
  exact ⟨hRG_corr, hkept_b, hcell_b, hD_nC'⟩

theorem phase4_output_eq_R_G_algo (D : LiftInputData)
    {B_cap : Finset ℕ} {R_cap : Rendition}
    (hR : R_cap.IsRendition D.S_cap_algo) (hDM : IsDiskMap D.S_cap_algo B_cap R_cap)
    {f_in : Fin R_cap.map.F} {C_D : List (Fin R_cap.map.F)} {D_algo : List ℕ}
    (hACV : D.AlgoCycleValid R_cap f_in C_D D_algo)
    (cdT1 isSideOut : List ℕ)
    (hcdT1_eq : ∀ z : Fin R_cap.map.F, cdT1.getD z.1 0 = (LiftInputData.cdT1Aux R_cap.map.toMap C_D z).1)
    (hSO_iff : ∀ z : Fin R_cap.map.F, isSideOut.getD z.1 0 ≠ 0 ↔ LiftInputData.sideOutProp R_cap C_D z) :
    let F := R_cap.map.F
    let isSO : Fin F → Bool := fun z => decide (isSideOut.getD z.1 0 ≠ 0)
    let ks := keptOutPrefix (rendT2 R_cap) isSideOut F
    let newFlag := newFlagPrefix (rendT2 R_cap) isSideOut (List.replicate F 0) F
    let FOut := ks.length
    let encT0 := (List.range FOut).map fun i => newFlag.getD ((rendT0 R_cap).getD (ks.getD i 0) 0) 0
    let encT1 := (List.range FOut).map fun i => newFlag.getD (cdT1.getD (ks.getD i 0) 0) 0
    let encT2 := (List.range FOut).map fun i => newFlag.getD ((rendT2 R_cap).getD (ks.getD i 0) 0) 0
    let encLab := (List.range FOut).map fun i => toGNum D.J.n D.baseG ((rendLab R_cap).getD (ks.getD i 0) 0 - 1) + 1
    let mapWords := [FOut] ++ encT0 ++ encT1 ++ encT2 ++ encLab
    let inV1 := markMapVertsPrefix (rendLab R_cap) ks D.J.n D.baseG (List.replicate D.G.n 0) FOut
    let stOrd := emitOrdCellsState isSideOut newFlag D.capKind D.capOrig D.J.n D.baseG
      R_cap.cells inV1 (List.replicate D.G.m 0)
    let cV : Cell :=
      { ports := D_algo.map (toGNum D.J.n D.baseG)
        verts := D_algo.map (toGNum D.J.n D.baseG) ++
          (List.range D.G.n).filter fun v => decide (stOrd.2.1.getD v 0 = 0)
        edges := (List.range D.G.m).filter fun e => decide (stOrd.2.2.getD e 0 = 0)
        face := newFlag.getD (C_D.map Fin.val).head! 0 }
    let outWords := mapWords ++ [newFlag.getD R_cap.outer 0, stOrd.1.length + 1] ++
      stOrd.1.flatMap Cell.encode ++ cV.encode ++ [stOrd.1.length]
    outWords = (D.R_G_algo R_cap C_D D_algo isSO).encode := by
  have hDMp := diskMap_encode_props hR hDM
  have houter : R_cap.outer < R_cap.map.F := hDM.2.1.choose
  have hM := hR.1.1
  dsimp only
  let F := R_cap.map.F
  let isSO : Fin F → Bool := fun z => decide (isSideOut.getD z.1 0 ≠ 0)
  have hks_sp := phase4_kept_newFlag_spec (R_cap := R_cap) isSideOut
  wr_set ks := keptOutPrefix (rendT2 R_cap) isSideOut F
  wr_set newFlag := newFlagPrefix (rendT2 R_cap) isSideOut (List.replicate F 0) F
  let ksFin := LiftInputData.keptOutFlags R_cap.map.toMap isSO
  have hks_mem_iff : ∀ z : Fin F, z ∈ ksFin ↔ (isSO z || isSO (R_cap.map.t2 z)) = true := fun z => by
    simp [ksFin, LiftInputData.keptOutFlags]
  have hisSO_iff : ∀ z : Fin F, isSO z = true ↔ LiftInputData.sideOutProp R_cap C_D z := fun z => by
    dsimp only [isSO]; rw [decide_eq_true_eq, hSO_iff z]
  have hks_t2 : ∀ z ∈ ksFin, R_cap.map.t2 z ∈ ksFin := fun z hz => by
    rw [hks_mem_iff] at hz ⊢; rw [hM.t2_t2, Bool.or_comm]; exact hz
  have hks_t0 : ∀ z ∈ ksFin, R_cap.map.t0 z ∈ ksFin := fun z hz => by
    rw [hks_mem_iff, Bool.or_eq_true] at hz ⊢
    rcases hz with h1 | h2
    · left; rw [hisSO_iff] at h1 ⊢
      obtain ⟨houter', hs⟩ := h1
      exact ⟨houter', .trans _ z _ hs (.rel _ _ (Or.inl (Or.inl rfl)))⟩
    · right; rw [hisSO_iff] at h2 ⊢
      obtain ⟨houter', hs⟩ := h2
      rw [← hM.t0_t2]
      exact ⟨houter', .trans _ (R_cap.map.t2 z) _ hs (.rel _ _ (Or.inl (Or.inl rfl)))⟩
  have hCD_in_ks : ∀ c ∈ C_D, c ∈ ksFin := fun c hc => by
    rw [hks_mem_iff, Bool.or_eq_true]; right
    obtain ⟨houter', hout_cd⟩ := hACV.hCD_out
    exact (hisSO_iff _).mpr ⟨houter', hout_cd c hc⟩
  have hks_cdT1 : ∀ z ∈ ksFin, LiftInputData.cdT1Aux R_cap.map.toMap C_D z ∈ ksFin := by
    intro z hz
    unfold LiftInputData.cdT1Aux
    have hL : 0 < C_D.length := by have := hACV.hCD_len; wr_omega
    rw [dite_eq_left hL]
    cases hf1 : C_D.findIdx? (fun c => decide (R_cap.map.t0 c = z)) with
    | some i => exact hCD_in_ks _ (List.getElem_mem (Nat.mod_lt _ hL))
    | none =>
      cases hf2 : C_D.findIdx? (fun c => decide (c = z)) with
      | some j => exact hks_t0 _ (hCD_in_ks _ (List.getElem_mem (Nat.mod_lt _ hL)))
      | none =>
        rw [hks_mem_iff, Bool.or_eq_true] at hz ⊢
        rcases hz with h1 | h2
        · left; rw [hisSO_iff] at h1 ⊢
          obtain ⟨houter', hs⟩ := h1
          exact ⟨houter', .trans _ z _ hs (.rel _ _ (Or.inl (Or.inr rfl)))⟩
        · by_cases hon : R_cap.map.toMap.OnCycle C_D z
          · obtain ⟨c, hc, hse⟩ := hon
            obtain ⟨_, hs2⟩ := (hisSO_iff _).mp h2
            obtain ⟨_, hsep⟩ := hACV.hCD_sep
            rcases (R_cap.map.sameEdge_iff hM).mp hse with hEq | hEq | hEq | hEq
            · have := List.findIdx?_eq_none_iff.mp hf2 c hc; rw [hEq] at this; simp at this
            · have := List.findIdx?_eq_none_iff.mp hf1 c hc; rw [hEq] at this; simp at this
            · rw [hEq, hM.t2_t2] at hs2
              exact (hsep (.trans _ c _ (hACV.hCD_in c hc) hs2.symm)).elim
            · rw [hEq, hM.t0_t2, hM.t2_t2] at hs2
              exact (hsep (.trans _ (R_cap.map.t0 c) _
                (.trans _ c _ (hACV.hCD_in c hc) (.rel _ _ (Or.inl (Or.inl rfl)))) hs2.symm)).elim
          · left; rw [hisSO_iff] at h2 ⊢
            obtain ⟨houter', hs2⟩ := h2
            have hon2 : ¬ R_cap.map.toMap.OnCycle C_D (R_cap.map.t2 z) := fun ⟨c, hc, hse⟩ =>
              hon ⟨c, hc, hse.trans (R_cap.map.sameEdge_t2 z).symm⟩
            have hsz : R_cap.map.toMap.SameFaceSide C_D ⟨R_cap.outer, houter'⟩ z :=
              .trans _ (R_cap.map.t2 z) _ hs2 (.rel _ _ (Or.inr ⟨(hM.t2_t2 z).symm, hon2⟩))
            exact ⟨houter', .trans _ z _ hsz (.rel _ _ (Or.inl (Or.inr rfl)))⟩
  have hnf_ks : ∀ y ∈ ksFin, newFlag.getD y.1 0 = ksFin.idxOf y ∧ ksFin.idxOf y < ksFin.length := fun y hy =>
    ⟨hks_sp.2.2.2 y ((hks_mem_iff y).mp hy), List.idxOf_lt_length_of_mem hy⟩
  have hks_i_eq : ∀ i (hi : i < ksFin.length), ks.getD i 0 = (ksFin[i]'hi).1 := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by rw [hks_sp.2.1]; exact hi)]
    have h1 : ks[i]'(by rw [hks_sp.2.1]; exact hi) = (ksFin.map Fin.val)[i]'(by simp [hi]) := by
      congr 1; exact hks_sp.1
    rw [h1, List.getElem_map]
  -- 1. `mapWords = (D.M_out_G R_cap C_D isSO).encode`:
  have hmap_eq :
      let FOut := ks.length
      let encT0 := (List.range FOut).map fun i => newFlag.getD ((rendT0 R_cap).getD (ks.getD i 0) 0) 0
      let encT1 := (List.range FOut).map fun i => newFlag.getD (cdT1.getD (ks.getD i 0) 0) 0
      let encT2 := (List.range FOut).map fun i => newFlag.getD ((rendT2 R_cap).getD (ks.getD i 0) 0) 0
      let encLab := (List.range FOut).map fun i => toGNum D.J.n D.baseG ((rendLab R_cap).getD (ks.getD i 0) 0 - 1) + 1
      [FOut] ++ encT0 ++ encT1 ++ encT2 ++ encLab = (D.M_out_G R_cap C_D isSO).encode := by
    dsimp only [NodeMap.encode, Map.encode, LiftInputData.M_out_G]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hks_sp.2.1]
    congr 1; congr 1
    · apply List.ext_getElem (by rw [List.length_map, List.length_range, List.length_ofFn])
      intro i hi _
      have hi' : i < ksFin.length := by rw [List.length_map, List.length_range] at hi; exact hi
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      have hy_mem : R_cap.map.t0 (ksFin[i]'hi') ∈ ksFin := hks_t0 _ (List.getElem_mem hi')
      rw [hks_i_eq i hi', rendT0_getD, (hnf_ks _ hy_mem).1]
      change ksFin.idxOf (R_cap.map.t0 (ksFin[i]'hi')) =
        (if h : ksFin.idxOf (R_cap.map.t0 (ksFin[i]'hi')) < ksFin.length
         then (⟨ksFin.idxOf (R_cap.map.t0 (ksFin[i]'hi')), h⟩ : Fin ksFin.length) else ⟨i, hi'⟩).1
      rw [dite_eq_left (hnf_ks _ hy_mem).2]
    · congr 1
      · apply List.ext_getElem (by rw [List.length_map, List.length_range, List.length_ofFn])
        intro i hi _
        have hi' : i < ksFin.length := by rw [List.length_map, List.length_range] at hi; exact hi
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
        have hy_mem : LiftInputData.cdT1Aux R_cap.map.toMap C_D (ksFin[i]'hi') ∈ ksFin :=
          hks_cdT1 _ (List.getElem_mem hi')
        rw [hks_i_eq i hi', hcdT1_eq, (hnf_ks _ hy_mem).1]
        change ksFin.idxOf (LiftInputData.cdT1Aux R_cap.map.toMap C_D (ksFin[i]'hi')) =
          (if h : ksFin.idxOf (LiftInputData.cdT1Aux R_cap.map.toMap C_D (ksFin[i]'hi')) < ksFin.length
           then (⟨ksFin.idxOf (LiftInputData.cdT1Aux R_cap.map.toMap C_D (ksFin[i]'hi')), h⟩ : Fin ksFin.length) else ⟨i, hi'⟩).1
        rw [dite_eq_left (hnf_ks _ hy_mem).2]
      · congr 1
        · apply List.ext_getElem (by rw [List.length_map, List.length_range, List.length_ofFn])
          intro i hi _
          have hi' : i < ksFin.length := by rw [List.length_map, List.length_range] at hi; exact hi
          simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
          have hy_mem : R_cap.map.t2 (ksFin[i]'hi') ∈ ksFin := hks_t2 _ (List.getElem_mem hi')
          rw [hks_i_eq i hi', rendT2_getD, (hnf_ks _ hy_mem).1]
          change ksFin.idxOf (R_cap.map.t2 (ksFin[i]'hi')) =
            (if h : ksFin.idxOf (R_cap.map.t2 (ksFin[i]'hi')) < ksFin.length
             then (⟨ksFin.idxOf (R_cap.map.t2 (ksFin[i]'hi')), h⟩ : Fin ksFin.length) else ⟨i, hi'⟩).1
          rw [dite_eq_left (hnf_ks _ hy_mem).2]
        · apply List.ext_getElem (by rw [List.length_map, List.length_range, List.length_ofFn])
          intro i hi _
          have hi' : i < ksFin.length := by rw [List.length_map, List.length_range] at hi; exact hi
          simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
          rw [hks_i_eq i hi', (hDMp.2 _).2.1, Nat.add_sub_cancel]; rfl
  -- 2. `outer`:
  have houter_mem : ⟨R_cap.outer, houter⟩ ∈ ksFin := by
    rw [hks_mem_iff, Bool.or_eq_true]; left
    exact (hisSO_iff _).mpr ⟨houter, .refl _⟩
  have houter_eq : newFlag.getD R_cap.outer 0 =
      (D.R_G_algo R_cap C_D D_algo isSO).outer := by
    dsimp only [LiftInputData.R_G_algo]
    rw [dite_eq_left houter]
    exact hks_sp.2.2.2 ⟨R_cap.outer, houter⟩ ((hks_mem_iff _).mp houter_mem)
  -- 3. `stOrd.1 = D.ordCells_G R_cap isSO`:
  wr_set inV1 := markMapVertsPrefix (rendLab R_cap) ks D.J.n D.baseG (List.replicate D.G.n 0) ks.length
  wr_set stOrd := emitOrdCellsState isSideOut newFlag D.capKind D.capOrig D.J.n D.baseG
    R_cap.cells inV1 (List.replicate D.G.m 0)
  have hord_eq : stOrd.1 = D.ordCells_G R_cap isSO := by
    dsimp only [stOrd]
    rw [emitOrdCellsState_cells]
    unfold LiftInputData.ordCells_G
    apply List.filterMap_congr
    intro c hc
    have hcf_lt : c.face < F := (hR.2.2.2.2.1 c hc).2.2.2.choose
    rw [dite_eq_left hcf_lt]
    unfold emitOrdCell
    by_cases hc_ok : isSideOut.getD c.face 0 ≠ 0 ∧ 0 < c.ports.length
    · have hso_b : isSO ⟨c.face, hcf_lt⟩ = true := by dsimp only [isSO]; exact decide_eq_true hc_ok.1
      have hpos_b : decide (0 < c.ports.length) = true := decide_eq_true hc_ok.2
      rw [ite_eq_left hc_ok, hso_b, hpos_b]
      simp only [Bool.and_self, ↓reduceIte, Option.some.injEq]
      have hnf_cf : newFlag.getD c.face 0 = LiftInputData.newFlagOf R_cap.map.toMap isSO ⟨c.face, hcf_lt⟩ :=
        hks_sp.2.2.2 ⟨c.face, hcf_lt⟩ (by change (isSO ⟨c.face, hcf_lt⟩ || _) = true; rw [hso_b]; rfl)
      rw [hnf_cf]; rfl
    · rw [ite_eq_right hc_ok]
      have hf : (isSO ⟨c.face, hcf_lt⟩ && decide (0 < c.ports.length)) = false := by
        simp only [Bool.and_eq_false_iff, isSO, decide_eq_false_iff_not]; tauto
      rw [hf]; rfl
  -- 4. `stOrd.2.1` matches `inOutVert` and `stOrd.2.2` matches `inOutEdge`:
  have hinV1_len : inV1.length = D.G.n := by rw [markMapVertsPrefix_length, List.length_replicate]
  have hset_getD : ∀ (l : List ℕ) (idx val u : ℕ), u < l.length →
      (l.set idx val).getD u 0 = if idx = u then val else l.getD u 0 := by
    intro l idx val u hu
    rw [List.getD_eq_getElem _ _ (by simp [hu])]
    rcases eq_or_ne idx u with rfl | hne
    · rw [ite_eq_left rfl, List.getElem_set_self]
    · rw [ite_eq_right hne, List.getElem_set_ne hne, ← List.getD_eq_getElem _ _ hu]
  have hV1_iff : ∀ u < D.G.n, inV1.getD u 0 ≠ 0 ↔
      ∃ z ∈ ksFin, D.toG (LiftInputData.flagLab R_cap z) = u := by
    have haux : ∀ k ≤ ks.length, ∀ u < D.G.n,
        (markMapVertsPrefix (rendLab R_cap) ks D.J.n D.baseG (List.replicate D.G.n 0) k).getD u 0 ≠ 0 ↔
        ∃ i < k, toGNum D.J.n D.baseG ((rendLab R_cap).getD (ks.getD i 0) 0 - 1) = u := by
      intro k; induction k with
      | zero =>
        intro _ u hu
        unfold markMapVertsPrefix
        rw [List.getD_eq_getElem _ _ (by simp; exact hu), List.getElem_replicate]
        simp
      | succ k ih =>
        intro hk u hu
        have hlen_k : (markMapVertsPrefix (rendLab R_cap) ks D.J.n D.baseG (List.replicate D.G.n 0) k).length = D.G.n := by
          rw [markMapVertsPrefix_length, List.length_replicate]
        unfold markMapVertsPrefix; dsimp only
        rw [hset_getD _ _ _ u (by wr_omega)]
        by_cases heq : toGNum D.J.n D.baseG ((rendLab R_cap).getD (ks.getD k 0) 0 - 1) = u
        · rw [ite_eq_left heq]; exact ⟨fun _ => ⟨k, Nat.lt_succ_self k, heq⟩, fun _ => Nat.one_ne_zero⟩
        · rw [ite_eq_right heq, ih (by wr_omega) u hu]
          constructor
          · rintro ⟨i, hi, h⟩; exact ⟨i, by wr_omega, h⟩
          · rintro ⟨i, hi, h⟩
            by_cases hik : i = k; subst hik; exact (heq h).elim
            exact ⟨i, by wr_omega, h⟩
    intro u hu
    rw [haux ks.length (le_refl _) u hu]
    constructor
    · rintro ⟨i, hi, hEq⟩
      have hi' : i < ksFin.length := by rw [← hks_sp.2.1]; exact hi
      rw [hks_i_eq i hi', (hDMp.2 _).2.1, Nat.add_sub_cancel] at hEq
      exact ⟨ksFin[i]'hi', List.getElem_mem hi', hEq⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.mp hz
      refine ⟨i, by rw [hks_sp.2.1]; exact hi', ?_⟩
      rw [hks_i_eq i hi', (hDMp.2 _).2.1, Nat.add_sub_cancel]; rfl
  have hcellV_iff : ∀ (vs : List ℕ) (inV : List ℕ), inV.length = D.G.n →
      ∀ k ≤ vs.length, ∀ u < D.G.n,
        (markCellVertsList vs D.J.n D.baseG inV k).getD u 0 ≠ 0 ↔
        inV.getD u 0 ≠ 0 ∨ ∃ i < k, toGNum D.J.n D.baseG (vs.getD i 0) = u := by
    intro vs inV hlen k; induction k with
    | zero => intro _ u _; simp [markCellVertsList]
    | succ k ih =>
      intro hk u hu
      have hlk : (markCellVertsList vs D.J.n D.baseG inV k).length = D.G.n := by
        rw [markCellVertsList_length, hlen]
      unfold markCellVertsList; rw [hset_getD _ _ _ u (by wr_omega)]
      by_cases heq : toGNum D.J.n D.baseG (vs.getD k 0) = u
      · rw [ite_eq_left heq]; exact ⟨fun _ => Or.inr ⟨k, Nat.lt_succ_self k, heq⟩, fun _ => Nat.one_ne_zero⟩
      · rw [ite_eq_right heq, ih (by wr_omega) u hu]
        constructor
        · rintro (h0 | ⟨i, hi, h⟩); exact Or.inl h0; exact Or.inr ⟨i, by wr_omega, h⟩
        · rintro (h0 | ⟨i, hi, h⟩)
          · exact Or.inl h0
          · by_cases hik : i = k; subst hik; exact (heq h).elim
            exact Or.inr ⟨i, by wr_omega, h⟩
  have hstOrd_V_uncond : ∀ (cs : List Cell) (inV inE : List ℕ), inV.length = D.G.n →
      ∀ u < D.G.n,
        ((emitOrdCellsState isSideOut newFlag D.capKind D.capOrig D.J.n D.baseG cs inV inE).2.1.getD u 0 ≠ 0 ↔
          inV.getD u 0 ≠ 0 ∨
          ∃ c ∈ cs.filterMap (emitOrdCell isSideOut newFlag D.capKind D.capOrig D.J.n D.baseG), u ∈ c.verts) := by
    intro cs; induction cs with
    | nil => intro inV inE _ u _; simp [emitOrdCellsState]
    | cons c cs ih =>
      intro inV inE hlen u hu
      unfold emitOrdCellsState; dsimp only
      cases hc_e : emitOrdCell isSideOut newFlag D.capKind D.capOrig D.J.n D.baseG c with
      | none => rw [ih inV inE hlen u hu, List.filterMap_cons, hc_e]
      | some c' =>
        have hc_ok : isSideOut.getD c.face 0 ≠ 0 ∧ 0 < c.ports.length := by
          unfold emitOrdCell at hc_e; split_ifs at hc_e with h; exact h
        wr_set inV' := markCellVertsList c.verts D.J.n D.baseG inV c.verts.length
        have hlen' : inV'.length = D.G.n := by rw [markCellVertsList_length, hlen]
        rw [ih inV' _ hlen' u hu, hcellV_iff c.verts inV hlen c.verts.length (le_refl _) u hu,
          List.filterMap_cons, hc_e]
        have hc'_verts : c'.verts = c.verts.map (toGNum D.J.n D.baseG) := by
          unfold emitOrdCell at hc_e; rw [ite_eq_left hc_ok] at hc_e; cases hc_e; rfl
        have hmem_c' : (∃ i < c.verts.length, toGNum D.J.n D.baseG (c.verts.getD i 0) = u) ↔ u ∈ c'.verts := by
          rw [hc'_verts, List.mem_map]
          constructor
          · rintro ⟨i, hi, rfl⟩; rw [List.getD_eq_getElem _ _ hi]; exact ⟨_, List.getElem_mem hi, rfl⟩
          · rintro ⟨v, hv, rfl⟩
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi]⟩
        rw [hmem_c']; simp only [List.mem_cons, exists_eq_or_imp]; tauto
  have hstOrd_E_iff : ∀ (cs : List Cell) (inV inE : List ℕ), inE.length = D.G.m →
      ∀ eG < D.G.m,
        ((emitOrdCellsState isSideOut newFlag D.capKind D.capOrig D.J.n D.baseG cs inV inE).2.2.getD eG 0 ≠ 0 ↔
          inE.getD eG 0 ≠ 0 ∨
          ∃ c ∈ cs.filterMap (emitOrdCell isSideOut newFlag D.capKind D.capOrig D.J.n D.baseG), eG ∈ c.edges) := by
    intro cs; induction cs with
    | nil => intro inV inE _ _ _; simp [emitOrdCellsState]
    | cons c cs ih =>
      intro inV inE hlen eG heG
      unfold emitOrdCellsState; dsimp only
      cases hc_e : emitOrdCell isSideOut newFlag D.capKind D.capOrig D.J.n D.baseG c with
      | none => rw [ih inV inE hlen eG heG, List.filterMap_cons, hc_e]
      | some c' =>
        have hc_ok : isSideOut.getD c.face 0 ≠ 0 ∧ 0 < c.ports.length := by
          unfold emitOrdCell at hc_e; split_ifs at hc_e with h; exact h
        wr_set inE' := markCellEdgesList c.edges D.capKind D.capOrig inE c.edges.length
        have hlen' : inE'.length = D.G.m := by rw [markCellEdgesList_length, hlen]
        rw [ih _ inE' hlen' eG heG, markCellEdgesList_getD_ne_zero _ _ _ _ _ (le_refl _) (by wr_omega),
          List.filterMap_cons, hc_e]
        have hc'_edges : c'.edges = (c.edges.filter fun e => decide (D.capKind.getD e 0 = 0 ∨ D.capKind.getD e 0 = 2)).map
            fun e => D.capOrig.getD e 0 := by
          unfold emitOrdCell at hc_e; rw [ite_eq_left hc_ok] at hc_e; cases hc_e; rfl
        have hmem_c' : (∃ i < c.edges.length,
            (D.capKind.getD (c.edges.getD i 0) 0 = 0 ∨ D.capKind.getD (c.edges.getD i 0) 0 = 2) ∧
            D.capOrig.getD (c.edges.getD i 0) 0 = eG) ↔ eG ∈ c'.edges := by
          rw [hc'_edges, List.mem_map]
          constructor
          · rintro ⟨i, hi, hk, rfl⟩
            rw [List.getD_eq_getElem _ _ hi] at hk ⊢
            exact ⟨c.edges[i]'hi, List.mem_filter.mpr ⟨List.getElem_mem hi, decide_eq_true hk⟩, rfl⟩
          · rintro ⟨e, he, rfl⟩
            obtain ⟨he_m, hk_b⟩ := List.mem_filter.mp he
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he_m
            exact ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi]; exact of_decide_eq_true hk_b,
              by rw [List.getD_eq_getElem _ _ hi]⟩
        rw [hmem_c']; simp only [List.mem_cons, exists_eq_or_imp]; tauto
  have hord_fm : R_cap.cells.filterMap (emitOrdCell isSideOut newFlag D.capKind D.capOrig D.J.n D.baseG) =
      D.ordCells_G R_cap isSO := by
    rw [← emitOrdCellsState_cells isSideOut newFlag D.capKind D.capOrig D.J.n D.baseG R_cap.cells inV1 (List.replicate D.G.m 0)]
    exact hord_eq
  have hstV_iff : ∀ u < D.G.n, decide (stOrd.2.1.getD u 0 = 0) = !D.inOutVert R_cap isSO u := by
    intro u hu
    have h1 : stOrd.2.1.getD u 0 ≠ 0 ↔
        (∃ z ∈ ksFin, D.toG (LiftInputData.flagLab R_cap z) = u) ∨
        (∃ c ∈ D.ordCells_G R_cap isSO, u ∈ c.verts) := by
      have h0 := hstOrd_V_uncond R_cap.cells inV1 (List.replicate D.G.m 0) hinV1_len u hu
      rwa [hV1_iff u hu, hord_fm] at h0
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.not_eq_true', LiftInputData.inOutVert, decide_eq_false_iff_not]
    have hneg : stOrd.2.1.getD u 0 = 0 ↔ ¬ stOrd.2.1.getD u 0 ≠ 0 := by simp
    rw [hneg, h1]
  have hstE_iff : ∀ eG < D.G.m, decide (stOrd.2.2.getD eG 0 = 0) = !D.inOutEdge R_cap isSO eG := by
    intro eG heG
    have h1 : stOrd.2.2.getD eG 0 ≠ 0 ↔ ∃ c ∈ D.ordCells_G R_cap isSO, eG ∈ c.edges := by
      have h0 := hstOrd_E_iff R_cap.cells inV1 (List.replicate D.G.m 0) (List.length_replicate) eG heG
      have hrep : (List.replicate D.G.m 0).getD eG 0 = 0 := by
        rw [List.getD_eq_getElem _ _ (by simp; exact heG), List.getElem_replicate]
      rw [hrep, hord_fm] at h0
      simpa using h0
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.not_eq_true', LiftInputData.inOutEdge, decide_eq_false_iff_not]
    have hneg : stOrd.2.2.getD eG 0 = 0 ↔ ¬ stOrd.2.2.getD eG 0 ≠ 0 := by simp
    rw [hneg, h1]
  -- 5. `cV = D.c_new_G R_cap C_D D_algo isSO`:
  have hcV_eq :
      ({ ports := D_algo.map (toGNum D.J.n D.baseG)
         verts := D_algo.map (toGNum D.J.n D.baseG) ++
           (List.range D.G.n).filter fun v => decide (stOrd.2.1.getD v 0 = 0)
         edges := (List.range D.G.m).filter fun e => decide (stOrd.2.2.getD e 0 = 0)
         face := newFlag.getD (C_D.map Fin.val).head! 0 } : Cell) =
      D.c_new_G R_cap C_D D_algo isSO := by
    unfold LiftInputData.c_new_G
    congr 1
    · congr 1
      exact List.filter_congr fun v hv => hstV_iff v (List.mem_range.mp hv)
    · exact List.filter_congr fun e he => hstE_iff e (List.mem_range.mp he)
    · cases hC : C_D with
      | nil => have h2 := hACV.hCD_len; rw [hC] at h2; simp at h2
      | cons c0 cs =>
        simp only [List.map_cons, List.head!_cons]
        exact hks_sp.2.2.2 c0 ((hks_mem_iff c0).mp (hCD_in_ks c0 (by rw [hC]; exact List.mem_cons_self)))
  -- 6. Assemble `Rendition.encode`:
  dsimp only at hmap_eq ⊢
  unfold Rendition.encode
  dsimp only [LiftInputData.R_G_algo]
  rw [hmap_eq, houter_eq, ← hord_eq, ← hcV_eq]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append, List.length_singleton, List.append_assoc, List.cons_append, List.nil_append]
  rfl

end MinorDecomp
