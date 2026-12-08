module

public import MinorDecomp.Wall.Lemma131Stage2
public import MinorDecomp.Wall.Lemma131WorkDriver
public import MinorDecomp.Wall.Lemma131RadialsAlgo
import MinorDecomp.Wram.FastArithHook

/-!
# Output-Array and Encoding-Length Bridges for Lemma 13.1

Pure mathematical lemmas connecting the Word-RAM driver outputs in `Lemma131SphereDriver`,
`Lemma131WorkDriver`, `Lemma131RingsAlgo`, and `Lemma131RadialsAlgo` to the concrete structures of
`Lemma131SphereMath`, `Lemma131WorkMath`, and `Lemma131Stage2`, together with explicit linear upper
bounds on `R_sph.encode.length`, `R_work.encode.length`, `S_work.encode.length`, `encodeCycles`,
and `Transaction.encode` in terms of `R_ind.encode.length`, `G.n`, `G.m`, and `σ`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

/-! ## 1. `Rendition.encode` Component Bounds and `zList → inZ` Indicator -/

public lemma rendition_F_le_enc (R : Rendition) : 4 * R.map.F + 4 ≤ R.encode.length := by
  have := rendition_encode_length R; wr_omega

public lemma rendition_cells_le_enc (R : Rendition) : 4 * R.cells.length ≤ R.encode.length := by
  have h1 := rendition_encode_length R
  have h2 := flatMap_cell_encode_ge_four_mul R.cells
  wr_omega

private lemma start_cell_field_le_flatMap (cells : List Cell) (sel : Cell → List ℕ)
    (h : ∀ c, (sel c).length ≤ c.encode.length) :
    ∀ k ≤ cells.length,
      start (fun i => sel (cells.getD i emptyCell)) k ≤ ((cells.take k).flatMap Cell.encode).length := by
  intro k
  induction k with
  | zero => intro _; simp [start]
  | succ m ih =>
    intro hm
    have hm' : m < cells.length := by wr_omega
    rw [start_succ, List.take_succ_eq_append_getElem hm', List.flatMap_append,
        List.length_append, List.flatMap_singleton, List.getD_eq_getElem _ _ hm']
    have := ih (by wr_omega)
    have := h (cells[m]'hm')
    wr_omega

private lemma relabelRendToCompass_cells_flatMap_len (origV : List ℕ) (R : Rendition) :
    ((relabelRendToCompass origV R).cells.flatMap Cell.encode).length =
      (R.cells.flatMap Cell.encode).length := by
  unfold relabelRendToCompass
  dsimp only
  induction R.cells with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.flatMap_cons, List.length_append, cell_encode_length, List.length_map, ih]

public lemma rendition_start_fields_le_enc (origV : List ℕ) (R : Rendition) :
    let R0 := relabelRendToCompass origV R
    let nC := R.cells.length
    start (fun i => (R0.cells.getD i emptyCell).ports) nC ≤ R.encode.length ∧
    start (fun i => (R0.cells.getD i emptyCell).verts) nC ≤ R.encode.length ∧
    start (fun i => (R0.cells.getD i emptyCell).edges) nC ≤ R.encode.length := by
  intro R0 nC
  have hlen : R0.cells.length = nC := List.length_map _
  have hflat : (R0.cells.flatMap Cell.encode).length ≤ R.encode.length := by
    rw [relabelRendToCompass_cells_flatMap_len]
    have := rendition_encode_length R; wr_omega
  have htk : R0.cells.take nC = R0.cells := List.take_of_length_le (by wr_omega)
  refine ⟨?_, ?_, ?_⟩
  · exact le_trans (start_cell_field_le_flatMap R0.cells Cell.ports
      (fun c => by rw [cell_encode_length]; wr_omega) nC (by wr_omega)) (by rw [htk]; exact hflat)
  · exact le_trans (start_cell_field_le_flatMap R0.cells Cell.verts
      (fun c => by rw [cell_encode_length]; wr_omega) nC (by wr_omega)) (by rw [htk]; exact hflat)
  · exact le_trans (start_cell_field_le_flatMap R0.cells Cell.edges
      (fun c => by rw [cell_encode_length]; wr_omega) nC (by wr_omega)) (by rw [htk]; exact hflat)

public lemma M_fin_F_le_four_enc {R_ind : Rendition} {F_fin : ℕ}
    (hF : F_fin ≤ R_ind.map.F + 12 * R_ind.cells.length) :
    F_fin ≤ 4 * R_ind.encode.length := by
  have h1 := rendition_F_le_enc R_ind
  have h2 := rendition_cells_le_enc R_ind
  wr_omega

public lemma concretePeelMap_F_le (M : NodeMap) (C' : List (Fin M.F)) (side : List ℕ) :
    (concretePeelMap M C' (keptFlagsBySide M.toMap side)).F ≤ M.F := by
  change ((List.finRange M.F).filter _).length ≤ M.F
  exact le_trans (List.length_filter_le _ _) (by simp)

/-- Building a clean `0/1` apex indicator `inZ` from `zList[0 .. zCnt - 1]` via `markSliceFold`. -/
public lemma markSliceFold_zList_spec {nG zCnt : ℕ} {Z : Finset ℕ} {zList : List ℕ}
    (hcard : Z.card = zCnt)
    (hmem : ∀ i : Fin zCnt, zList.getD i.1 0 ∈ Z)
    (hinj : Function.Injective (fun i : Fin zCnt => zList.getD i.1 0)) :
    let inZ := markSliceFold zList 0 1 (List.replicate nG 0) zCnt
    inZ.length = nG ∧
    (∀ v < nG, inZ.getD v 0 ≤ 1) ∧
    (∀ v < nG, inZ.getD v 0 = 0 ↔ v ∉ Z) := by
  intro inZ
  have hlen : inZ.length = nG := by
    simpa [inZ] using markSliceFold_length zList 0 1 (List.replicate nG 0) zCnt
  have hsurj : ∀ v ∈ Z, ∃ t < zCnt, zList.getD t 0 = v := by
    let f : Fin zCnt → ℕ := fun i => zList.getD i.1 0
    have hsub : Finset.univ.image f ⊆ Z := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hmem i
    have hcard_eq : (Finset.univ.image f).card = Z.card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hcard]
    have heq : Finset.univ.image f = Z := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    intro v hv; rw [← heq] at hv; rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact ⟨i.1, i.2, rfl⟩
  refine ⟨hlen, fun v hv => ?_, fun v hv => ?_⟩
  · dsimp only [inZ]
    rw [markSliceFold_getD zList 0 1 (List.replicate nG 0) zCnt v (by simp [hv])]
    split_ifs
    · exact le_rfl
    · rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]; exact Nat.zero_le 1
  · dsimp only [inZ]
    rw [markSliceFold_getD zList 0 1 (List.replicate nG 0) zCnt v (by simp [hv])]
    have hrep : (List.replicate nG 0).getD v 0 = 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]
    by_cases hex : ∃ t < zCnt, zList.getD (0 + t) 0 = v
    · rw [ite_eq_left hex]
      rcases hex with ⟨t, ht, htv⟩; rw [Nat.zero_add] at htv
      have hvZ : v ∈ Z := htv ▸ hmem ⟨t, ht⟩
      exact ⟨fun h => absurd h Nat.one_ne_zero, fun h => (h hvZ).elim⟩
    · rw [ite_eq_right hex, hrep]
      refine ⟨fun _ hvZ => ?_, fun _ => rfl⟩
      rcases hsurj v hvZ with ⟨t, ht, htv⟩; exact hex ⟨t, ht, by simpa using htv⟩

/-! ## 2. Phase-3 Sphere-Rendition Output Bridges -/

public lemma mapLookup_lab_eq_filterMap (M : NodeMap) (C : List (Fin M.F))
    (hsome : ∀ c ∈ C, ∃ v, M.lab c = some v) :
    (C.map Fin.val).map (fun x => (nodeMapLabTable M).getD x 0) = C.filterMap M.lab := by
  induction C with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨v, hv⟩ := hsome c List.mem_cons_self
    simp only [List.map_cons, List.filterMap_cons, hv]
    congr 1
    · rw [List.getD_eq_getElem _ _ (by rw [nodeMapLabTable_length]; exact c.2)]
      simp [nodeMapLabTable, hv]
    · exact ih (fun x hx => hsome x (List.mem_cons_of_mem c hx))

public lemma mapLookup_otn_eq_map_fin (M : NodeMap) (C' : List (Fin M.F)) (side : List ℕ)
    (Γ : List (Fin M.F)) (f_def : Fin (concretePeelMap M C' (keptFlagsBySide M.toMap side)).F)
    (hmem : ∀ c ∈ Γ, c ∈ keptFlagsBySide M.toMap side) :
    let kept := keptFlagsBySide M.toMap side
    let M' := concretePeelMap M C' kept
    (Γ.map Fin.val).map (fun x => (oldToNewTable M.toMap side).getD x 0) =
      (Γ.map fun c => let idx := kept.idxOf c; if h : idx < M'.F then ⟨idx, h⟩ else f_def).map Fin.val := by
  intro kept M'
  simp only [List.map_map]
  apply List.map_congr_left
  intro c hc; simp only [Function.comp_apply]
  have hck : c ∈ kept := hmem c hc
  have hlt : kept.idxOf c < M'.F := List.idxOf_lt_length_of_mem hck
  rw [oldToNewTable_getD_eq M.toMap side c hck, dite_eq_left hlt]

public lemma filterCellsPref_eq_keptSphIdxs {M₀ : BaseMap} {cells : List Cell} {center : ℕ}
    {M_fin : NodeMap} (shrunk : Fin cells.length → Fin M_fin.F)
    (hsh : ∀ i : Fin cells.length, (shrunk i).1 = diskRefineShrunk M₀ cells center i.1)
    (side : List ℕ) :
    filterCellsPref (cShrunkPref M₀ cells center cells.length) side cells.length =
      ((List.finRange cells.length).filter fun i => side.getD (shrunk i).1 0 == 1).map Fin.val := by
  have hr : List.range cells.length = (List.finRange cells.length).map Fin.val := by
    apply List.ext_getElem <;> simp
  unfold filterCellsPref; rw [hr, List.filter_map]; congr 1
  apply List.filter_congr; intro i _; simp only [Function.comp_apply]
  have hg : (cShrunkPref M₀ cells center cells.length).getD i.1 0 = (shrunk i).1 := by
    rw [List.getD_eq_getElem _ _ (by simp [cShrunkPref, i.2])]; simp [cShrunkPref, hsh i]
  rw [hg]; by_cases h : side.getD (shrunk i).1 0 = 1
  · simp only [h, decide_true, beq_self_eq_true]
  · simp only [h, decide_false]; exact (beq_eq_false_iff_ne.mpr h).symm

public lemma mapFacesPref_getD_eq_cellFace1 {M₀ : BaseMap} {cells : List Cell} {center : ℕ}
    {M_fin : NodeMap} (C' : List (Fin M_fin.F)) (side : List ℕ)
    (shrunk : Fin cells.length → Fin M_fin.F)
    (hsh : ∀ i : Fin cells.length, (shrunk i).1 = diskRefineShrunk M₀ cells center i.1)
    (f_e : Fin (concretePeelMap M_fin C' (keptFlagsBySide M_fin.toMap side)).F)
    (i : Fin cells.length) (hi : shrunk i ∈ keptFlagsBySide M_fin.toMap side) :
    (mapFacesPref (cShrunkPref M₀ cells center cells.length) (oldToNewTable M_fin.toMap side) cells.length).getD i.1 0 =
      (let idx := (keptFlagsBySide M_fin.toMap side).idxOf (shrunk i)
       if h : idx < (concretePeelMap M_fin C' (keptFlagsBySide M_fin.toMap side)).F then ⟨idx, h⟩ else f_e).1 := by
  have hg : (cShrunkPref M₀ cells center cells.length).getD i.1 0 = (shrunk i).1 := by
    rw [List.getD_eq_getElem _ _ (by simp [cShrunkPref, i.2])]; simp [cShrunkPref, hsh i]
  rw [List.getD_eq_getElem _ _ (by simp [mapFacesPref, i.2])]
  simp only [mapFacesPref, List.getElem_map, List.getElem_range, hg]
  have hlt : (keptFlagsBySide M_fin.toMap side).idxOf (shrunk i) <
      (concretePeelMap M_fin C' (keptFlagsBySide M_fin.toMap side)).F := List.idxOf_lt_length_of_mem hi
  rw [oldToNewTable_getD_eq M_fin.toMap side (shrunk i) hi, dite_eq_left hlt]

public lemma sphereEdgesOwner_spec {G : Graph} {R0 : Rendition} {compEdgeToG : List ℕ}
    {keptSphIdxs0 : List (Fin R0.cells.length)}
    (hnd : keptSphIdxs0.Nodup)
    (hdisj : ∀ i j : Fin R0.cells.length, i ≠ j → ∀ e ∈ R0.cells[i].edges, e ∉ R0.cells[j].edges)
    (hinj : ∀ j₁ j₂, (∃ i ∈ keptSphIdxs0, j₁ ∈ R0.cells[i].edges) →
      (∃ i ∈ keptSphIdxs0, j₂ ∈ R0.cells[i].edges) →
      compEdgeToG.getD j₁ 0 = compEdgeToG.getD j₂ 0 → j₁ = j₂)
    (fE : ℕ → List ℕ) (hfE : ∀ i : Fin R0.cells.length, fE i.1 = R0.cells[i].edges) :
    let ow := markCellsMappedFold (keptSphIdxs0.map Fin.val) fE compEdgeToG 1
      (List.replicate G.m 0) keptSphIdxs0.length
    (∀ e < G.m, ow.getD e 0 = 0 ↔
      ∀ i ∈ keptSphIdxs0, ∀ j ∈ R0.cells[i].edges, compEdgeToG.getD j 0 ≠ e) ∧
    (∀ t (ht : t < keptSphIdxs0.length), ∀ e < G.m,
      ow.getD e 0 = t + 1 ↔ ∃ j ∈ R0.cells[keptSphIdxs0[t]'ht].edges, compEdgeToG.getD j 0 = e) := by
  intro ow
  have hlen_m : (keptSphIdxs0.map Fin.val).length = keptSphIdxs0.length := List.length_map _
  have hgt : ∀ s (hs : s < keptSphIdxs0.length), (keptSphIdxs0.map Fin.val).getD s 0 = (keptSphIdxs0[s]'hs).1 :=
    fun s hs => by rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_map]
  have hdisj_t : ∀ t₁ t₂, t₁ < (keptSphIdxs0.map Fin.val).length → t₂ < (keptSphIdxs0.map Fin.val).length → t₁ ≠ t₂ →
      ∀ j₁ ∈ fE ((keptSphIdxs0.map Fin.val).getD t₁ 0),
      ∀ j₂ ∈ fE ((keptSphIdxs0.map Fin.val).getD t₂ 0),
        compEdgeToG.getD j₁ 0 ≠ compEdgeToG.getD j₂ 0 := by
    intro t₁ t₂ ht₁ ht₂ hne j₁ hj₁ j₂ hj₂ heq
    rw [hlen_m] at ht₁ ht₂; rw [hgt t₁ ht₁, hfE] at hj₁; rw [hgt t₂ ht₂, hfE] at hj₂
    have hj_eq := hinj j₁ j₂ ⟨_, List.getElem_mem ht₁, hj₁⟩ ⟨_, List.getElem_mem ht₂, hj₂⟩ heq
    subst hj_eq
    have hi_ne : keptSphIdxs0[t₁]'ht₁ ≠ keptSphIdxs0[t₂]'ht₂ := fun h =>
      hne (congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨t₁, ht₁⟩) (a₂ := ⟨t₂, ht₂⟩) h))
    exact hdisj _ _ hi_ne j₁ hj₁ hj₂
  have hspec := markCellsMappedFold_getD_disj (keptSphIdxs0.map Fin.val) fE compEdgeToG 1
    (List.replicate G.m 0) hdisj_t keptSphIdxs0.length (by wr_omega)
  have hrep0 : ∀ e < G.m, (List.replicate G.m 0).getD e 0 = 0 := fun e he => by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact he), List.getElem_replicate]
  refine ⟨fun e he => ?_, fun t ht e he => ?_⟩
  · obtain ⟨hN, hY⟩ := hspec e (by simp [he])
    constructor
    · intro h0 i hi j hj hje
      rcases List.mem_iff_getElem.mp hi with ⟨t, ht, rfl⟩
      have h1 := hY t ht ⟨j, by rw [hgt t ht, hfE]; exact hj, hje⟩
      change ow.getD e 0 = 1 + t at h1; wr_omega
    · intro hall
      have h0 := hN (fun t ht j hj => by rw [hgt t ht, hfE] at hj; exact hall _ (List.getElem_mem ht) j hj)
      exact h0.trans (hrep0 e he)
  · obtain ⟨hN, hY⟩ := hspec e (by simp [he])
    constructor
    · intro ht1
      by_contra hno; push Not at hno
      by_cases hex : ∃ s < keptSphIdxs0.length, ∃ j ∈ fE ((keptSphIdxs0.map Fin.val).getD s 0), compEdgeToG.getD j 0 = e
      · rcases hex with ⟨s, hs, j, hj, hje⟩
        have h1 := hY s hs ⟨j, hj, hje⟩
        change ow.getD e 0 = 1 + s at h1
        have hst : s = t := by wr_omega
        subst hst; rw [hgt s hs, hfE] at hj; exact hno j hj hje
      · push Not at hex
        have h0 : ow.getD e 0 = 0 := (hN hex).trans (hrep0 e he)
        wr_omega
    · intro ⟨j, hj, hje⟩
      have h1 := hY t ht ⟨j, by rw [hgt t ht, hfE]; exact hj, hje⟩
      change ow.getD e 0 = 1 + t at h1; wr_omega

private lemma nodeMapLabTable_mem_iff (M : NodeMap) (hsome : ∀ z : Fin M.F, ∃ v, M.lab z = some v) (v : ℕ) :
    (∃ t < (nodeMapLabTable M).length, (nodeMapLabTable M).getD (0 + t) 0 = v) ↔ M.IsNode v := by
  rw [nodeMapLabTable_length]
  constructor
  · rintro ⟨t, ht, htv⟩
    have hget : (nodeMapLabTable M).getD (0 + t) 0 = (M.lab ⟨t, ht⟩).getD 0 := by
      rw [Nat.zero_add, List.getD_eq_getElem _ _ (by rw [nodeMapLabTable_length]; exact ht)]
      simp [nodeMapLabTable]
    rw [hget] at htv
    obtain ⟨u, hu⟩ := hsome ⟨t, ht⟩
    rw [hu] at htv; exact ⟨⟨t, ht⟩, htv ▸ hu⟩
  · rintro ⟨z, hz⟩
    refine ⟨z.1, z.2, ?_⟩
    rw [Nat.zero_add, List.getD_eq_getElem _ _ (by rw [nodeMapLabTable_length]; exact z.2)]
    simp [nodeMapLabTable, hz]

private lemma mem_iff_exists_getD (xs : List ℕ) (v : ℕ) :
    (∃ t < xs.length, xs.getD (0 + t) 0 = v) ↔ v ∈ xs := by
  constructor
  · rintro ⟨t, ht, rfl⟩; rw [Nat.zero_add, List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
  · intro h; rcases List.mem_iff_getElem.mp h with ⟨t, ht, rfl⟩
    exact ⟨t, ht, by rw [Nat.zero_add, List.getD_eq_getElem _ _ ht]⟩

private lemma exists_cell_verts_iff {R0 : Rendition} (idxs : List (Fin R0.cells.length))
    (fV : ℕ → List ℕ) (hfV : ∀ i : Fin R0.cells.length, fV i.1 = R0.cells[i].verts) (v : ℕ) :
    (∃ t < (idxs.map Fin.val).length, v ∈ fV ((idxs.map Fin.val).getD t 0)) ↔
      ∃ i ∈ idxs, v ∈ R0.cells[i].verts := by
  simp only [List.length_map]
  constructor
  · rintro ⟨t, ht, hvt⟩; rw [List.getD_eq_getElem _ _ (by simp [ht]), List.getElem_map, hfV] at hvt
    exact ⟨idxs[t]'ht, List.getElem_mem ht, hvt⟩
  · rintro ⟨i, hi, hvi⟩; rcases List.mem_iff_getElem.mp hi with ⟨t, ht, rfl⟩
    exact ⟨t, ht, by rw [List.getD_eq_getElem _ _ (by simp [ht]), List.getElem_map, hfV]; exact hvi⟩

private lemma markSlice_rep0_eq (xs : List ℕ) (n v : ℕ) (hv : v < n) :
    (markSliceFold xs 0 1 (List.replicate n 0) xs.length).getD v 0 = if v ∈ xs then 1 else 0 := by
  rw [markSliceFold_getD xs 0 1 (List.replicate n 0) xs.length v (by simp [hv])]
  by_cases h : v ∈ xs
  · rw [ite_eq_left ((mem_iff_exists_getD xs v).mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun hx => h ((mem_iff_exists_getD xs v).mp hx)), ite_eq_right h,
        List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]

public lemma sphereMarkVerts_spec {M_sph : NodeMap} {R0 : Rendition}
    {Ω_e : List ℕ} {keptSphIdxs0 : List (Fin R0.cells.length)} {nG : ℕ}
    (hsome : ∀ z : Fin M_sph.F, ∃ v, M_sph.lab z = some v)
    (fV : ℕ → List ℕ) (hfV : ∀ i : Fin R0.cells.length, fV i.1 = R0.cells[i].verts) :
    let inp : SphereMarkVertsInput := ⟨Ω_e, nodeMapLabTable M_sph, keptSphIdxs0.map Fin.val, R0.cells.length, nG, fV⟩
    (∀ v < nG, (sphereOmMark inp).getD v 0 ≠ 0 ↔ v ∈ Ω_e) ∧
    (∀ v < nG, (sphereVMark inp).getD v 0 ≠ 0 ↔ M_sph.IsNode v ∨ ∃ i ∈ keptSphIdxs0, v ∈ R0.cells[i].verts) := by
  intro inp
  refine ⟨fun v hv => by
      dsimp only [sphereOmMark, inp]; rw [markSlice_rep0_eq Ω_e nG v hv]; split_ifs with h <;> simp [h],
    fun v hv => ?_⟩
  dsimp only [sphereVMark, inp]
  have hl1 : (markSliceFold (nodeMapLabTable M_sph) 0 1 (List.replicate nG 0) (nodeMapLabTable M_sph).length).length = nG := by
    rw [markSliceFold_length, List.length_replicate]
  rw [markCellsFold_getD _ _ _ _ v (by rw [hl1]; exact hv),
      markSlice_rep0_eq _ nG v hv]
  have hcell := exists_cell_verts_iff keptSphIdxs0 fV hfV v
  have hnode : v ∈ nodeMapLabTable M_sph ↔ M_sph.IsNode v :=
    (mem_iff_exists_getD _ v).symm.trans (nodeMapLabTable_mem_iff M_sph hsome v)
  by_cases hc : ∃ t < (keptSphIdxs0.map Fin.val).length, v ∈ fV ((keptSphIdxs0.map Fin.val).getD t 0)
  · rw [ite_eq_left hc]; exact ⟨fun _ => Or.inr (hcell.mp hc), fun _ => Nat.one_ne_zero⟩
  · rw [ite_eq_right hc]; by_cases hn : v ∈ nodeMapLabTable M_sph
    · rw [ite_eq_left hn]; exact ⟨fun _ => Or.inl (hnode.mp hn), fun _ => Nat.one_ne_zero⟩
    · rw [ite_eq_right hn]
      exact ⟨fun h0 => absurd rfl h0, fun hor => by
        rcases hor with h | h; exact (hn (hnode.mpr h)).elim; exact (hc (hcell.mpr h)).elim⟩

public lemma emitSphOrd_eq_Rsph_encode (G : Graph) (Z : Finset ℕ) [DecidablePred (· ∈ Z)]
    (M_sph : NodeMap) (f_e : Fin M_sph.F) (Ω_e : List ℕ) (R0 : Rendition) (compEdgeToG : List ℕ)
    (keptSphIdxs0 : List (Fin R0.cells.length)) (cellFace₁0 : Fin R0.cells.length → Fin M_sph.F)
    (fP fV fE : ℕ → List ℕ) (cf1 : List ℕ)
    (hfP : ∀ i : Fin R0.cells.length, fP i.1 = R0.cells[i].ports)
    (hfV : ∀ i : Fin R0.cells.length, fV i.1 = R0.cells[i].verts)
    (hfE : ∀ t (ht : t < keptSphIdxs0.length), fE t = (concreteSphereOrdCell G R0 compEdgeToG cellFace₁0 (keptSphIdxs0[t]'ht)).edges)
    (hcf : ∀ i ∈ keptSphIdxs0, cf1.getD i.1 0 = (cellFace₁0 i).1) :
    let R_sph := concreteSphereRend G Z M_sph f_e Ω_e R0 compEdgeToG keptSphIdxs0 cellFace₁0
    let c_e := concreteSphereCenterCell G Z M_sph f_e Ω_e R0 compEdgeToG keptSphIdxs0
    let inp : EmitSphOrdInput := ⟨keptSphIdxs0.map Fin.val, R0.cells.length, fP, fV, fE, cf1,
      M_sph.encode ++ (keptSphIdxs0.length + 1) :: c_e.encode, 0⟩
    (M_sph.encode ++ (keptSphIdxs0.length + 1) :: c_e.encode) ++ inp.encoded keptSphIdxs0.length = R_sph.encode := by
  intro R_sph c_e inp
  have hcells : (List.range keptSphIdxs0.length).map inp.mkCell =
      keptSphIdxs0.map (concreteSphereOrdCell G R0 compEdgeToG cellFace₁0) := by
    apply List.ext_getElem; · simp
    · intro t ht1 _
      have ht : t < keptSphIdxs0.length := by simpa using ht1
      simp only [List.getElem_map, List.getElem_range, EmitSphOrdInput.mkCell, inp, concreteSphereOrdCell]
      have hgt : (keptSphIdxs0.map Fin.val).getD t 0 = (keptSphIdxs0[t]'ht).1 := by
        rw [List.getD_eq_getElem _ _ (by simp [ht]), List.getElem_map]
      rw [hgt, hfP, hfV, hfE t ht, hcf _ (List.getElem_mem ht)]; rfl
  simp only [EmitSphOrdInput.encoded, hcells, R_sph, c_e, concreteSphereRend, SurfaceRendition.encode,
    List.length_cons, List.length_map, List.flatMap_cons, List.append_assoc, List.cons_append]

/-! ## 3. Phase-4 Working-Cylinder Output Bridges -/

public lemma filterSubCellsPref_eq_annIdxs {nC : ℕ} (keptSphIdxs0 : List (Fin nC))
    {F : ℕ} (cellFace₁0 : Fin nC → Fin F) (cf1 side₂ : List ℕ)
    (hcf : ∀ i ∈ keptSphIdxs0, cf1.getD i.1 0 = (cellFace₁0 i).1) :
    filterSubCellsPref (keptSphIdxs0.map Fin.val) cf1 side₂ keptSphIdxs0.length =
      (keptSphIdxs0.filter fun i => side₂.getD (cellFace₁0 i).1 0 == 1).map Fin.val := by
  unfold filterSubCellsPref
  rw [show (keptSphIdxs0.map Fin.val).take keptSphIdxs0.length = keptSphIdxs0.map Fin.val from
    List.take_of_length_le (by simp), List.filter_map]
  congr 1; apply List.filter_congr; intro i hi
  simp only [Function.comp_apply, hcf i hi]
  by_cases h : side₂.getD (cellFace₁0 i).1 0 = 1
  · simp only [h, decide_true, beq_self_eq_true]
  · simp only [h, decide_false]; exact (beq_eq_false_iff_ne.mpr h).symm

public lemma mapSubFacesFold_getD_eq_cellFace2 {nC : ℕ} (keptSphIdxs0 : List (Fin nC))
    {M_sph : NodeMap} (C' : List (Fin M_sph.F)) (side₂ : List ℕ)
    (cellFace₁0 : Fin nC → Fin M_sph.F) (cf1 : List ℕ)
    (hcf : ∀ i ∈ keptSphIdxs0, cf1.getD i.1 0 = (cellFace₁0 i).1)
    (f_work : Fin (concretePeelMap M_sph C' (keptFlagsBySide M_sph.toMap side₂)).F)
    (i : Fin nC) (hi : i ∈ keptSphIdxs0) (hk : cellFace₁0 i ∈ keptFlagsBySide M_sph.toMap side₂) :
    (mapSubFacesFold (keptSphIdxs0.map Fin.val) cf1 (oldToNewTable M_sph.toMap side₂) nC keptSphIdxs0.length).getD i.1 0 =
      (let idx := (keptFlagsBySide M_sph.toMap side₂).idxOf (cellFace₁0 i)
       if h : idx < (concretePeelMap M_sph C' (keptFlagsBySide M_sph.toMap side₂)).F then ⟨idx, h⟩ else f_work).1 := by
  rcases List.mem_iff_getElem.mp hi with ⟨t, ht, rfl⟩
  have hgt : (keptSphIdxs0.map Fin.val).getD t 0 = (keptSphIdxs0[t]'ht).1 := by
    rw [List.getD_eq_getElem _ _ (by simp [ht]), List.getElem_map]
  have h1 := mapSubFacesFold_getD (keptSphIdxs0.map Fin.val) cf1 (oldToNewTable M_sph.toMap side₂) nC
    (fun x hx => by rcases List.mem_map.mp hx with ⟨j, _, rfl⟩; exact j.2)
    keptSphIdxs0.length (by simp) t ht
  rw [hgt] at h1
  have hlt : (keptFlagsBySide M_sph.toMap side₂).idxOf (cellFace₁0 (keptSphIdxs0[t]'ht)) <
      (concretePeelMap M_sph C' (keptFlagsBySide M_sph.toMap side₂)).F := List.idxOf_lt_length_of_mem hk
  rw [h1, hcf _ (List.getElem_mem ht), oldToNewTable_getD_eq M_sph.toMap side₂ _ hk, dite_eq_left hlt]

public lemma workVertsPref_eq_concrete (G : Graph) (Z : Finset ℕ) [DecidablePred (· ∈ Z)]
    (M_work0 : NodeMap) (c_e : Cell) (R0 : Rendition) (annIdxs0 : List (Fin R0.cells.length))
    (inZ : List ℕ) (hZ : ∀ v < G.n, inZ.getD v 0 = 0 ↔ v ∉ Z)
    (hsome : ∀ z : Fin M_work0.F, ∃ v, M_work0.lab z = some v)
    (fV : ℕ → List ℕ) (hfV : ∀ i : Fin R0.cells.length, fV i.1 = R0.cells[i].verts) :
    let inp : WorkMarkVertsInput := ⟨nodeMapLabTable M_work0, c_e.verts, annIdxs0.map Fin.val, R0.cells.length, G.n, fV⟩
    workVertsPref inZ (workVMarkList inp) G.n = concreteVsWork G Z M_work0 c_e R0 annIdxs0 := by
  classical
  intro inp
  unfold workVertsPref concreteVsWork
  apply List.filter_congr; intro v hv
  have hvlt : v < G.n := List.mem_range.mp hv
  simp only [decide_eq_decide]
  rw [hZ v hvlt]; refine and_congr Iff.rfl ?_
  dsimp only [workVMarkList, inp]
  have hl1 : (markSliceFold (nodeMapLabTable M_work0) 0 1 (List.replicate G.n 0) (nodeMapLabTable M_work0).length).length = G.n := by
    rw [markSliceFold_length, List.length_replicate]
  have hl2 : (markSliceFold c_e.verts 0 1 (markSliceFold (nodeMapLabTable M_work0) 0 1 (List.replicate G.n 0) (nodeMapLabTable M_work0).length) c_e.verts.length).length = G.n := by
    rw [markSliceFold_length, hl1]
  rw [markCellsFold_getD _ _ _ _ v (by rw [hl2]; exact hvlt),
      markSliceFold_getD c_e.verts 0 1 _ _ v (by rw [hl1]; exact hvlt),
      markSlice_rep0_eq _ G.n v hvlt]
  have hcell := exists_cell_verts_iff annIdxs0 fV hfV v
  have hce := mem_iff_exists_getD c_e.verts v
  have hnd : v ∈ nodeMapLabTable M_work0 ↔ M_work0.IsNode v :=
    (mem_iff_exists_getD _ v).symm.trans (nodeMapLabTable_mem_iff M_work0 hsome v)
  by_cases h1 : ∃ t < (annIdxs0.map Fin.val).length, v ∈ fV ((annIdxs0.map Fin.val).getD t 0)
  · rw [ite_eq_left h1]; exact ⟨fun _ => Or.inr (Or.inr (hcell.mp h1)), fun _ => Nat.one_ne_zero⟩
  · rw [ite_eq_right h1]
    by_cases h2 : ∃ t < c_e.verts.length, c_e.verts.getD (0 + t) 0 = v
    · rw [ite_eq_left h2]; exact ⟨fun _ => Or.inr (Or.inl (hce.mp h2)), fun _ => Nat.one_ne_zero⟩
    · rw [ite_eq_right h2]
      by_cases h3 : v ∈ nodeMapLabTable M_work0
      · rw [ite_eq_left h3]; exact ⟨fun _ => Or.inl (hnd.mp h3), fun _ => Nat.one_ne_zero⟩
      · rw [ite_eq_right h3]
        exact ⟨fun h0 => absurd rfl h0, fun hor => by
          rcases hor with h | h | h
          · exact (h3 (hnd.mpr h)).elim
          · exact (h2 (hce.mpr h)).elim
          · exact (h1 (hcell.mpr h)).elim⟩

public lemma workEdges_bridge (G : Graph) (c_e : Cell) (R0 : Rendition) (compEdgeToG : List ℕ)
    (annIdxs0 : List (Fin R0.cells.length))
    (hnd : annIdxs0.Nodup)
    (hce_disj : ∀ e ∈ c_e.edges, ∀ i ∈ annIdxs0, ∀ j ∈ R0.cells[i].edges, compEdgeToG.getD j 0 ≠ e)
    (hdisj : ∀ i j : Fin R0.cells.length, i ≠ j → ∀ e ∈ R0.cells[i].edges, e ∉ R0.cells[j].edges)
    (hinj : ∀ j₁ j₂, (∃ i ∈ annIdxs0, j₁ ∈ R0.cells[i].edges) →
      (∃ i ∈ annIdxs0, j₂ ∈ R0.cells[i].edges) →
      compEdgeToG.getD j₁ 0 = compEdgeToG.getD j₂ 0 → j₁ = j₂)
    (fE : ℕ → List ℕ) (hfE : ∀ i : Fin R0.cells.length, fE i.1 = R0.cells[i].edges) :
    let inp : WorkMarkEdgesInput := ⟨c_e.edges, annIdxs0.map Fin.val, R0.cells.length, G.m, fE, compEdgeToG⟩
    let wOw := workEOwnerList inp
    let edges_work := concreteEdgesWork G c_e R0 compEdgeToG annIdxs0
    let ewOw := workEdgeOwners wOw G.m
    (∀ e < G.m, wOw.getD e 0 ≤ annIdxs0.length + 1) ∧
    workEdgesPref wOw G.m = edges_work.map Fin.val ∧
    bucketList ewOw edges_work.length 0 =
      ((List.finRange edges_work.length).filter fun k =>
        @decide ((edges_work[k]).1 ∈ c_e.edges) (Classical.propDecidable _)).map Fin.val ∧
    (∀ t (ht : t < annIdxs0.length),
      bucketList ewOw edges_work.length (t + 1) =
        ((List.finRange edges_work.length).filter fun k =>
          @decide (∃ j ∈ R0.cells[annIdxs0[t]'ht].edges, compEdgeToG.getD j 0 = (edges_work[k]).1)
            (Classical.propDecidable _)).map Fin.val) := by
  classical
  intro inp wOw edges_work ewOw
  have hlen_m : (annIdxs0.map Fin.val).length = annIdxs0.length := List.length_map _
  have hgt : ∀ s (hs : s < annIdxs0.length), (annIdxs0.map Fin.val).getD s 0 = (annIdxs0[s]'hs).1 :=
    fun s hs => by rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_map]
  have hdisj_t : ∀ t₁ t₂, t₁ < (annIdxs0.map Fin.val).length → t₂ < (annIdxs0.map Fin.val).length → t₁ ≠ t₂ →
      ∀ j₁ ∈ fE ((annIdxs0.map Fin.val).getD t₁ 0),
      ∀ j₂ ∈ fE ((annIdxs0.map Fin.val).getD t₂ 0),
        compEdgeToG.getD j₁ 0 ≠ compEdgeToG.getD j₂ 0 := by
    intro t₁ t₂ ht₁ ht₂ hne j₁ hj₁ j₂ hj₂ heq
    rw [hlen_m] at ht₁ ht₂; rw [hgt t₁ ht₁, hfE] at hj₁; rw [hgt t₂ ht₂, hfE] at hj₂
    have hj_eq := hinj j₁ j₂ ⟨_, List.getElem_mem ht₁, hj₁⟩ ⟨_, List.getElem_mem ht₂, hj₂⟩ heq
    subst hj_eq
    have hi_ne : annIdxs0[t₁]'ht₁ ≠ annIdxs0[t₂]'ht₂ := fun h =>
      hne (congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨t₁, ht₁⟩) (a₂ := ⟨t₂, ht₂⟩) h))
    exact hdisj _ _ hi_ne j₁ hj₁ hj₂
  let e1 := markSliceFold c_e.edges 0 1 (List.replicate G.m 0) c_e.edges.length
  have he1_len : e1.length = G.m := by rw [markSliceFold_length, List.length_replicate]
  have he1_val : ∀ e < G.m, e1.getD e 0 = if e ∈ c_e.edges then 1 else 0 :=
    fun e he => markSlice_rep0_eq c_e.edges G.m e he
  have hspec := markCellsMappedFold_getD_disj (annIdxs0.map Fin.val) fE compEdgeToG 2 e1 hdisj_t
    annIdxs0.length (by wr_omega)
  have hwOw_eq : wOw = markCellsMappedFold (annIdxs0.map Fin.val) fE compEdgeToG 2 e1 annIdxs0.length := by
    simp [wOw, workEOwnerList, inp, e1]
  have how_char : ∀ e < G.m,
      wOw.getD e 0 ≤ annIdxs0.length + 1 ∧
      (wOw.getD e 0 = 1 ↔ e ∈ c_e.edges) ∧
      (∀ t (ht : t < annIdxs0.length), wOw.getD e 0 = t + 2 ↔
        ∃ j ∈ R0.cells[annIdxs0[t]'ht].edges, compEdgeToG.getD j 0 = e) ∧
      (wOw.getD e 0 ≠ 0 ↔ e ∈ c_e.edges ∨ ∃ i ∈ annIdxs0, ∃ j ∈ R0.cells[i].edges, compEdgeToG.getD j 0 = e) := by
    intro e he
    obtain ⟨hN, hY⟩ := hspec e (by rw [he1_len]; exact he)
    by_cases hex : ∃ t, ∃ ht : t < annIdxs0.length, ∃ j ∈ R0.cells[annIdxs0[t]'ht].edges, compEdgeToG.getD j 0 = e
    · rcases hex with ⟨t₀, ht₀, j₀, hj₀, hje₀⟩
      have hval : wOw.getD e 0 = 2 + t₀ := by
        rw [hwOw_eq]; exact hY t₀ ht₀ ⟨j₀, by rw [hgt t₀ ht₀, hfE]; exact hj₀, hje₀⟩
      have hnot_ce : e ∉ c_e.edges := fun hce => hce_disj e hce _ (List.getElem_mem ht₀) j₀ hj₀ hje₀
      refine ⟨by wr_omega, ⟨fun h => by wr_omega, fun h => (hnot_ce h).elim⟩, fun t ht => ?_,
        ⟨fun _ => Or.inr ⟨_, List.getElem_mem ht₀, j₀, hj₀, hje₀⟩, fun _ => by wr_omega⟩⟩
      constructor
      · intro heq; have hte : t = t₀ := by wr_omega
        subst hte; exact ⟨j₀, hj₀, hje₀⟩
      · rintro ⟨j, hj, hje⟩
        have hval2 : wOw.getD e 0 = 2 + t := by
          rw [hwOw_eq]; exact hY t ht ⟨j, by rw [hgt t ht, hfE]; exact hj, hje⟩
        wr_omega
    · push Not at hex
      have hval : wOw.getD e 0 = if e ∈ c_e.edges then 1 else 0 := by
        have h0 : wOw.getD e 0 = e1.getD e 0 := by
          rw [hwOw_eq]; exact hN (fun t ht j hj => by rw [hgt t ht, hfE] at hj; exact hex t ht j hj)
        exact h0.trans (he1_val e he)
      refine ⟨by rw [hval]; split_ifs <;> wr_omega,
        by rw [hval]; by_cases hce : e ∈ c_e.edges <;> simp [hce],
        fun t ht => ⟨fun h => by rw [hval] at h; by_cases hce : e ∈ c_e.edges <;> simp [hce] at h,
          fun ⟨j, hj, hje⟩ => (hex t ht j hj hje).elim⟩, ?_⟩
      rw [hval]
      by_cases hce : e ∈ c_e.edges
      · simp [hce]
      · simp only [hce, ↓reduceIte, ne_eq, not_true_eq_false, false_or, false_iff, not_exists]
        rintro i ⟨hi, j, hj, hje⟩; rcases List.mem_iff_getElem.mp hi with ⟨t, ht, rfl⟩; exact hex t ht j hj hje
  have hwe_eq : workEdgesPref wOw G.m = edges_work.map Fin.val := by
    have hr : List.range G.m = (List.finRange G.m).map Fin.val := by apply List.ext_getElem <;> simp
    dsimp only [edges_work]; unfold workEdgesPref concreteEdgesWork; rw [hr, List.filter_map]; congr 1
    apply List.filter_congr; intro e _; simp only [Function.comp_apply, decide_eq_decide]
    exact (how_char e.1 e.2).2.2.2
  have hew_len : ewOw.length = edges_work.length := by simp [ewOw, workEdgeOwners, hwe_eq]
  have hew_get : ∀ k (hk : k < edges_work.length), ewOw.getD k 0 = wOw.getD (edges_work[k]'hk).1 0 := fun k hk => by
    rw [List.getD_eq_getElem _ _ (by rw [hew_len]; exact hk)]; simp [ewOw, workEdgeOwners, hwe_eq]
  have hbk_eq : ∀ (val : ℕ) (P : Fin G.m → Prop) (inst : DecidablePred P),
      (∀ e : Fin G.m, wOw.getD e.1 0 = val + 1 ↔ P e) →
      bucketList ewOw edges_work.length val =
        ((List.finRange edges_work.length).filter fun k => @decide (P (edges_work[k])) (inst _)).map Fin.val := by
    intro val P inst hP
    have hr : List.range edges_work.length = (List.finRange edges_work.length).map Fin.val := by
      apply List.ext_getElem <;> simp
    unfold bucketList; rw [hr, List.filter_map]; congr 1
    apply List.filter_congr; intro k _; simp only [Function.comp_apply, hew_get k.1 k.2, decide_eq_decide]
    exact hP (edges_work[k])
  refine ⟨fun e he => (how_char e he).1, hwe_eq, ?_, fun t ht => ?_⟩
  · exact hbk_eq 0 (fun e => e.1 ∈ c_e.edges) (fun _ => Classical.propDecidable _) (fun e => (how_char e.1 e.2).2.1)
  · exact hbk_eq (t + 1) (fun e => ∃ j ∈ R0.cells[annIdxs0[t]'ht].edges, compEdgeToG.getD j 0 = e.1)
      (fun _ => Classical.propDecidable _) (fun e => (how_char e.1 e.2).2.2.1 t ht)

public lemma emitWorkRend_eq_Rwork_encode {G : Graph} (M_work0 : NodeMap)
    (f_work f_e_work : Fin M_work0.F) (Ω_e : List ℕ) (c_e : Cell) (R0 : Rendition)
    (compEdgeToG : List ℕ) (annIdxs0 : List (Fin R0.cells.length))
    (cellFace₂0 : Fin R0.cells.length → Fin M_work0.F)
    (vs_work : List ℕ) (edges_work : List (Fin G.m))
    (vToWork : List ℕ) (hvTW : ∀ v ∈ vs_work, vToWork.getD v 0 = vs_work.idxOf v)
    (hlab_mem : ∀ z : Fin M_work0.F, ∃ v ∈ vs_work, M_work0.lab z = some v)
    (hom_mem : ∀ v ∈ Ω_e, v ∈ vs_work) (hce_mem : ∀ v ∈ c_e.verts, v ∈ vs_work)
    (hcell_mem : ∀ i ∈ annIdxs0, (∀ v ∈ R0.cells[i].ports, v ∈ vs_work) ∧ (∀ v ∈ R0.cells[i].verts, v ∈ vs_work))
    (fP fV fE : ℕ → List ℕ) (cf2 : List ℕ)
    (hfP : ∀ i : Fin R0.cells.length, fP i.1 = R0.cells[i].ports)
    (hfV : ∀ i : Fin R0.cells.length, fV i.1 = R0.cells[i].verts)
    (hfE0 : fE 0 = ((List.finRange edges_work.length).filter fun k =>
      @decide ((edges_work[k]).1 ∈ c_e.edges) (Classical.propDecidable _)).map Fin.val)
    (hfE1 : ∀ t (ht : t < annIdxs0.length), fE (t + 1) =
      ((List.finRange edges_work.length).filter fun k =>
        @decide (∃ j ∈ R0.cells[annIdxs0[t]'ht].edges, compEdgeToG.getD j 0 = (edges_work[k]).1)
          (Classical.propDecidable _)).map Fin.val)
    (hcf2 : ∀ i ∈ annIdxs0, cf2.getD i.1 0 = (cellFace₂0 i).1) :
    let R_work := concreteWorkRend M_work0 f_work f_e_work Ω_e c_e R0 compEdgeToG annIdxs0 cellFace₂0 vs_work edges_work
    let hInp : WorkEmitHeadInput := ⟨M_work0, f_work.1, f_e_work.1, annIdxs0.length, Ω_e, c_e.verts,
      fE 0, vToWork, 0, 0, 0, 0, 0, 0, 0, 0⟩
    let oInp : EmitWorkOrdInput := ⟨annIdxs0.map Fin.val, R0.cells.length, fP, fV, fE, cf2, vToWork, hInp.headPref, 0⟩
    hInp.headPref ++ oInp.encoded annIdxs0.length ++ [0] = R_work.encode := by
  classical
  intro R_work hInp oInp
  have hM_eq : M_work0.relabelNodes (fun v => vToWork.getD v 0) = M_work0.relabelNodes vs_work.idxOf := by
    cases M_work0 with
    | mk toM labM =>
      unfold NodeMap.relabelNodes; dsimp only; congr 1; funext z
      obtain ⟨v, hv, hzv⟩ := hlab_mem z
      dsimp only at hzv; rw [hzv]; exact congrArg some (hvTW v hv)
  have hcen_eq : hInp.centerCell =
      { ports := Ω_e.map vs_work.idxOf, verts := c_e.verts.map vs_work.idxOf,
        edges := fE 0, face := f_e_work.1 } := by
    simp only [WorkEmitHeadInput.centerCell, hInp]
    congr 1
    · exact List.map_congr_left fun v hv => hvTW v (hom_mem v hv)
    · exact List.map_congr_left fun v hv => hvTW v (hce_mem v hv)
  have hcells_eq : (List.range annIdxs0.length).map oInp.mkCell =
      annIdxs0.map (fun i =>
        { ports := R0.cells[i].ports.map vs_work.idxOf
          verts := R0.cells[i].verts.map vs_work.idxOf
          edges := ((List.finRange edges_work.length).filter fun k =>
            @decide (∃ j ∈ R0.cells[i].edges, compEdgeToG.getD j 0 = (edges_work[k]).1)
              (Classical.propDecidable _)).map Fin.val
          face := (cellFace₂0 i).1 }) := by
    apply List.ext_getElem; · simp
    · intro t ht1 _
      have ht : t < annIdxs0.length := by simpa using ht1
      simp only [List.getElem_map, List.getElem_range, EmitWorkOrdInput.mkCell, oInp]
      have hgt : (annIdxs0.map Fin.val).getD t 0 = (annIdxs0[t]'ht).1 := by
        rw [List.getD_eq_getElem _ _ (by simp [ht]), List.getElem_map]
      have hcm := hcell_mem _ (List.getElem_mem ht)
      rw [hgt, hfP, hfV, hfE1 t ht, hcf2 _ (List.getElem_mem ht)]
      congr 1
      · exact List.map_congr_left fun v hv => hvTW v (hcm.1 v hv)
      · exact List.map_congr_left fun v hv => hvTW v (hcm.2 v hv)
  simp only [WorkEmitHeadInput.headPref, EmitWorkOrdInput.encoded, hcen_eq, hcells_eq]
  simp only [hInp, hM_eq, hfE0, R_work, concreteWorkRend, Rendition.encode, List.length_cons,
    List.length_map, List.flatMap_cons, List.append_assoc, List.cons_append]
  have hce_f : (List.finRange edges_work.length).filter (fun k =>
        @decide ((edges_work[k]).1 ∈ c_e.edges) (Classical.propDecidable _)) =
      (List.finRange edges_work.length).filter (fun k => decide ((edges_work[k]).1 ∈ c_e.edges)) :=
    List.filter_congr fun k _ => by simp [decide_eq_decide]
  rw [hce_f]

/-! ## 4. Encoding-Length Upper Bounds for Output Buffers -/

private lemma flatMap_cell_encode_le_sum (cs : List Cell) :
    (cs.flatMap Cell.encode).length =
      (cs.map fun c => c.ports.length).sum + (cs.map fun c => c.verts.length).sum +
      (cs.map fun c => c.edges.length).sum + 4 * cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
      List.length_cons, cell_encode_length, ih]; wr_omega

private lemma sum_filter_le_start {nC : ℕ} (idxs : List (Fin nC)) (hnd : idxs.Nodup)
    (f : ℕ → List ℕ) :
    (idxs.map fun i => (f i.1).length).sum ≤ start f nC := by
  have hsum_range : ∀ k, ((List.range k).map fun i => (f i).length).sum = start f k := fun k => by
    induction k with
    | zero => rfl
    | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
        List.sum_singleton, start_succ]
  have hsub : idxs.map Fin.val ⊆ List.range nC := fun x hx => by
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; exact List.mem_range.mpr i.2
  have hnd' : (idxs.map Fin.val).Nodup := hnd.map Fin.val_injective
  rw [← hsum_range nC]
  have h1 : (idxs.map fun i => (f i.1).length).sum =
      ((idxs.map Fin.val).map fun i => (f i).length).sum := by rw [List.map_map]; rfl
  rw [h1]
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg (s := (idxs.map Fin.val).toFinset)
    (t := (List.range nC).toFinset) (f := fun i => (f i).length)
    (fun x hx => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx)))
    (fun _ _ _ => Nat.zero_le _)
  rwa [List.sum_toFinset _ hnd', List.sum_toFinset _ List.nodup_range] at h2

public lemma Rsph_encode_length_le (G : Graph) (Z : Finset ℕ) [DecidablePred (· ∈ Z)]
    (M_sph : NodeMap) (f_e : Fin M_sph.F) (Ω_e : List ℕ) (R_ind : Rendition) (origV compEdgeToG : List ℕ)
    (keptSphIdxs0 : List (Fin (relabelRendToCompass origV R_ind).cells.length))
    (cellFace₁0 : Fin (relabelRendToCompass origV R_ind).cells.length → Fin M_sph.F)
    (hnd : keptSphIdxs0.Nodup)
    (hF_le : M_sph.F ≤ 4 * R_ind.encode.length)
    (hOm_le : Ω_e.length ≤ G.n)
    (he_disj : ∀ t₁ t₂ (h1 : t₁ < keptSphIdxs0.length) (h2 : t₂ < keptSphIdxs0.length), t₁ ≠ t₂ →
      ∀ e ∈ (concreteSphereOrdCell G (relabelRendToCompass origV R_ind) compEdgeToG cellFace₁0 (keptSphIdxs0[t₁]'h1)).edges,
        e ∉ (concreteSphereOrdCell G (relabelRendToCompass origV R_ind) compEdgeToG cellFace₁0 (keptSphIdxs0[t₂]'h2)).edges) :
    (concreteSphereRend G Z M_sph f_e Ω_e (relabelRendToCompass origV R_ind) compEdgeToG keptSphIdxs0 cellFace₁0).encode.length ≤
      20 * R_ind.encode.length + 2 * G.n + 2 * G.m + 20 := by
  classical
  let R0 := relabelRendToCompass origV R_ind
  have hR0_len : R0.cells.length = R_ind.cells.length := List.length_map _
  obtain ⟨hP_le, hV_le, _⟩ := rendition_start_fields_le_enc origV R_ind
  have hnC_le : 4 * R_ind.cells.length ≤ R_ind.encode.length := rendition_cells_le_enc R_ind
  have hk_le : keptSphIdxs0.length ≤ R_ind.cells.length := by
    rw [← hR0_len, ← List.toFinset_card_of_nodup hnd]
    exact le_trans (Finset.card_le_univ _) (by simp [R0])
  let ordCells := keptSphIdxs0.map (concreteSphereOrdCell G R0 compEdgeToG cellFace₁0)
  have hordP : (ordCells.map fun c => c.ports.length).sum ≤ R_ind.encode.length := by
    have h1 : (ordCells.map fun c => c.ports.length).sum =
        (keptSphIdxs0.map fun i => ((R0.cells.getD i.1 emptyCell).ports).length).sum := by
      simp only [ordCells, List.map_map]; congr 1; apply List.map_congr_left
      intro i _; simp only [Function.comp_apply, concreteSphereOrdCell]; rw [List.getD_eq_getElem _ _ i.2]; rfl
    rw [h1]
    have h2 := sum_filter_le_start keptSphIdxs0 hnd (fun i => (R0.cells.getD i emptyCell).ports)
    exact le_trans h2 (by rw [congrArg (start _) hR0_len]; exact hP_le)
  have hordV : (ordCells.map fun c => c.verts.length).sum ≤ R_ind.encode.length := by
    have h1 : (ordCells.map fun c => c.verts.length).sum =
        (keptSphIdxs0.map fun i => ((R0.cells.getD i.1 emptyCell).verts).length).sum := by
      simp only [ordCells, List.map_map]; congr 1; apply List.map_congr_left
      intro i _; simp only [Function.comp_apply, concreteSphereOrdCell]; rw [List.getD_eq_getElem _ _ i.2]; rfl
    rw [h1]
    have h2 := sum_filter_le_start keptSphIdxs0 hnd (fun i => (R0.cells.getD i emptyCell).verts)
    exact le_trans h2 (by rw [congrArg (start _) hR0_len]; exact hV_le)
  have hordE : (ordCells.map fun c => c.edges.length).sum ≤ G.m := by
    have hnd_e : (ordCells.flatMap Cell.edges).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun c hc => ?_, ?_⟩
      · rcases List.mem_map.mp hc with ⟨i, _, rfl⟩; exact List.nodup_range.filter _
      · rw [List.pairwise_iff_getElem]; intro a b ha hb hab e he1 he2
        simp only [ordCells, List.length_map] at ha hb; simp only [ordCells, List.getElem_map] at he1 he2
        exact he_disj a b ha hb (by wr_omega) e he1 he2
    have hsub_e : (ordCells.flatMap Cell.edges).toFinset ⊆ Finset.range G.m := fun e he => by
      rcases List.mem_flatMap.mp (List.mem_toFinset.mp he) with ⟨c, hc, hce⟩
      rcases List.mem_map.mp hc with ⟨i, _, rfl⟩
      exact Finset.mem_range.mpr (List.mem_range.mp (List.mem_of_mem_filter hce))
    have hcard := Finset.card_le_card hsub_e
    rw [List.toFinset_card_of_nodup hnd_e, Finset.card_range, List.length_flatMap] at hcard; exact hcard
  have hceV : (concreteSphereCenterCell G Z M_sph f_e Ω_e R0 compEdgeToG keptSphIdxs0).verts.length ≤ G.n := by
    simpa [concreteSphereCenterCell] using List.length_filter_le _ (List.range G.n)
  have hceE : (concreteSphereCenterCell G Z M_sph f_e Ω_e R0 compEdgeToG keptSphIdxs0).edges.length ≤ G.m := by
    simpa [concreteSphereCenterCell] using List.length_filter_le _ (List.range G.m)
  simp only [concreteSphereRend, SurfaceRendition.encode, List.length_append, List.length_cons,
    List.flatMap_cons, nodeMap_encode_length, cell_encode_length]
  rw [flatMap_cell_encode_le_sum ordCells]; simp only [ordCells, List.length_map]
  change 1 + 4 * M_sph.F + (Ω_e.length +
    (concreteSphereCenterCell G Z M_sph f_e Ω_e R0 compEdgeToG keptSphIdxs0).verts.length +
    (concreteSphereCenterCell G Z M_sph f_e Ω_e R0 compEdgeToG keptSphIdxs0).edges.length + 4 +
    ((ordCells.map _).sum + (ordCells.map _).sum + (ordCells.map _).sum + 4 * keptSphIdxs0.length) + 1) ≤ _
  wr_omega

public lemma Rwork_encode_length_le {G : Graph} (M_work0 : NodeMap)
    (f_work f_e_work : Fin M_work0.F) (Ω_e : List ℕ) (c_e : Cell) (R_ind : Rendition) (origV compEdgeToG : List ℕ)
    (annIdxs0 : List (Fin (relabelRendToCompass origV R_ind).cells.length))
    (cellFace₂0 : Fin (relabelRendToCompass origV R_ind).cells.length → Fin M_work0.F)
    (vs_work : List ℕ) (edges_work : List (Fin G.m))
    (hnd : annIdxs0.Nodup)
    (hF_le : M_work0.F ≤ 4 * R_ind.encode.length)
    (hOm_le : Ω_e.length ≤ G.n) (hceV_le : c_e.verts.length ≤ G.n)
    (hEW_le : edges_work.length ≤ G.m)
    (he_disj : ∀ t₁ t₂ (h1 : t₁ < annIdxs0.length) (h2 : t₂ < annIdxs0.length), t₁ ≠ t₂ →
      ∀ k : Fin edges_work.length,
        (∃ j ∈ (relabelRendToCompass origV R_ind).cells[annIdxs0[t₁]'h1].edges, compEdgeToG.getD j 0 = (edges_work[k]).1) →
        ¬ (∃ j ∈ (relabelRendToCompass origV R_ind).cells[annIdxs0[t₂]'h2].edges, compEdgeToG.getD j 0 = (edges_work[k]).1)) :
    (concreteWorkRend M_work0 f_work f_e_work Ω_e c_e (relabelRendToCompass origV R_ind) compEdgeToG
      annIdxs0 cellFace₂0 vs_work edges_work).encode.length ≤
      20 * R_ind.encode.length + 2 * G.n + 2 * G.m + 20 := by
  classical
  let R0 := relabelRendToCompass origV R_ind
  have hR0_len : R0.cells.length = R_ind.cells.length := List.length_map _
  obtain ⟨hP_le, hV_le, _⟩ := rendition_start_fields_le_enc origV R_ind
  have hnC_le : 4 * R_ind.cells.length ≤ R_ind.encode.length := rendition_cells_le_enc R_ind
  have hk_le : annIdxs0.length ≤ R_ind.cells.length := by
    rw [← hR0_len, ← List.toFinset_card_of_nodup hnd]
    exact le_trans (Finset.card_le_univ _) (by simp [R0])
  let Rw := concreteWorkRend M_work0 f_work f_e_work Ω_e c_e R0 compEdgeToG annIdxs0 cellFace₂0 vs_work edges_work
  let ordCells := Rw.cells.tail
  have hord_len : ordCells.length = annIdxs0.length := by simp [ordCells, Rw, concreteWorkRend]
  have hordP : (ordCells.map fun c => c.ports.length).sum ≤ R_ind.encode.length := by
    have h1 : (ordCells.map fun c => c.ports.length).sum =
        (annIdxs0.map fun i => ((R0.cells.getD i.1 emptyCell).ports).length).sum := by
      simp only [ordCells, Rw, concreteWorkRend, List.tail_cons, List.map_map]; congr 1
      apply List.map_congr_left; intro i _; simp only [Function.comp_apply, List.length_map]; rw [List.getD_eq_getElem _ _ i.2]; rfl
    rw [h1]
    have h2 := sum_filter_le_start annIdxs0 hnd (fun i => (R0.cells.getD i emptyCell).ports)
    exact le_trans h2 (by rw [congrArg (start _) hR0_len]; exact hP_le)
  have hordV : (ordCells.map fun c => c.verts.length).sum ≤ R_ind.encode.length := by
    have h1 : (ordCells.map fun c => c.verts.length).sum =
        (annIdxs0.map fun i => ((R0.cells.getD i.1 emptyCell).verts).length).sum := by
      simp only [ordCells, Rw, concreteWorkRend, List.tail_cons, List.map_map]; congr 1
      apply List.map_congr_left; intro i _; simp only [Function.comp_apply, List.length_map]; rw [List.getD_eq_getElem _ _ i.2]; rfl
    rw [h1]
    have h2 := sum_filter_le_start annIdxs0 hnd (fun i => (R0.cells.getD i emptyCell).verts)
    exact le_trans h2 (by rw [congrArg (start _) hR0_len]; exact hV_le)
  have hordE : (ordCells.map fun c => c.edges.length).sum ≤ G.m := by
    have hnd_e : (ordCells.flatMap Cell.edges).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun c hc => ?_, ?_⟩
      · simp only [ordCells, Rw, concreteWorkRend, List.tail_cons, List.mem_map] at hc
        rcases hc with ⟨i, _, rfl⟩; exact ((List.nodup_finRange _).filter _).map Fin.val_injective
      · rw [List.pairwise_iff_getElem]; intro a b ha hb hab e he1 he2
        simp only [ordCells, Rw, concreteWorkRend, List.tail_cons, List.length_map] at ha hb
        simp only [ordCells, Rw, concreteWorkRend, List.tail_cons, List.getElem_map, List.mem_map,
          List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at he1 he2
        rcases he1 with ⟨k1, hk1, rfl⟩; rcases he2 with ⟨k2, hk2, hk12⟩
        have hk_eq : k1 = k2 := Fin.ext hk12.symm; subst hk_eq
        exact he_disj a b ha hb (by wr_omega) k1 hk1 hk2
    have hsub_e : (ordCells.flatMap Cell.edges).toFinset ⊆ Finset.range edges_work.length := fun e he => by
      rcases List.mem_flatMap.mp (List.mem_toFinset.mp he) with ⟨c, hc, hce⟩
      simp only [ordCells, Rw, concreteWorkRend, List.tail_cons, List.mem_map] at hc
      rcases hc with ⟨i, _, rfl⟩; rcases List.mem_map.mp hce with ⟨k, _, rfl⟩
      exact Finset.mem_range.mpr k.2
    have hcard := Finset.card_le_card hsub_e
    rw [List.toFinset_card_of_nodup hnd_e, Finset.card_range, List.length_flatMap] at hcard; wr_omega
  have hcenE_le : ((List.finRange edges_work.length).filter fun k =>
      decide ((edges_work[k]).1 ∈ c_e.edges)).length ≤ G.m :=
    le_trans (List.length_filter_le _ _) (by simp [hEW_le])
  have hRw_len := rendition_encode_length Rw
  have hFM : (Rw.cells.flatMap Cell.encode).length =
      (Rw.cells.head (by simp [Rw, concreteWorkRend])).encode.length + (ordCells.flatMap Cell.encode).length := by
    simp [ordCells, Rw, concreteWorkRend]
  have hMF : Rw.map.F = M_work0.F := rfl
  have hhead : (Rw.cells.head (by simp [Rw, concreteWorkRend])).encode.length ≤ G.n + G.n + G.m + 4 := by
    simp only [Rw, concreteWorkRend, List.head_cons, cell_encode_length, List.length_map]
    wr_omega
  change Rw.encode.length ≤ _
  rw [hRw_len, hMF, hFM, flatMap_cell_encode_le_sum ordCells, hord_len]
  wr_omega

public lemma encodeCycles_length_le {σ nG : ℕ} (C_work : Fin σ → Cycle)
    (hlen : ∀ i : Fin σ, (C_work i).verts.length = (C_work i).edges.length ∧ (C_work i).edges.length ≤ nG) :
    (encodeCycles (List.ofFn C_work)).length ≤ 2 * σ * nG + 2 * σ + 1 := by
  have hsum : ∀ k (f : Fin k → Cycle),
      (∀ i : Fin k, (f i).verts.length = (f i).edges.length ∧ (f i).edges.length ≤ nG) →
      ((List.ofFn f).flatMap Cycle.encode).length ≤ 2 * k * nG + 2 * k := by
    intro k; induction k with
    | zero => intro f _; simp
    | succ m ih =>
      intro f hf; rw [List.ofFn_succ, List.flatMap_cons, List.length_append, cycle_encode_length]
      have h0 := hf 0; have hrec := ih (fun i => f i.succ) (fun i => hf i.succ)
      have hmul : 2 * (m + 1) * nG = 2 * m * nG + 2 * nG := by ring
      wr_omega
  have := hsum σ C_work hlen
  simp only [encodeCycles, List.length_cons, List.length_ofFn]; wr_omega

public lemma transaction_encode_length_le {σ nG : ℕ} (P_work : Fin σ → Path)
    (hlen : ∀ k : Fin σ, (P_work k).verts.length = (P_work k).edges.length + 1 ∧ (P_work k).edges.length ≤ nG) :
    (Transaction.encode ⟨List.ofFn P_work⟩).length ≤ 2 * σ * nG + 3 * σ + 1 := by
  have hsum : ∀ k (f : Fin k → Path),
      (∀ i : Fin k, (f i).verts.length = (f i).edges.length + 1 ∧ (f i).edges.length ≤ nG) →
      ((List.ofFn f).flatMap Path.encode).length ≤ 2 * k * nG + 3 * k := by
    intro k; induction k with
    | zero => intro f _; simp
    | succ m ih =>
      intro f hf; rw [List.ofFn_succ, List.flatMap_cons, List.length_append, path_encode_length]
      have h0 := hf 0; have hrec := ih (fun i => f i.succ) (fun i => hf i.succ)
      have hmul : 2 * (m + 1) * nG = 2 * m * nG + 2 * nG := by ring
      wr_omega
  have := hsum σ P_work hlen
  simp only [Transaction.encode, List.length_cons, List.length_ofFn]; wr_omega

end MinorDecomp.Wall
