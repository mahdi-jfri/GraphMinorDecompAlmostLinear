module

public import MinorDecomp.Wall.L131CylSpec
public import MinorDecomp.Wall.L131CylPin
public import MinorDecomp.Wall.L131CylTables
public import MinorDecomp.Wall.L131CylEmit
public import MinorDecomp.Wall.Lemma131PeelMath
public import MinorDecomp.Nest.ScanAlgo
import MinorDecomp.Wall.Lemma131TraceAlgo
import MinorDecomp.Wall.L131CylTablesMath
import MinorDecomp.Wall.L131CylMasksMath
import MinorDecomp.Wram.FastArithHook

/-!
# Mathematical Bridges, Layout, and Cost Bounds for `l131Cyl` (Piece c-5)

Provides the pure theorems and separation-logic buffer lemmas used by `L131CylAlgo` to assemble
pieces c-1, c-2, c-3, and c-4 into `l131Cyl` / `l131CylSpec` for **Lemma 13.1** (`lem:wall-state`,
Section 13) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026):

* **Trace bridge (`l131CylRingTrace_eq_fullTrace`):** for any `T` with `L131Pinned T`, the concrete
  traced flag list `l131CylRingTrace S R (C i)` equals `(T.fullTrace …).map Fin.val`.
* **Mask bridge (`l131CylMasks_row_eq`, `l131CylMasks_flatten_eq`):** from `IsFaceSideArray` on
  `cycleMarkArray` of `l131CylRingTrace`, `l131MaskRow R S.graph.m (side i)` equals
  `T.innerMask (fun _ => false) (T.fullTrace …)`.
* **Cylinder-words bridge (`l131CylPartsForm_encParts_eq_encodeCylinder`):** `encParts` of
  `l131CylPartsForm` with those masks equals `encodeCylinder T hR (fun _ => false) hN P`.
* **Layout & space (`l131CylLmax`, `l131Cyl_outLen_le_Lmax`, `l131Cyl_space_le`):** computable
  output upper bound `Lmax = 20 * (σ + 1) * (l131CylLen x + 1)` with `L ≤ Lmax` and total buffer
  usage `≤ l131CylSpace x`.
* **Cost (`l131Cyl_cost_le`):** total step bound `≤ l131CylCost x`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 1. Definitions -/

@[expose] public section

/-- Concrete traced flag list (as `ℕ`s) of cycle `C` in `l131PinMap R`. Definitionally identical to
`l131RingTraceList`. -/
def l131CylRingTrace (S : Society) (R : Rendition) (C : Cycle) : List ℕ :=
  let M' := l131PinMap R
  let isNode := l131IsNodeTable R.map S.graph.n
  let eToC := edgeToCellPrefix R.cells S.graph.m R.cells.length
  let ps := nodePositionsNat isNode C.verts C.verts.length
  traceGroundedList M' R.cells (l131PinBase R) eToC C.verts C.edges ps

/-- Computable upper bound on the emitted cylinder word length `L`. -/
def l131CylLmax (σ inLen : ℕ) : ℕ :=
  20 * (σ + 1) * (inLen + 1)

end

public section

/-! ## 2. Trace, Mask, and Cylinder-Words Bridges -/

/-- For any `T` with `L131Pinned T`, `l131CylRingTrace S R C` equals
`(T.fullTrace hR hG hAv).map Fin.val`. -/
theorem l131CylRingTrace_eq_fullTrace {S : Society} {R : Rendition} {T : TracedMap S R}
    (hR : R.IsRendition S) (hPin : L131Pinned T) {C : Cycle}
    (hG : Rendition.IsGrounded S R C) (hAv : Rendition.AvoidsCenter R C) :
    l131CylRingTrace S R C = (T.fullTrace hR hG hAv).map Fin.val := by
  unfold l131CylRingTrace
  have hisN_len : (l131IsNodeTable R.map S.graph.n).length = S.graph.n :=
    l131IsNodeTable_length R.map S.graph.n
  have hv_lt : ∀ v ∈ C.verts, v < (l131IsNodeTable R.map S.graph.n).length := fun v hv => by
    rw [hisN_len]; exact hG.1.2.2.2.2.1 v hv
  have hnode : ∀ v < (l131IsNodeTable R.map S.graph.n).length,
      (l131IsNodeTable R.map S.graph.n).getD v 0 ≠ 0 ↔ R.map.IsNode v := fun v hv =>
    l131IsNodeTable_getD_ne_zero R.map S.graph.n v (by rwa [hisN_len] at hv)
  dsimp only
  rw [nodePositionsNat_eq_map_val R C (l131IsNodeTable R.map S.graph.n) hv_lt hnode]
  have hM : l131PinMap R = T.map := hPin.1.symm
  have hchord : ∀ (i : Fin R.cells.length) (hi : i.1 ≠ R.center) (a b : ℕ),
      a ∈ R.cells[i].ports → b ∈ R.cells[i].ports → a ≠ b →
        ((T.cellData i hi).chord a b).1 = diskRefineChord T.map R.cells (l131PinBase R) i.1 a b := by
    intro i hi a b ha hb _
    rw [hPin.2.2.2.2 i hi a b ha hb]
    unfold l131PinChord
    rw [hM]
  rw [hM]
  exact traceGroundedList_eq_fullTrace T hR hG hAv (l131PinBase R)
    (edgeToCellPrefix R.cells S.graph.m R.cells.length)
    (rendition_edgeToCell_spec hR).2.1 hchord

/-- From `IsFaceSideArray` on `cycleMarkArray` of `l131CylRingTrace S R (C i)`, `l131MaskRow` equals
`T.innerMask (fun _ => false) (T.fullTrace …)`. -/
theorem l131CylMasks_row_eq {S : Society} {R : Rendition} {T : TracedMap S R}
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (hPin : L131Pinned T)
    {C : Cycle} (hG : Rendition.IsGrounded S R C) (hAv : Rendition.AvoidsCenter R C)
    (side : List ℕ)
    (hscan : ∃ Γ : List (Fin (l131PinMap R).F),
      Γ.map Fin.val = l131CylRingTrace S R C ∧
      IsFaceSideArray (l131PinMap R).F
        (mapT0Table (l131PinMap R).toMap) (mapT1Table (l131PinMap R).toMap)
        (mapT2Table (l131PinMap R).toMap)
        (cycleMarkArray (l131PinMap R).toMap Γ) (R.cells[R.center]'hCyl.1).face side) :
    l131MaskRow R S.graph.m side = T.innerMask (fun _ => false) (T.fullTrace hR hG hAv) := by
  obtain ⟨Γ, hΓ_val, hfs⟩ := hscan
  have htrace := l131CylRingTrace_eq_fullTrace hR hPin hG hAv
  let ΓT : List (Fin T.map.F) := Γ.map fun z => ⟨z.1, hPin.1.symm ▸ z.2⟩
  have hΓT_val : ΓT.map Fin.val = (T.fullTrace hR hG hAv).map Fin.val := by
    rw [← htrace, ← hΓ_val]
    simp [ΓT]
  have hΓT_eq : ΓT = T.fullTrace hR hG hAv :=
    (List.map_injective_iff.mpr Fin.val_injective) hΓT_val
  have hcm_eq : cycleMarkArray (l131PinMap R).toMap Γ = cycleMarkArray T.map.toMap ΓT := by
    have hgo : ∀ (M₁ M₂ : NodeMap) (hEq : M₁ = M₂) (l : List (Fin M₂.F)),
        cycleMarkArray M₂.toMap l =
          cycleMarkArray M₁.toMap (l.map fun z => ⟨z.1, hEq.symm ▸ z.2⟩) := by
      rintro M _ rfl l
      simp
    exact hgo T.map (l131PinMap R) hPin.1 Γ
  rw [hcm_eq, hΓT_eq] at hfs
  exact l131Pinned_innerMask_of_scan hR hCyl hPin (T.fullTrace hR hG hAv)
    (cycleMarkArray T.map.toMap (T.fullTrace hR hG hAv)) side
    (fun z => ((cycleMarkArray_spec T.valid.1 (T.fullTrace hR hG hAv)).2 z).1) hfs

/-- Flattened `l131MaskRow` table equals the flattened `T.innerMask` table across all `σ` cycles. -/
theorem l131CylMasks_flatten_eq {S : Society} {R : Rendition} {T : TracedMap S R}
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (hPin : L131Pinned T)
    {σ : ℕ} {C : Fin σ → Cycle} (hN : T.IsNest hR C)
    (side : Fin σ → List ℕ)
    (hscan : ∀ i : Fin σ, ∃ Γ : List (Fin (l131PinMap R).F),
      Γ.map Fin.val = l131CylRingTrace S R (C i) ∧
      IsFaceSideArray (l131PinMap R).F
        (mapT0Table (l131PinMap R).toMap) (mapT1Table (l131PinMap R).toMap)
        (mapT2Table (l131PinMap R).toMap)
        (cycleMarkArray (l131PinMap R).toMap Γ) (R.cells[R.center]'hCyl.1).face (side i)) :
    List.flatten (List.ofFn fun i => l131MaskRow R S.graph.m (side i)) =
      List.flatten (List.ofFn fun i =>
        T.innerMask (fun _ => false) (T.fullTrace hR (hN.grounded i) (hN.avoids_center i))) := by
  congr 1
  congr 1
  funext i
  exact l131CylMasks_row_eq hR hCyl hPin (hN.grounded i) (hN.avoids_center i) (side i) (hscan i)

/-- `encParts` of `l131CylPartsForm` with `T`'s cycle masks equals `encodeCylinder`. -/
theorem l131CylPartsForm_encParts_eq_encodeCylinder {S : Society} {R : Rendition}
    {T : TracedMap S R} (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (hPin : L131Pinned T)
    {σ : ℕ} {C : Fin σ → Cycle} (hN : T.IsNest hR C) (P : Fin σ → Path) :
    encParts (l131CylPartsForm S R σ C P (fun i =>
        T.innerMask (fun _ => false) (T.fullTrace hR (hN.grounded i) (hN.avoids_center i)))) =
      encodeCylinder T hR (fun _ => false) hN P := by
  unfold encodeCylinder
  rw [l131Pinned_cylParts hR hCyl hPin hN P]

/-! ## 3. Layout, Space, and Cost Bounds -/

/-- `(l131PinMap R).F` is at most `3 * R.encode.length`. -/
lemma l131PinMap_F_le_three_mul_rend (R : Rendition) :
    (l131PinMap R).F ≤ 3 * R.encode.length := by
  have hF := l131PinMap_F_le R
  have h1 := rendition_encode_length R
  have h2 := rendition_cells_encode_length R
  wr_omega

private lemma flatten_ofFn_sum_le {σ : ℕ} (f : Fin σ → List ℕ) (B : ℕ)
    (hB : ∀ i : Fin σ, (f i).length ≤ B) :
    (List.flatten (List.ofFn f)).length ≤ σ * B := by
  induction σ with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append]
    have h0 := hB 0
    have htail := ih (fun i => f i.succ) (fun i => hB i.succ)
    rw [Nat.succ_mul]
    wr_omega

private lemma pairEnc_verts_edges_length_le (xs : List (List ℕ × List ℕ)) :
    (List.flatten (xs.map Prod.fst)).length + (List.flatten (xs.map Prod.snd)).length ≤
      (l131PairEnc xs).length := by
  unfold l131PairEnc
  rw [List.length_cons]
  suffices h : (List.flatten (xs.map Prod.fst)).length + (List.flatten (xs.map Prod.snd)).length ≤
      (xs.flatMap fun p => encList p.1 ++ encList p.2).length by wr_omega
  induction xs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, List.length_append,
      encList, List.length_cons] at ih ⊢
    wr_omega

/-- The emitted cylinder word length `L` is at most `l131CylLmax x.σ (l131CylLen x)`. -/
lemma l131Cyl_outLen_le_Lmax (x : L131CylInput) (masks : Fin x.σ → List ℕ)
    (hm : ∀ i : Fin x.σ, (masks i).length = x.S.graph.m) :
    (encParts (l131CylPartsForm x.S x.R x.σ x.C x.P masks)).length ≤
      l131CylLmax x.σ (l131CylLen x) := by
  have hS := society_encode_length x.S
  have hR1 := rendition_encode_length x.R
  have hR2 := rendition_cells_encode_length x.R
  have hF := l131PinMap_F_le x.R
  have hF3 := l131PinMap_F_le_three_mul_rend x.R
  have hEncC_ge : 2 * x.σ + 1 ≤ (encodeCycles (List.ofFn x.C)).length := by
    simpa [List.length_ofFn] using encodeCycles_length_ge (List.ofFn x.C)
  have hC_ve :
      (List.flatten (List.ofFn fun i => (x.C i).verts)).length +
      (List.flatten (List.ofFn fun i => (x.C i).edges)).length ≤
      (encodeCycles (List.ofFn x.C)).length := by
    have h := pairEnc_verts_edges_length_le (List.ofFn fun i => ((x.C i).verts, (x.C i).edges))
    rw [← encodeCycles_eq_l131PairEnc x.σ x.C] at h
    simpa only [List.map_ofFn, Function.comp_def] using h
  have hP_ve :
      (List.flatten (List.ofFn fun i => (x.P i).verts)).length +
      (List.flatten (List.ofFn fun i => (x.P i).edges)).length ≤
      (Transaction.encode ⟨List.ofFn x.P⟩).length := by
    have h := pairEnc_verts_edges_length_le (List.ofFn fun i => ((x.P i).verts, (x.P i).edges))
    rw [← transaction_encode_eq_l131PairEnc x.σ x.P] at h
    simpa only [List.map_ofFn, Function.comp_def] using h
  have hM_len : (List.flatten (List.ofFn masks)).length = x.σ * x.S.graph.m :=
    flatten_ofFn_masks_length masks hm
  have hCh_le : (List.flatten (List.ofFn fun i : Fin x.R.cells.length => l131PinChordWords x.R i)).length ≤
      x.R.cells.length * 9 :=
    flatten_ofFn_sum_le _ 9 (fun i => l131PinChordWords_length_le x.hCyl i)
  have hMenc : (l131PinMap x.R).encode.length = 1 + 4 * (l131PinMap x.R).F := by
    simp [NodeMap.encode, Map.encode]; wr_omega
  have hGenc : x.S.graph.encode.length = 2 + 2 * x.S.graph.m := society_encode_graph_len x.S
  have hshF_len : (List.ofFn (fun i : Fin x.R.cells.length => l131PinShrunk x.R false i)).length =
      x.R.cells.length := List.length_ofFn
  have hshT_len : (List.ofFn (fun i : Fin x.R.cells.length => l131PinShrunk x.R true i)).length =
      x.R.cells.length := List.length_ofFn
  have hps_len : (l131CylPartsForm x.S x.R x.σ x.C x.P masks).length =
      9 + 5 * x.σ + x.R.cells.length := l131CylPartsForm_length x.S x.R x.σ x.C x.P masks
  have hflat :
      (l131CylPartsForm x.S x.R x.σ x.C x.P masks).flatten.length =
        3 + x.S.graph.encode.length + x.S.sites.length + x.R.encode.length +
        (l131PinMap x.R).encode.length + 2 + x.R.cells.length + x.R.cells.length + x.R.cells.length +
        (List.flatten (List.ofFn fun i => (x.C i).verts)).length +
        (List.flatten (List.ofFn fun i => (x.C i).edges)).length +
        (List.flatten (List.ofFn fun k => (x.P k).verts)).length +
        (List.flatten (List.ofFn fun k => (x.P k).edges)).length +
        (List.flatten (List.ofFn masks)).length +
        (List.flatten (List.ofFn fun i : Fin x.R.cells.length => l131PinChordWords x.R i)).length := by
    simp only [l131CylPartsForm, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.length_append, List.length_cons, List.length_nil, List.length_replicate,
      hshF_len, hshT_len]
    wr_omega
  rw [encParts_length, ← List.length_flatten, hps_len, hflat, hMenc, hGenc, hM_len]
  dsimp only [l131CylLmax, l131CylLen]
  have hmul_S : x.σ * x.S.graph.m ≤ x.σ * x.S.encode.length :=
    Nat.mul_le_mul_left _ (by clear * - hS hGenc; wr_omega)
  have hmul_in : x.σ * x.S.encode.length ≤
      x.σ * (x.S.encode.length + x.R.encode.length + (encodeCycles (List.ofFn x.C)).length +
        (Transaction.encode ⟨List.ofFn x.P⟩).length + 1) :=
    Nat.mul_le_mul_left _ (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _) |>.trans
      (Nat.le_add_right _ _) |>.trans (Nat.le_add_right _ _))
  -- expand the product without invoking `ring`
  have hexp : 20 * (x.σ + 1) * (x.S.encode.length + x.R.encode.length +
        (encodeCycles (List.ofFn x.C)).length + (Transaction.encode ⟨List.ofFn x.P⟩).length + 1) =
      20 * (x.σ * (x.S.encode.length + x.R.encode.length + (encodeCycles (List.ofFn x.C)).length +
        (Transaction.encode ⟨List.ofFn x.P⟩).length + 1)) +
      20 * (x.S.encode.length + x.R.encode.length + (encodeCycles (List.ofFn x.C)).length +
        (Transaction.encode ⟨List.ofFn x.P⟩).length + 1) := by
    rw [Nat.mul_add 20 x.σ 1, Nat.mul_one, Nat.add_mul, Nat.mul_assoc]
  clear hps_len hflat hMenc hGenc hM_len hshF_len hshT_len hm
  wr_omega

/-- Total buffer usage (`Lmax` + tables + `σ * m` masks + masks scratch) fits inside
`l131CylSpace x`. -/
lemma l131Cyl_space_le (x : L131CylInput) :
    let encC := (encodeCycles (List.ofFn x.C)).length
    let F' := (l131PinMap x.R).F
    l131CylLmax x.σ (l131CylLen x) + l131CylTablesSpace x.R x.S +
      x.σ * x.S.graph.m + (x.σ + 6 + 2 * encC + 3 * F') ≤ l131CylSpace x := by
  intro encC F'
  have hS := society_encode_length x.S
  have hF3 : F' ≤ 3 * x.R.encode.length := l131PinMap_F_le_three_mul_rend x.R
  have hEncC_ge : 2 * x.σ + 1 ≤ encC := by
    simpa [encC, List.length_ofFn] using encodeCycles_length_ge (List.ofFn x.C)
  dsimp only [l131CylLmax, l131CylTablesSpace, l131CylSpace, l131CylLen]
  wr_set inLen := x.S.encode.length + x.R.encode.length + encC +
    (Transaction.encode ⟨List.ofFn x.P⟩).length
  have hmul1 : x.σ * x.S.graph.m ≤ x.σ * (inLen + 1) := Nat.mul_le_mul_left _ (by wr_omega)
  have hmul2 : inLen + 1 ≤ (x.σ + 1) * (inLen + 1) := by
    have : 1 * (inLen + 1) ≤ (x.σ + 1) * (inLen + 1) := Nat.mul_le_mul_right _ (by wr_omega)
    wr_omega
  have hmul3 : x.σ * (inLen + 1) ≤ (x.σ + 1) * (inLen + 1) :=
    Nat.mul_le_mul_right _ (by wr_omega)
  have hsum : x.R.encode.length + x.S.encode.length + 1 ≤ inLen + 1 := by wr_omega
  have hscr : x.σ + 6 + 2 * encC + 3 * F' ≤ 18 * (inLen + 1) := by wr_omega
  have h20 : 20 * (x.σ + 1) * (inLen + 1) = 20 * ((x.σ + 1) * (inLen + 1)) := Nat.mul_assoc ..
  have h200 : 200 * (x.σ + 1) * (inLen + 1) = 200 * ((x.σ + 1) * (inLen + 1)) := Nat.mul_assoc ..
  wr_omega

private lemma l131Cyl_cost_arith (σ m nC sLen rLen encC encP F' inLen : ℕ)
    (hin : inLen = sLen + rLen + encC + encP)
    (hS : 3 + 2 * m ≤ sLen) (hR : 4 * nC + 4 ≤ rLen)
    (hF : F' ≤ 3 * rLen) (hC : 2 * σ + 1 ≤ encC) :
    (55 * nC + 60) +
      2 * (35 * σ + 45) +
      2000 * (rLen + sLen + 1) +
      1000 * (σ + 1) * (F' + m + encC + 1) +
      1000 * (inLen + σ * m + F' + 1) +
      25 * (100 * (rLen + sLen + 1) + σ * m) +
      500 ≤ 100000 * (σ + 1) * (inLen + 1) := by
  have hmul_m : σ * m ≤ σ * (inLen + 1) := Nat.mul_le_mul_left _ (by wr_omega)
  have hmul1 : inLen + 1 ≤ (σ + 1) * (inLen + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos σ)
  have hmul2 : σ * (inLen + 1) ≤ (σ + 1) * (inLen + 1) :=
    Nat.mul_le_mul_right _ (by wr_omega)
  have hfm : F' + m + encC + 1 ≤ 5 * (inLen + 1) := by wr_omega
  have h3a : (55 * nC + 60) + 2 * (35 * σ + 45) + 2000 * (rLen + sLen + 1) + 500 ≤
      3000 * (inLen + 1) := by wr_omega
  have h1a : inLen + F' + 1 ≤ 4 * (inLen + 1) := by wr_omega
  have h2a : 100 * (rLen + sLen + 1) ≤ 100 * (inLen + 1) := by wr_omega
  wr_set P := (σ + 1) * (inLen + 1)
  have hsm_le : σ * m ≤ P := le_trans hmul_m hmul2
  have hmasks_c : 1000 * (σ + 1) * (F' + m + encC + 1) ≤ 5000 * P := by
    calc 1000 * (σ + 1) * (F' + m + encC + 1)
        ≤ 1000 * (σ + 1) * (5 * (inLen + 1)) := Nat.mul_le_mul_left _ hfm
      _ = 5000 * P := by dsimp only [P]; ring
  have h1 : 1000 * (inLen + σ * m + F' + 1) ≤ 5000 * P := by
    have ha : inLen + σ * m + F' + 1 ≤ 5 * P := by
      calc inLen + σ * m + F' + 1
          = (inLen + F' + 1) + σ * m := by ring
        _ ≤ 4 * (inLen + 1) + P := Nat.add_le_add h1a hsm_le
        _ ≤ 4 * P + P := Nat.add_le_add_right (Nat.mul_le_mul_left 4 hmul1) P
        _ = 5 * P := by ring
    calc 1000 * (inLen + σ * m + F' + 1) ≤ 1000 * (5 * P) := Nat.mul_le_mul_left 1000 ha
      _ = 5000 * P := by ring
  have h2 : 25 * (100 * (rLen + sLen + 1) + σ * m) ≤ 2525 * P := by
    have ha : 100 * (rLen + sLen + 1) + σ * m ≤ 101 * P := by
      calc 100 * (rLen + sLen + 1) + σ * m
          ≤ 100 * (inLen + 1) + P := Nat.add_le_add h2a hsm_le
        _ ≤ 100 * P + P := Nat.add_le_add_right (Nat.mul_le_mul_left 100 hmul1) P
        _ = 101 * P := by ring
    calc 25 * (100 * (rLen + sLen + 1) + σ * m) ≤ 25 * (101 * P) := Nat.mul_le_mul_left 25 ha
      _ = 2525 * P := by ring
  have h3 : (55 * nC + 60) + 2 * (35 * σ + 45) + 2000 * (rLen + sLen + 1) + 500 ≤ 3000 * P :=
    le_trans h3a (Nat.mul_le_mul_left 3000 hmul1)
  have hgoal : 100000 * (σ + 1) * (inLen + 1) = 100000 * P := Nat.mul_assoc ..
  rw [hgoal]
  calc (55 * nC + 60) + 2 * (35 * σ + 45) + 2000 * (rLen + sLen + 1) +
        1000 * (σ + 1) * (F' + m + encC + 1) + 1000 * (inLen + σ * m + F' + 1) +
        25 * (100 * (rLen + sLen + 1) + σ * m) + 500
      = ((55 * nC + 60) + 2 * (35 * σ + 45) + 2000 * (rLen + sLen + 1) + 500) +
        (1000 * (σ + 1) * (F' + m + encC + 1) +
        (1000 * (inLen + σ * m + F' + 1) + 25 * (100 * (rLen + sLen + 1) + σ * m))) := by ring
    _ ≤ 3000 * P + (5000 * P + (5000 * P + 2525 * P)) :=
        Nat.add_le_add h3 (Nat.add_le_add hmasks_c (Nat.add_le_add h1 h2))
    _ = 15525 * P := by ring
    _ ≤ 100000 * P := Nat.mul_le_mul_right P (by decide)

/-- Total time cost of `l131Cyl` (header length scans + `l131CylTables` + `l131CylMasks` + linear
`l131CylEmit` + zeroing tables & masks + driver overhead) is at most `l131CylCost x`. -/
lemma l131Cyl_cost_le (x : L131CylInput) :
    let encC := (encodeCycles (List.ofFn x.C)).length
    let F' := (l131PinMap x.R).F
    let nC := x.R.cells.length
    let emitLen := l131CylLen x + x.σ * x.S.graph.m
    l131RendLenCost nC +
      2 * (35 * x.σ + 45) +
      l131CylTablesCost x.R x.S +
      1000 * (x.σ + 1) * (F' + x.S.graph.m + encC + 1) +
      1000 * (emitLen + F' + 1) +
      25 * (l131CylTablesSpace x.R x.S + x.σ * x.S.graph.m) +
      500 ≤ l131CylCost x := by
  have hS := society_encode_length x.S
  have hR1 := rendition_encode_length x.R
  have hR2 := rendition_cells_encode_length x.R
  have hF3 := l131PinMap_F_le_three_mul_rend x.R
  have hEncC_ge : 2 * x.σ + 1 ≤ (encodeCycles (List.ofFn x.C)).length := by
    simpa [List.length_ofFn] using encodeCycles_length_ge (List.ofFn x.C)
  exact l131Cyl_cost_arith x.σ x.S.graph.m x.R.cells.length x.S.encode.length x.R.encode.length
    (encodeCycles (List.ofFn x.C)).length (Transaction.encode ⟨List.ofFn x.P⟩).length
    (l131PinMap x.R).F (l131CylLen x) rfl (by wr_omega) (by wr_omega) hF3 hEncC_ge

/-! ## 4. Separation-Logic Buffer Splitting and Reclaim -/

private lemma free_add_eq (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

/-- Split `Assn.free hp (tot + rem)` into the four disjoint regions used by `l131Cyl`:
output `[hp, hp + Lmax)`, tables `[hp + Lmax, hp + Lmax + tabSp)`,
masks `[hp + Lmax + tabSp, hp + Lmax + tabSp + mLen)`,
and masks scratch + trailing free `[hp + Lmax + tabSp + mLen, hp + tot + rem)`. -/
lemma l131Cyl_buf_split (hp Lmax tabSp mLen maskSp tot rem : ℕ)
    (hfit : Lmax + tabSp + mLen + maskSp ≤ tot) :
    Assn.free hp (tot + rem) =
      Assn.free hp Lmax *
      Assn.free (hp + Lmax) (tabSp + 0) *
      Assn.free (hp + Lmax + tabSp) mLen *
      Assn.free (hp + Lmax + tabSp + mLen) (maskSp + (tot - (Lmax + tabSp + mLen + maskSp) + rem)) := by
  wr_set r := maskSp + (tot - (Lmax + tabSp + mLen + maskSp) + rem)
  have hadd : tot + rem = Lmax + ((tabSp + 0) + (mLen + r)) := by dsimp [r]; wr_omega
  rw [hadd,
    free_add_eq hp Lmax ((tabSp + 0) + (mLen + r)),
    free_add_eq (hp + Lmax) (tabSp + 0) (mLen + r),
    free_add_eq (hp + Lmax + (tabSp + 0)) mLen r]
  simp only [Nat.add_zero, mul_assoc]

/-- Merge the zeroed regions after `hp + L` back into `Assn.free (hp + L) rem * gc`. -/
lemma l131Cyl_post_free_reclaim (hp L Lmax tabSp mLen maskSp tot rem : ℕ)
    (hL : L ≤ Lmax) (hfit : Lmax + tabSp + mLen + maskSp ≤ tot) :
    Assn.free (hp + L) (Lmax - L) *
    Assn.free (hp + Lmax) (tabSp + mLen) *
    Assn.free (hp + Lmax + tabSp + mLen) (maskSp + (tot - (Lmax + tabSp + mLen + maskSp) + rem)) ≤
      Assn.free (hp + L) rem * Assn.gc := by
  wr_set r := maskSp + (tot - (Lmax + tabSp + mLen + maskSp) + rem)
  have h1 :
      Assn.free (hp + L) (Lmax - L) *
      Assn.free (hp + Lmax) (tabSp + mLen) *
      Assn.free (hp + Lmax + tabSp + mLen) r =
      Assn.free (hp + L) (tot + rem - L) := by
    have hlen : tot + rem - L = (Lmax - L) + ((tabSp + mLen) + r) := by dsimp [r]; wr_omega
    rw [hlen,
      free_add_eq (hp + L) (Lmax - L) ((tabSp + mLen) + r),
      free_add_eq (hp + L + (Lmax - L)) (tabSp + mLen) r]
    have ha1 : hp + L + (Lmax - L) = hp + Lmax := by wr_omega
    have ha2 : hp + Lmax + (tabSp + mLen) = hp + Lmax + tabSp + mLen := by wr_omega
    rw [ha1, ha2, mul_assoc]
  rw [h1]
  have hsplit : tot + rem - L = rem + (tot - L) := by wr_omega
  rw [hsplit, free_add_eq (hp + L) rem (tot - L)]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _)

end

end MinorDecomp.Wall
