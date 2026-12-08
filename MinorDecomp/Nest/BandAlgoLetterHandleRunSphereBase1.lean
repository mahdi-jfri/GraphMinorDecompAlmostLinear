/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunTabs
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereFacts
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePaste
public import MinorDecomp.Nest.BandAlgoPasteTwo
public import MinorDecomp.Nest.BandAlgoGlueMap
import all MinorDecomp.Nest.BandAlgoLetterRingPasteCert
import all MinorDecomp.Nest.BandAlgoLetterHandleCertSkel
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Base Primitives, Paste Validity, and Item-20 Callee Spec (`BandAlgoLetterHandleRunSphereBase1`)

Provides:
1. `lhRunPasteRingValid_of_ringData`: proves `LhRunPasteRingValid D.B (D.detPieces P' ψ)` for any
   `LetterRingData k` (reused by both Stage (d) with `k = 8` and Stage (e) with `k = 4`).
2. `lhRunSphSkelCorners`, `lhRunSphSkelEdges`, `LhRunSphPasteFacts`, `lhRunSphPasteFacts_of`:
   extracts the 16 corners and 24 edge-interior lists of `letterHandleSkelDet`, proves that
   `mkBandSkelDet` produces `lhSkelD idx st`, and proves `LhRunPasteRingValid` for the 8 sphere
   pastes from `idx.ℓ = .handle`, `Lemma107Pre wallBandStepD idx`, and `lhRunStripPost idx st`.
3. `lhRunWriteRing8Base` / `lhRunWriteRing8Base_meets`: writes the 96-word constant tables
   `letterRing8BaseT1` and `letterRing8BaseVCls` in an 8-iteration `O(1)` loop.
4. `LhRunChordBuildPtrs`, `lhRunChordBuildTabs`, `lhRunBuildChordPiecesSpec`: callee specification
   for `lhBuildChordPieces`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. `LhRunPasteRingValid` from `LetterRingData` -/

public section

/-- Any `LetterRingData k` with piece isomorphisms `ψ` satisfies the step-by-step simple-face
paste precondition `LhRunPasteRingValid D.B (D.detPieces P' ψ)` required by `lhRunPasteRing`. -/
theorem lhRunPasteRingValid_of_ringData {k : ℕ} (D : LetterRingData k)
    (P' : Fin k → NodeMap) (ψ : (i : Fin k) → NodeMapIso (D.P i) (P' i)) :
    LhRunPasteRingValid D.B (D.detPieces P' ψ) := by
  refine ⟨D.hB.1, fun i hi => ?_⟩
  have hik : i < k := by simpa [LetterRingData.detPieces] using hi
  have hg := LetterRingData.good_all D P' ψ i (Nat.le_of_lt hik)
  obtain ⟨e, hB_lift, _, _⟩ := hg
  have hpref_eq : lhRunPastePref D.B (D.detPieces P' ψ) i =
      LetterRingData.pstAt D P' ψ i := rfl
  have hpc_eq : (D.detPieces P' ψ)[i]'hi =
      ((D.q ⟨i, hik⟩).1, P' ⟨i, hik⟩, ((ψ ⟨i, hik⟩).e (D.g ⟨i, hik⟩)).1) := by
    simp [LetterRingData.detPieces]
  have hng : ¬ D.glued i (D.q ⟨i, hik⟩) := D.not_glued_self hik
  have hq_eq : (lhRunPastePref D.B (D.detPieces P' ψ) i).2.1 (D.q ⟨i, hik⟩).1 =
      (e.e ((D.build i (Nat.le_of_lt hik)).x1 hik)).1 := by
    rw [hpref_eq]
    exact (hB_lift (D.q ⟨i, hik⟩) hng).symm
  have hhyps := LetterRingData.State.detPaste_hyps (D.build i (Nat.le_of_lt hik)) hik e (ψ ⟨i, hik⟩)
  have hS1 : (LetterRingData.pstAt D P' ψ i).1.IsSimpleFace (e.e ((D.build i (Nat.le_of_lt hik)).x1 hik)) :=
    (e.isSimpleFace_iff _).mpr ((D.build i (Nat.le_of_lt hik)).x1_simple hik)
  dsimp only
  generalize (D.detPieces P' ψ)[i]'hi = pc at hpc_eq ⊢
  subst hpc_eq
  have hq_lt : (lhRunPastePref D.B (D.detPieces P' ψ) i).2.1 (D.q ⟨i, hik⟩).1 <
      (lhRunPastePref D.B (D.detPieces P' ψ) i).1.F := by
    rw [hq_eq]; exact (e.e _).2
  have hx_lt : ((ψ ⟨i, hik⟩).e (D.g ⟨i, hik⟩)).1 < (P' ⟨i, hik⟩).F := ((ψ ⟨i, hik⟩).e _).2
  have hfin1 : (⟨(lhRunPastePref D.B (D.detPieces P' ψ) i).2.1 (D.q ⟨i, hik⟩).1, hq_lt⟩ :
      Fin (lhRunPastePref D.B (D.detPieces P' ψ) i).1.F) =
      e.e ((D.build i (Nat.le_of_lt hik)).x1 hik) := Fin.ext hq_eq
  have hfin2 : (⟨((ψ ⟨i, hik⟩).e (D.g ⟨i, hik⟩)).1, hx_lt⟩ : Fin (P' ⟨i, hik⟩).F) =
      (ψ ⟨i, hik⟩).e (D.g ⟨i, hik⟩) := Fin.ext rfl
  refine ⟨hq_lt, hx_lt, hhyps.1, hhyps.2.1, ?_, ?_, ?_⟩
  · rw [hfin1, hfin2]; exact hhyps.2.2.1
  · rw [hfin1]; exact hS1
  · rw [hfin2]; exact hhyps.2.2.2

end

/-! ## 2. Skeleton Corners/Edges and Stage (d) Paste Facts -/

@[expose] public section

/-- The 16 corner labels of `letterHandleSkelDet`. -/
def lhRunSphSkelCorners (rc : Fin 2 → LetterCrossRectDet) (sp : LetterHandleSphereDet) : List ℕ :=
  let pwA0 := (sp.Xb 0).idxOf (lhStart sp.W4); let pwA1 := (sp.Xb 1).idxOf (lhStart sp.W1)
  let pwB0 := (sp.Xb 0).idxOf (lhEnd sp.W1); let pwB1 := (sp.Xb 1).idxOf (lhEnd sp.W2)
  let qwA0 := (sp.Yb 0).idxOf (lhEnd sp.W3); let qwA1 := (sp.Yb 1).idxOf (lhEnd sp.W4)
  let qwB0 := (sp.Yb 0).idxOf (lhStart sp.W2); let qwB1 := (sp.Yb 1).idxOf (lhStart sp.W3)
  let pcA (φ : Fin 2) := (sp.Xb φ).idxOf (lhStart (sp.S1 φ))
  let qcA (φ : Fin 2) := (sp.Yb φ).idxOf (lhEnd (sp.S1 φ))
  let pcB (φ : Fin 2) := (sp.Xb φ).idxOf (lhEnd (sp.S2 φ))
  let qcB (φ : Fin 2) := (sp.Yb φ).idxOf (lhStart (sp.S2 φ))
  let b0p := max pwB0 (pcB 0); let b1p := min pwA1 (pcA 1); let b2p := max qwA1 (qcA 1)
  let b3p := min pwA0 (pcA 0); let b4p := max qwA0 (qcA 0); let b5p := min qwB1 (qcB 1)
  let b6p := max pwB1 (pcB 1); let b7p := min qwB0 (qcB 0)
  [(rc 0).xR, (rc 1).x1, (rc 1).y1, (rc 0).x1, (rc 0).y1, (rc 1).yR, (rc 1).xR, (rc 0).yR,
   (sp.Xb 0).getD b0p 0, (sp.Xb 1).getD b1p 0, (sp.Yb 1).getD b2p 0, (sp.Xb 0).getD b3p 0,
   (sp.Yb 0).getD b4p 0, (sp.Yb 1).getD b5p 0, (sp.Xb 1).getD b6p 0, (sp.Yb 0).getD b7p 0]

/-- The 24 edge-interior label lists of `letterHandleSkelDet`. -/
def lhRunSphSkelEdges (rc : Fin 2 → LetterCrossRectDet) (sp : LetterHandleSphereDet) :
    List (List ℕ) :=
  let pwA0 := (sp.Xb 0).idxOf (lhStart sp.W4); let pwA1 := (sp.Xb 1).idxOf (lhStart sp.W1)
  let pwB0 := (sp.Xb 0).idxOf (lhEnd sp.W1); let pwB1 := (sp.Xb 1).idxOf (lhEnd sp.W2)
  let qwA0 := (sp.Yb 0).idxOf (lhEnd sp.W3); let qwA1 := (sp.Yb 1).idxOf (lhEnd sp.W4)
  let qwB0 := (sp.Yb 0).idxOf (lhStart sp.W2); let qwB1 := (sp.Yb 1).idxOf (lhStart sp.W3)
  let pcA (φ : Fin 2) := (sp.Xb φ).idxOf (lhStart (sp.S1 φ))
  let qcA (φ : Fin 2) := (sp.Yb φ).idxOf (lhEnd (sp.S1 φ))
  let pcB (φ : Fin 2) := (sp.Xb φ).idxOf (lhEnd (sp.S2 φ))
  let qcB (φ : Fin 2) := (sp.Yb φ).idxOf (lhStart (sp.S2 φ))
  let b0p := max pwB0 (pcB 0); let b1p := min pwA1 (pcA 1); let b2p := max qwA1 (qcA 1)
  let b3p := min pwA0 (pcA 0); let b4p := max qwA0 (qcA 0); let b5p := min qwB1 (qcB 1)
  let b6p := max pwB1 (pcB 1); let b7p := min qwB0 (qcB 0)
  let outerB (P Q mid : List ℕ) (t bp e bq : ℕ) : List ℕ :=
    lcSlice P (bp + 1) (t + 1) ++ mid ++ lcSlice Q e bq
  let outerF (P Q mid : List ℕ) (t bp e bq : ℕ) : List ℕ := (outerB P Q mid t bp e bq).reverse
  [sp.inG1, (rc 1).inL.reverse, sp.inG4, (rc 0).inL.reverse,
   sp.inG3, (rc 1).inR.reverse, sp.inG2, (rc 0).inR.reverse,
   outerF (sp.Xb 1) (sp.Xb 0) (lhMid sp.W1) pwA1 b1p pwB0 b0p,
   outerB (sp.Xb 1) (sp.Yb 1) (lhMid (sp.S1 1)) (pcA 1) b1p (qcA 1) b2p,
   outerF (sp.Xb 0) (sp.Yb 1) (lhMid sp.W4) pwA0 b3p qwA1 b2p,
   outerB (sp.Xb 0) (sp.Yb 0) (lhMid (sp.S1 0)) (pcA 0) b3p (qcA 0) b4p,
   outerF (sp.Yb 1) (sp.Yb 0) (lhMid sp.W3) qwB1 b5p qwA0 b4p,
   outerB (sp.Yb 1) (sp.Xb 1) (lhMid (sp.S2 1)) (qcB 1) b5p (pcB 1) b6p,
   outerF (sp.Yb 0) (sp.Xb 1) (lhMid sp.W2) qwB0 b7p pwB1 b6p,
   outerB (sp.Yb 0) (sp.Xb 0) (lhMid (sp.S2 0)) (qcB 0) b7p (pcB 0) b0p,
   lcSlice (sp.Xb 0) (b0p + 1) ((sp.Xb 0).length - 1) |>.reverse,
   lcSlice (sp.Xb 1) 1 b1p,
   lcSlice (sp.Yb 1) (b2p + 1) ((sp.Yb 1).length - 1) |>.reverse,
   lcSlice (sp.Xb 0) 1 b3p,
   lcSlice (sp.Yb 0) (b4p + 1) ((sp.Yb 0).length - 1) |>.reverse,
   lcSlice (sp.Yb 1) 1 b5p,
   lcSlice (sp.Xb 1) (b6p + 1) ((sp.Xb 1).length - 1) |>.reverse,
   lcSlice (sp.Yb 0) 1 b7p]

/-- The 8 source-map `otn` lists for the sphere paste cycle, in paste order
`W1, S1 1, W4, S1 0, W3, S2 1, W2, S2 0`. -/
def lhRunSphPasteSlots (sp : LetterHandleSphereDet) : List (List ℕ) :=
  (letterHandlePieceList sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2).map fun pc => pc.otn

/-- Bundled paste/skeleton pure facts for Stage (d) (`lhRunSphereSkelPaste` and `lhRunSphereCells`). -/
structure LhRunSphPasteFacts (idx : Lemma107Idx) (st : LetterHandleStripOut) : Prop where
  hPastesValid :
    LhRunPasteRingValid (lhSkelD idx st)
      (letterHandlePastesDet (lhRcD idx st) (lhSpD idx st).W1 (lhSpD idx st).W2
        (lhSpD idx st).W3 (lhSpD idx st).W4 (lhSpD idx st).S1 (lhSpD idx st).S2)
  hSkelF_ge : 96 ≤ (lhSkelD idx st).F
  hPieces_otn_len : ∀ i < 8,
    let pcs := letterHandlePieceList (lhSpD idx st).W1 (lhSpD idx st).W2 (lhSpD idx st).W3
      (lhSpD idx st).W4 (lhSpD idx st).S1 (lhSpD idx st).S2
    let srcF := [(lhRfA idx).M.F, (lhRfR idx st 1).M.F, (lhRfA idx).M.F, (lhRfR idx st 0).M.F,
      (lhRfA idx).M.F, (lhRfR idx st 1).M.F, (lhRfA idx).M.F, (lhRfR idx st 0).M.F]
    (pcs.getD i (lhSpD idx st).W1).otn.length = srcF.getD i 0 ∧
    (pcs.getD i (lhSpD idx st).W1).side.length = srcF.getD i 0 ∧
    (∀ z ∈ (pcs.getD i (lhSpD idx st).W1).otn, z ≤ (pcs.getD i (lhSpD idx st).W1).piece.F)
  hCorners_lt : ∀ c ∈ lhRunSphSkelCorners (lhRcD idx st) (lhSpD idx st), c < idx.S.graph.n
  hEdges_lt : ∀ u ∈ (lhRunSphSkelEdges (lhRcD idx st) (lhSpD idx st)).flatten, u < idx.S.graph.n

end

public section

private theorem lhRun_csrEdgeLists_eq (edges : List (List ℕ)) :
    csrEdgeLists edges.length (csrListOffs edges) edges.flatten = edges := by
  apply List.ext_getElem (by simp [csrEdgeLists])
  intro e h1 h2
  have he : e < edges.length := by simpa [csrEdgeLists] using h1
  simp only [csrEdgeLists, List.getElem_ofFn]
  have hcl : (csrListOffs edges).length = edges.length + 1 := by simp [csrListOffs]
  have hget : ∀ k ≤ edges.length, (csrListOffs edges).getD k 0 = (edges.take k).flatten.length :=
    fun k hk => by rw [List.getD_eq_getElem _ _ (by wr_omega)]; unfold csrListOffs; rw [List.getElem_ofFn]
  have ho1 := hget e (by wr_omega)
  have ho2 := hget (e + 1) (by wr_omega)
  have hsum : (edges.take e).flatten.length + (edges[e]'he).length =
      (edges.take (e + 1)).flatten.length := by
    rw [List.take_succ_eq_append_getElem he, List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.length_append]
  rw [ho1, ho2, ← hsum, Nat.add_sub_cancel_left]
  have h1' : edges = edges.take e ++ [edges[e]'he] ++ edges.drop (e + 1) := by
    have ha := (List.take_append_drop e edges).symm
    have hb : edges.drop e = edges[e]'he :: edges.drop (e + 1) := List.drop_eq_getElem_cons he
    rw [hb] at ha; simpa only [List.append_assoc, List.cons_append, List.nil_append] using ha
  have hsp : edges.flatten = (edges.take e).flatten ++ edges[e]'he ++ (edges.drop (e + 1)).flatten := by
    have hm := congrArg List.flatten h1'
    rw [List.flatten_append, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil] at hm
    exact hm
  rw [hsp, List.append_assoc, List.drop_left, List.take_left]

theorem lhRunSphSkel_eq_mkBandSkel (rc : Fin 2 → LetterCrossRectDet) (sp : LetterHandleSphereDet) :
    let edges := lhRunSphSkelEdges rc sp
    letterHandleSkelDet rc sp.Xb sp.Yb sp.inG1 sp.inG2 sp.inG3 sp.inG4
      sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2 =
      mkBandSkelDet letterRing8BaseMap letterRing8BaseVCls
        (lhRunSphSkelCorners rc sp)
        (csrEdgeLists 24 (csrListOffs edges) edges.flatten) (by simp [csrEdgeLists]) := by
  intro edges
  have hcsr : csrEdgeLists 24 (csrListOffs edges) edges.flatten = edges :=
    lhRun_csrEdgeLists_eq edges
  simp only [hcsr]
  rfl

private theorem subdivideEdgeSeq_isNode (M : NodeMap) (x : Fin M.F) (vs : List ℕ) (v : ℕ)
    (h : M.IsNode v ∨ v ∈ vs) : (M.subdivideEdgeSeq x vs).IsNode v := by
  induction vs generalizing M with
  | nil =>
    rcases h with h | h
    · exact h
    · cases h
  | cons u rest ih =>
    simp only [NodeMap.subdivideEdgeSeq]
    apply ih
    rcases h with ⟨z, hz⟩ | hmem
    · left
      have hz' : z.1 < (M.subdivideEdge x (some u)).F := by
        show z.1 < M.F + 4; wr_omega
      refine ⟨⟨z.1, hz'⟩, ?_⟩
      have hlab : labCode ((M.subdivideEdge x (some u)).lab ⟨z.1, hz'⟩) = v + 1 := by
        have h1 : labCode ((M.subdivideEdge x (some u)).lab ⟨z.1, hz'⟩) =
            (M.subdivideEdge x (some u)).labN z.1 := by
          simp [NodeMap.labN, hz']
        rw [h1, subdivideEdge_labN, ite_eq_left z.2]
        have h2 : M.labN z.1 = labCode (M.lab z) := by
          simp only [NodeMap.labN, dite_eq_left z.2]
        rw [h2, hz]; rfl
      cases hres : (M.subdivideEdge x (some u)).lab ⟨z.1, hz'⟩ with
      | none => rw [hres] at hlab; simp [labCode] at hlab
      | some w =>
        rw [hres] at hlab
        simp only [labCode] at hlab
        exact congrArg some (by wr_omega)
    · rcases List.mem_cons.mp hmem with rfl | hrest
      · left
        have hF' : M.F < (M.subdivideEdge x (some v)).F := by show M.F < M.F + 4; wr_omega
        refine ⟨⟨M.F, hF'⟩, ?_⟩
        have hlab : labCode ((M.subdivideEdge x (some v)).lab ⟨M.F, hF'⟩) = v + 1 := by
          have h1 : labCode ((M.subdivideEdge x (some v)).lab ⟨M.F, hF'⟩) =
              (M.subdivideEdge x (some v)).labN M.F := by
            simp [NodeMap.labN, hF']
          rw [h1, subdivideEdge_labN]; simp
        cases hres : (M.subdivideEdge x (some v)).lab ⟨M.F, hF'⟩ with
        | none => rw [hres] at hlab; simp [labCode] at hlab
        | some w =>
          rw [hres] at hlab
          simp only [labCode] at hlab
          exact congrArg some (by wr_omega)
      · right; exact hrest

private theorem subEdgesDet_isNode (M0 : NodeMap) (es : List (Fin M0.F × List ℕ)) (v : ℕ)
    (h : M0.IsNode v ∨ ∃ p ∈ es, v ∈ p.2) : (subEdgesDet M0 es).1.IsNode v := by
  induction es using List.reverseRecOn with
  | nil =>
    rcases h with h | ⟨_, hp, _⟩
    · exact h
    · cases hp
  | append_singleton es p ih =>
    unfold subEdgesDet at ih ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    unfold NodeMap.subdivideEdgeList
    apply subdivideEdgeSeq_isNode
    rcases h with h0 | ⟨q, hq, hvq⟩
    · left; exact ih (Or.inl h0)
    · rcases List.mem_append.mp hq with hqe | hqp
      · left; exact ih (Or.inr ⟨q, hqe, hvq⟩)
      · rw [List.mem_singleton] at hqp; subst hqp
        right; exact List.mem_reverse.mpr hvq

private lemma keptFlagsPrefix_len_mono (M : Map) (side : List ℕ) {k1 k2 : ℕ} (h : k1 ≤ k2) :
    (keptFlagsPrefix M side k1).length ≤ (keptFlagsPrefix M side k2).length := by
  unfold keptFlagsPrefix
  have htake : (List.finRange M.F).take k2 =
      (List.finRange M.F).take k1 ++ ((List.finRange M.F).drop k1).take (k2 - k1) := by
    rw [← List.take_add, Nat.add_sub_of_le h]
  rw [htake, List.filter_append, List.length_append]
  wr_omega

private lemma oldToNewPrefix_mem_le (M : Map) (side : List ℕ) (k : ℕ) (hk : k ≤ M.F) :
    ∀ z ∈ oldToNewPrefix M side k, z ≤ (keptFlagsBySide M side).length := by
  induction k with
  | zero =>
    intro z hz
    simp [oldToNewPrefix] at hz
    wr_omega
  | succ m ih =>
    intro z hz
    unfold oldToNewPrefix at hz
    dsimp only at hz
    split_ifs at hz with hm hkeep
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
      rw [List.getElem_set]
      split_ifs
      · have heq : keptFlagsBySide M side = keptFlagsPrefix M side M.F := by
          unfold keptFlagsBySide keptFlagsPrefix
          rw [List.take_of_length_le (by simp)]
        rw [heq]
        exact keptFlagsPrefix_len_mono M side (Nat.le_of_lt hm)
      · exact ih (by wr_omega) _ (List.getElem_mem (by simpa using hj))
    · exact ih (by wr_omega) z hz
    · exact ih (by wr_omega) z hz

set_option maxHeartbeats 600000 in
/-- Derive `LhRunSphPasteFacts idx st` from `idx.ℓ = .handle`, `Lemma107Pre wallBandStepD idx`,
and `lhRunStripPost idx st`. -/
theorem lhRunSphPasteFacts_of (idx : Lemma107Idx) {st : LetterHandleStripOut} (hℓ : idx.ℓ = .handle)
    (hpre : Lemma107Pre wallBandStepD idx) (hst : lhRunStripPost idx st) :
    LhRunSphPasteFacts idx st := by
  have H := letterHandlePre_of idx hℓ hpre
  obtain ⟨_, cc, M_CI0, rem, hhyp⟩ := hst
  obtain ⟨run, hrun⟩ := letterHandleRun_of_hit cc hhyp
  obtain ⟨pc⟩ := lhPasteCert_nonempty hrun
  let sp := lhSpD idx st
  let rc := lhRcD idx st
  let D := pc.X.toChordRing.toRing
  have hB_eq : D.B = lhSkelD idx st := pc.hB.trans (lhSkel_eq hrun pc.hmatch).symm
  have hpcs_eq : letterHandlePastesDet rc sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2 =
      D.detPieces (fun i => (lhPc8 sp i).piece) pc.ψ := by
    refine letterHandlePastesDet_eq rc sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2 D pc.ψ ?_ ?_
    · intro i
      have hfs := pc.hfs ⟨i.1 + 2, by wr_omega⟩
      fin_cases i <;> exact hfs
    · intro i
      rw [lhCorners_eq hrun pc.ch i]
      exact pc.hg i
  have hValid : LhRunPasteRingValid (lhSkelD idx st)
      (letterHandlePastesDet rc sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2) := by
    rw [← hB_eq, hpcs_eq]
    exact lhRunPasteRingValid_of_ringData D (fun i => (lhPc8 sp i).piece) pc.ψ
  have hsk_raw : lhSkelD idx st = mkBandSkelDet letterRing8BaseMap letterRing8BaseVCls
      (lhRunSphSkelCorners rc sp) (lhRunSphSkelEdges rc sp) (by show 4 * 24 ≤ 96; wr_omega) := by
    have h1 := lhRunSphSkel_eq_mkBandSkel rc sp
    have hcsr : csrEdgeLists 24 (csrListOffs (lhRunSphSkelEdges rc sp))
        (lhRunSphSkelEdges rc sp).flatten = lhRunSphSkelEdges rc sp :=
      lhRun_csrEdgeLists_eq (lhRunSphSkelEdges rc sp)
    simp only [hcsr] at h1
    exact h1
  have hSkelF_ge : 96 ≤ (lhSkelD idx st).F := by
    rw [hsk_raw]
    unfold mkBandSkelDet
    rw [subEdgesDet_F]
    have hbase : (mkBaseNodeMapDet letterRing8BaseMap letterRing8BaseVCls
        (lhRunSphSkelCorners rc sp)).F = 96 := rfl
    wr_omega
  have hOtn : ∀ i < 8,
      let pcs := letterHandlePieceList sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2
      let srcF := [(lhRfA idx).M.F, (lhRfR idx st 1).M.F, (lhRfA idx).M.F, (lhRfR idx st 0).M.F,
        (lhRfA idx).M.F, (lhRfR idx st 1).M.F, (lhRfA idx).M.F, (lhRfR idx st 0).M.F]
      (pcs.getD i sp.W1).otn.length = srcF.getD i 0 ∧
      (pcs.getD i sp.W1).side.length = srcF.getD i 0 ∧
      (∀ z ∈ (pcs.getD i sp.W1).otn, z ≤ (pcs.getD i sp.W1).piece.F) := by
    intro i hi
    have hbc : ∀ (M : NodeMap) (f : Fin M.F) (Ω : List ℕ) (Φ nds : List ℕ),
        let c := lcBuildChordPiece M f.1 Ω Φ nds
        c.otn.length = M.F ∧ c.side.length = M.F ∧ ∀ z ∈ c.otn, z ≤ c.piece.F := by
      intro M f Ω Φ nds
      unfold lcBuildChordPiece
      dsimp only
      rw [dite_eq_left f.2]
      unfold lcPeelDet
      dsimp only
      refine ⟨oldToNewPrefix_length M.toMap _ M.F, by simp [lcSideMaskDet], fun z hz => ?_⟩
      simpa [concretePeelMap] using oldToNewPrefix_mem_le M.toMap _ M.F (le_refl _) z hz
    have hmA : (lhRfA idx).M = (lhSetup hrun).msA.M'.toNodeMap := (lhRfA_meta hrun).1
    have hmR : ∀ φ, (lhRfR idx st φ).M = ((lhSetup hrun).msR φ).M'.toNodeMap :=
      fun φ => (lhRfR_meta hrun φ).1
    interval_cases i
    · change (sp.W1.otn.length = (lhRfA idx).M.F ∧ sp.W1.side.length = (lhRfA idx).M.F ∧
        ∀ z ∈ sp.W1.otn, z ≤ sp.W1.piece.F)
      rw [lhSpD_W1 hrun, hmA]; exact hbc _ _ _ _ _
    · change ((sp.S1 1).otn.length = (lhRfR idx st 1).M.F ∧ (sp.S1 1).side.length = (lhRfR idx st 1).M.F ∧
        ∀ z ∈ (sp.S1 1).otn, z ≤ (sp.S1 1).piece.F)
      rw [lhSpD_S1 hrun 1, hmR 1]; exact hbc _ _ _ _ _
    · change (sp.W4.otn.length = (lhRfA idx).M.F ∧ sp.W4.side.length = (lhRfA idx).M.F ∧
        ∀ z ∈ sp.W4.otn, z ≤ sp.W4.piece.F)
      rw [lhSpD_W4 hrun, hmA]; exact hbc _ _ _ _ _
    · change ((sp.S1 0).otn.length = (lhRfR idx st 0).M.F ∧ (sp.S1 0).side.length = (lhRfR idx st 0).M.F ∧
        ∀ z ∈ (sp.S1 0).otn, z ≤ (sp.S1 0).piece.F)
      rw [lhSpD_S1 hrun 0, hmR 0]; exact hbc _ _ _ _ _
    · change (sp.W3.otn.length = (lhRfA idx).M.F ∧ sp.W3.side.length = (lhRfA idx).M.F ∧
        ∀ z ∈ sp.W3.otn, z ≤ sp.W3.piece.F)
      rw [lhSpD_W3 hrun, hmA]; exact hbc _ _ _ _ _
    · change ((sp.S2 1).otn.length = (lhRfR idx st 1).M.F ∧ (sp.S2 1).side.length = (lhRfR idx st 1).M.F ∧
        ∀ z ∈ (sp.S2 1).otn, z ≤ (sp.S2 1).piece.F)
      rw [lhSpD_S2 hrun 1, hmR 1]; exact hbc _ _ _ _ _
    · change (sp.W2.otn.length = (lhRfA idx).M.F ∧ sp.W2.side.length = (lhRfA idx).M.F ∧
        ∀ z ∈ sp.W2.otn, z ≤ sp.W2.piece.F)
      rw [lhSpD_W2 hrun, hmA]; exact hbc _ _ _ _ _
    · change ((sp.S2 0).otn.length = (lhRfR idx st 0).M.F ∧ (sp.S2 0).side.length = (lhRfR idx st 0).M.F ∧
        ∀ z ∈ (sp.S2 0).otn, z ≤ (sp.S2 0).piece.F)
      rw [lhSpD_S2 hrun 0, hmR 0]; exact hbc _ _ _ _ _
  have hSkel_node_lt : ∀ v, (lhSkelD idx st).IsNode v → v < idx.S.graph.n := by
    intro v hv
    rw [← hB_eq] at hv
    exact pc.X.nodes_lt v ((D.fin.nodes v).mpr (Or.inl hv))
  have hCorners_lt : ∀ c ∈ lhRunSphSkelCorners rc sp, c < idx.S.graph.n := by
    intro c hc
    apply hSkel_node_lt c
    rw [hsk_raw]; unfold mkBandSkelDet
    apply subEdgesDet_isNode
    left
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have hj16 : j < 16 := by simpa [lhRunSphSkelCorners] using hj
    have hrep : ∃ z0 : Fin 96, letterRing8BaseVCls.getD z0.1 0 = j := by
      interval_cases j
      · exact ⟨⟨0, by wr_omega⟩, rfl⟩
      · exact ⟨⟨1, by wr_omega⟩, rfl⟩
      · exact ⟨⟨5, by wr_omega⟩, rfl⟩
      · exact ⟨⟨9, by wr_omega⟩, rfl⟩
      · exact ⟨⟨13, by wr_omega⟩, rfl⟩
      · exact ⟨⟨17, by wr_omega⟩, rfl⟩
      · exact ⟨⟨21, by wr_omega⟩, rfl⟩
      · exact ⟨⟨25, by wr_omega⟩, rfl⟩
      · exact ⟨⟨32, by wr_omega⟩, rfl⟩
      · exact ⟨⟨33, by wr_omega⟩, rfl⟩
      · exact ⟨⟨37, by wr_omega⟩, rfl⟩
      · exact ⟨⟨41, by wr_omega⟩, rfl⟩
      · exact ⟨⟨45, by wr_omega⟩, rfl⟩
      · exact ⟨⟨49, by wr_omega⟩, rfl⟩
      · exact ⟨⟨53, by wr_omega⟩, rfl⟩
      · exact ⟨⟨57, by wr_omega⟩, rfl⟩
    rcases hrep with ⟨z0, hz0⟩
    refine ⟨⟨z0.1, z0.2⟩, ?_⟩
    change some ((lhRunSphSkelCorners rc sp).getD (letterRing8BaseVCls.getD z0.1 0) 0) = _
    rw [hz0, List.getD_eq_getElem _ _ hj]
  have hEdges_lt : ∀ u ∈ (lhRunSphSkelEdges rc sp).flatten, u < idx.S.graph.n := by
    intro u hu
    apply hSkel_node_lt u
    rw [hsk_raw]; unfold mkBandSkelDet
    apply subEdgesDet_isNode
    right
    rcases List.mem_flatten.mp hu with ⟨el, hel, huel⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hel
    refine ⟨(⟨4 * j, by have : (lhRunSphSkelEdges rc sp).length = 24 := rfl; change 4 * j < 96; wr_omega⟩,
        (lhRunSphSkelEdges rc sp)[j]'hj), ?_, huel⟩
    unfold mkEdgeSubList
    rw [List.mem_ofFn]
    exact ⟨⟨j, hj⟩, rfl⟩
  exact ⟨hValid, hSkelF_ge, hOtn, hCorners_lt, hEdges_lt⟩

end

/-! ## 3. `lhRunWriteRing8Base`: Write 96-Word Base Tables of `letterRing8` -/

@[expose] public section

/-- Write the 96-word `letterRing8BaseT1` at `pT1` and 96-word `letterRing8BaseVCls` at `pVCls`
in an 8-iteration `O(1)` loop. -/
wram_def lhRunWriteRing8Base (pT1, pVCls) {
  for e in 0 .. 8 {
    prev := (e + 7) % 8
    nxt := (e + 1) % 8
    z := 4 * e
    -- Inner cycle edge `e` (flags `4e .. 4e+3`)
    mem[pT1 + z + 0] := 4 * prev + 1
    mem[pT1 + z + 1] := 4 * nxt
    mem[pT1 + z + 2] := 64 + z
    mem[pT1 + z + 3] := 64 + 4 * nxt + 2
    mem[pVCls + z + 0] := e
    mem[pVCls + z + 1] := nxt
    mem[pVCls + z + 2] := e
    mem[pVCls + z + 3] := nxt
    -- Outer cycle edge `e` (flags `32 + 4e .. 32 + 4e + 3`)
    mem[pT1 + 32 + z + 0] := 32 + 4 * prev + 1
    mem[pT1 + 32 + z + 1] := 32 + 4 * nxt
    mem[pT1 + 32 + z + 2] := 64 + z + 1
    mem[pT1 + 32 + z + 3] := 64 + 4 * nxt + 3
    mem[pVCls + 32 + z + 0] := 8 + e
    mem[pVCls + 32 + z + 1] := 8 + nxt
    mem[pVCls + 32 + z + 2] := 8 + e
    mem[pVCls + 32 + z + 3] := 8 + nxt
    -- Seam edge `e` (flags `64 + 4e .. 64 + 4e + 3`)
    mem[pT1 + 64 + z + 0] := z + 2
    mem[pT1 + 64 + z + 1] := 32 + z + 2
    mem[pT1 + 64 + z + 2] := 4 * prev + 3
    mem[pT1 + 64 + z + 3] := 32 + 4 * prev + 3
    mem[pVCls + 64 + z + 0] := e
    mem[pVCls + 64 + z + 1] := 8 + e
    mem[pVCls + 64 + z + 2] := e
    mem[pVCls + 64 + z + 3] := 8 + e
  }
  return 96
}

/-- Specification of `lhRunWriteRing8Base`. -/
def lhRunWriteRing8BaseSpec (w : ℕ) : Spec Unit where
  pre := fun _ args =>
    ⨆ (pT1 : ℕ) (pVCls : ℕ),
      ⌜args = [pT1, pVCls] ∧ pT1 + 96 < 2 ^ w ∧ pVCls + 96 < 2 ^ w ∧ 96 < 2 ^ w⌝ *
      Assn.free pT1 96 * Assn.free pVCls 96
  post := fun _ args ret =>
    ⨆ (pT1 : ℕ) (pVCls : ℕ),
      ⌜args = [pT1, pVCls] ∧ ret = 96⌝ *
      Assn.list pT1 letterRing8BaseT1 * Assn.list pVCls letterRing8BaseVCls

/-- Cost of `lhRunWriteRing8Base`: `O(1)`. -/
def lhRunWriteRing8BaseCost : ℕ := 2700

end

private def ring8T1Pref (k : ℕ) : List ℕ :=
  (letterRing8BaseT1.take (4 * k) ++ List.replicate (32 - 4 * k) 0) ++
  ((letterRing8BaseT1.drop 32).take (4 * k) ++ List.replicate (32 - 4 * k) 0) ++
  ((letterRing8BaseT1.drop 64).take (4 * k) ++ List.replicate (32 - 4 * k) 0)

private def ring8VClsPref (k : ℕ) : List ℕ :=
  (letterRing8BaseVCls.take (4 * k) ++ List.replicate (32 - 4 * k) 0) ++
  ((letterRing8BaseVCls.drop 32).take (4 * k) ++ List.replicate (32 - 4 * k) 0) ++
  ((letterRing8BaseVCls.drop 64).take (4 * k) ++ List.replicate (32 - 4 * k) 0)

private lemma ring8Pref_zero :
    ring8T1Pref 0 = List.replicate 96 0 ∧ ring8VClsPref 0 = List.replicate 96 0 := by decide

private lemma ring8Pref_eight :
    ring8T1Pref 8 = letterRing8BaseT1 ∧ ring8VClsPref 8 = letterRing8BaseVCls := by decide

private lemma ring8T1_step (e : ℕ) (he : e < 8) :
    let prev := (e + 7) % 8
    let nxt := (e + 1) % 8
    ((((((((((((ring8T1Pref e).set (4 * e) (4 * prev + 1)).set (4 * e + 1) (4 * nxt)).set
      (4 * e + 2) (64 + 4 * e)).set (4 * e + 3) (64 + 4 * nxt + 2)).set
      (4 * e + 32) (32 + 4 * prev + 1)).set (4 * e + 33) (32 + 4 * nxt)).set
      (4 * e + 34) (64 + 4 * e + 1)).set (4 * e + 35) (64 + 4 * nxt + 3)).set
      (4 * e + 64) (4 * e + 2)).set (4 * e + 65) (32 + 4 * e + 2)).set
      (4 * e + 66) (4 * prev + 3)).set (4 * e + 67) (32 + 4 * prev + 3) =
      ring8T1Pref (e + 1) := by
  interval_cases e <;> decide

private lemma ring8VCls_step (e : ℕ) (he : e < 8) :
    let prev := (e + 7) % 8
    let nxt := (e + 1) % 8
    let _ := prev
    ((((((((((((ring8VClsPref e).set (4 * e) e).set (4 * e + 1) nxt).set
      (4 * e + 2) e).set (4 * e + 3) nxt).set
      (4 * e + 32) (8 + e)).set (4 * e + 33) (8 + nxt)).set
      (4 * e + 34) (8 + e)).set (4 * e + 35) (8 + nxt)).set
      (4 * e + 64) e).set (4 * e + 65) (8 + e)).set
      (4 * e + 66) e).set (4 * e + 67) (8 + e) =
      ring8VClsPref (e + 1) := by
  interval_cases e <;> decide

private lemma ring8Pref_lens (e : ℕ) (he : e ≤ 8) :
    (ring8T1Pref e).length = 96 ∧ (ring8VClsPref e).length = 96 := by
  interval_cases e <;> decide

set_option maxHeartbeats 800000 in
public theorem lhRunWriteRing8Base_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lhRunWriteRing8Base) :
    Meets w p fn ((lhRunWriteRing8BaseSpec w).withCost fun _ _ => lhRunWriteRing8BaseCost) := by
  sep_enter _ with hpT1 hpV hw96
  dsimp only [lhRunWriteRing8BaseCost] at *
  sep_apply (show Assn.free pT1 96 = Assn.list pT1 (ring8T1Pref 0) by
    rw [ring8Pref_zero.1]; rfl)
  sep_apply (show Assn.free pVCls 96 = Assn.list pVCls (ring8VClsPref 0) by
    rw [ring8Pref_zero.2]; rfl)
  sep_for (fun e (st0 : ℕ × ℕ × ℕ) =>
    ⟨[pT1, pVCls, e, st0.1, st0.2.1, st0.2.2],
     e ≤ 8, 320 * (8 - e) + 20,
     [Assn.list pT1 (ring8T1Pref e), Assn.list pVCls (ring8VClsPref e)]⟩) with ⟨prev0, nxt0, z0⟩
  · have hls := ring8Pref_lens e (by wr_omega)
    have hT1s := ring8T1_step e (by wr_omega)
    have hVCs := ring8VCls_step e (by wr_omega)
    have hprev : (e + 7) % 8 < 8 := Nat.mod_lt _ (by wr_omega)
    have hnxt : (e + 1) % 8 < 8 := Nat.mod_lt _ (by wr_omega)
    generalize ht1 : ring8T1Pref e = t1 at hls hT1s ⊢
    generalize hvc : ring8VClsPref e = vc at hls hVCs ⊢
    repeat sep_step
  · rw [ring8Pref_eight.1, ring8Pref_eight.2]
    sep_run

/-! ## 4. Callee Specification for `lhBuildChordPieces` (`lhRunBuildChordPiecesSpec`) -/

@[expose] public section

/-- Separation-logic ownership of a list of `List ℕ` arrays at the corresponding pointers. -/
def lhRunListArrAssn : List ℕ → List (List ℕ) → Assn
  | [], _ => Assn.emp
  | _, [] => Assn.emp
  | p :: ps, l :: ls => Assn.list p l * lhRunListArrAssn ps ls

theorem lhRunListArrAssn_split (ptrs : List ℕ) (ls : List (List ℕ)) (i : ℕ)
    (hi : i < ls.length) (hpl : ptrs.length = ls.length) :
    lhRunListArrAssn ptrs ls =
      lhRunListArrAssn (ptrs.take i) (ls.take i) *
      Assn.list (ptrs.getD i 0) (ls[i]'hi) *
      lhRunListArrAssn (ptrs.drop (i + 1)) (ls.drop (i + 1)) := by
  induction ptrs generalizing ls i with
  | nil => cases ls <;> simp at hi hpl
  | cons p ps ih =>
    cases ls with
    | nil => simp at hi
    | cons l ls' =>
      cases i with
      | zero =>
        simp only [lhRunListArrAssn, List.take_zero, List.drop_succ_cons, List.drop_zero,
          List.getD_cons_zero, List.getElem_cons_zero]
        rw [show Assn.emp = (1 : Assn) from rfl, one_mul]
      | succ j =>
        simp only [List.length_cons] at hi hpl
        have h1 := ih ls' j (by wr_omega) (by wr_omega)
        simp only [lhRunListArrAssn, List.take_succ_cons, List.drop_succ_cons,
          List.getD_cons_succ, List.getElem_cons_succ]
        rw [h1, ← mul_assoc, ← mul_assoc]

/-- Pointer record returned by `lhBuildChordPieces`:
the 8 chord pieces, boundaries, gaps, 48-word chord descriptor, 8 piece glue flags, the 16-corner /
24-edge CSR skeleton input for `letterHandleSkelDet`, and the 8 cycle-order piece maps / sides /
`otn` tables. -/
structure LhRunChordBuildPtrs where
  pChDesc : ℕ
  pXbA : ℕ
  pYbA : ℕ
  pLamA : ℕ
  pXbB : ℕ
  pYbB : ℕ
  pLamB : ℕ
  pOmC : ℕ
  pInG1 : ℕ
  pInG2 : ℕ
  pInG3 : ℕ
  pInG4 : ℕ
  w1 : LhRunChordPtrs
  w2 : LhRunChordPtrs
  w3 : LhRunChordPtrs
  w4 : LhRunChordPtrs
  sA1 : LhRunChordPtrs
  sA2 : LhRunChordPtrs
  sB1 : LhRunChordPtrs
  sB2 : LhRunChordPtrs
  pXs : ℕ
  pCorners : ℕ
  pOffs : ℕ
  pFlat : ℕ
  pPieces : ℕ
  piecePtrs : List ℕ
  pSides : ℕ
  sidePtrs : List ℕ
  pOtns : ℕ
  otnPtrs : List ℕ

/-- The 48-word chord descriptor at `pt.pChDesc`. -/
def LhRunChordBuildPtrs.chDesc (pt : LhRunChordBuildPtrs) (sp : LetterHandleSphereDet) : List ℕ :=
  pt.w1.desc sp.W1 ++ pt.w2.desc sp.W2 ++ pt.w3.desc sp.W3 ++ pt.w4.desc sp.W4 ++
  pt.sA1.desc (sp.S1 0) ++ pt.sA2.desc (sp.S2 0) ++
  pt.sB1.desc (sp.S1 1) ++ pt.sB2.desc (sp.S2 1)

/-- The 32-word summary written at `pMeta` by `lhBuildChordPieces`: 12 scalars (indices `0..11`:
`|Xb0|, |Yb0|, |Λ0|, |Xb1|, |Yb1|, |Λ1|, |Ωc|, |inG1|..|inG4|, fa`), `flatLen` (index `12`),
and 19 table pointers (`pChDesc, pXbA..pInG4, pXs, pCorners, pOffs, pFlat, pPieces, pSides, pOtns`,
indices `13..31`). -/
def LhRunChordBuildPtrs.metaWords (pt : LhRunChordBuildPtrs) (rc : Fin 2 → LetterCrossRectDet)
    (sp : LetterHandleSphereDet) : List ℕ :=
  [(sp.Xb 0).length, (sp.Yb 0).length, (sp.Λ 0).length,
   (sp.Xb 1).length, (sp.Yb 1).length, (sp.Λ 1).length,
   sp.Ωc.length, sp.inG1.length, sp.inG2.length, sp.inG3.length, sp.inG4.length, sp.fa,
   (lhRunSphSkelEdges rc sp).flatten.length,
   pt.pChDesc,
   pt.pXbA, pt.pYbA, pt.pLamA, pt.pXbB, pt.pYbB, pt.pLamB,
   pt.pOmC, pt.pInG1, pt.pInG2, pt.pInG3, pt.pInG4,
   pt.pXs, pt.pCorners, pt.pOffs, pt.pFlat,
   pt.pPieces, pt.pSides, pt.pOtns]

/-- Persistent chord/bank/gap tables kept in `lhRunSphereTabs`. -/
def lhRunChordKeepTabs (sp : LetterHandleSphereDet) (pt : LhRunChordBuildPtrs) : Assn :=
  Assn.list pt.pChDesc (pt.chDesc sp) *
  Assn.list pt.pXbA (sp.Xb 0) * Assn.list pt.pYbA (sp.Yb 0) * Assn.list pt.pLamA (sp.Λ 0) *
  Assn.list pt.pXbB (sp.Xb 1) * Assn.list pt.pYbB (sp.Yb 1) * Assn.list pt.pLamB (sp.Λ 1) *
  Assn.list pt.pOmC sp.Ωc *
  Assn.list pt.pInG1 sp.inG1 * Assn.list pt.pInG2 sp.inG2 *
  Assn.list pt.pInG3 sp.inG3 * Assn.list pt.pInG4 sp.inG4 *
  lhRunChordTabs sp.W1 pt.w1 * lhRunChordTabs sp.W2 pt.w2 *
  lhRunChordTabs sp.W3 pt.w3 * lhRunChordTabs sp.W4 pt.w4 *
  lhRunChordTabs (sp.S1 0) pt.sA1 * lhRunChordTabs (sp.S2 0) pt.sA2 *
  lhRunChordTabs (sp.S1 1) pt.sB1 * lhRunChordTabs (sp.S2 1) pt.sB2

/-- Transient skeleton/paste/piece tables emitted by `lhBuildChordPieces` (folded into Stage (d)
`junk` once `bandBuildSkelMain`, `lhRunPasteRing`, and `lcPieceCells` finish). -/
def lhRunChordSkelTabs (rc : Fin 2 → LetterCrossRectDet) (sp : LetterHandleSphereDet)
    (pt : LhRunChordBuildPtrs) : Assn :=
  let edges := lhRunSphSkelEdges rc sp
  let pieces := letterHandlePieceList sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2
  let pastes := letterHandlePastesDet rc sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2
  Assn.list pt.pXs (pastes.map fun pc => pc.2.2) *
  Assn.list pt.pCorners (lhRunSphSkelCorners rc sp) *
  Assn.list pt.pOffs (csrListOffs edges) *
  Assn.list pt.pFlat edges.flatten *
  Assn.list pt.pPieces pt.piecePtrs *
  lhRunPieceMapsAssn pt.piecePtrs pastes *
  Assn.list pt.pSides pt.sidePtrs *
  lhRunListArrAssn pt.sidePtrs (pieces.map fun pc => pc.side) *
  Assn.list pt.pOtns pt.otnPtrs *
  lhRunListArrAssn pt.otnPtrs (pieces.map fun pc => pc.otn)

/-- Fit predicate for all pointers returned by `lhBuildChordPieces`. -/
def LhRunChordBuildPtrs.Fits (pt : LhRunChordBuildPtrs) (rc : Fin 2 → LetterCrossRectDet)
    (sp : LetterHandleSphereDet) (w : ℕ) : Prop :=
  let edges := lhRunSphSkelEdges rc sp
  let pieces := letterHandlePieceList sp.W1 sp.W2 sp.W3 sp.W4 sp.S1 sp.S2
  pt.pChDesc + 48 < 2 ^ w ∧
  pt.pXbA + (sp.Xb 0).length < 2 ^ w ∧ pt.pYbA + (sp.Yb 0).length < 2 ^ w ∧
  pt.pLamA + (sp.Λ 0).length < 2 ^ w ∧
  pt.pXbB + (sp.Xb 1).length < 2 ^ w ∧ pt.pYbB + (sp.Yb 1).length < 2 ^ w ∧
  pt.pLamB + (sp.Λ 1).length < 2 ^ w ∧
  pt.pOmC + sp.Ωc.length < 2 ^ w ∧
  pt.pInG1 + sp.inG1.length < 2 ^ w ∧ pt.pInG2 + sp.inG2.length < 2 ^ w ∧
  pt.pInG3 + sp.inG3.length < 2 ^ w ∧ pt.pInG4 + sp.inG4.length < 2 ^ w ∧
  pt.w1.Fits sp.W1 w ∧ pt.w2.Fits sp.W2 w ∧ pt.w3.Fits sp.W3 w ∧ pt.w4.Fits sp.W4 w ∧
  pt.sA1.Fits (sp.S1 0) w ∧ pt.sA2.Fits (sp.S2 0) w ∧
  pt.sB1.Fits (sp.S1 1) w ∧ pt.sB2.Fits (sp.S2 1) w ∧
  pt.pXs + 8 < 2 ^ w ∧ pt.pCorners + 16 < 2 ^ w ∧
  pt.pOffs + 25 < 2 ^ w ∧ pt.pFlat + edges.flatten.length < 2 ^ w ∧
  pt.pPieces + 8 < 2 ^ w ∧ pt.piecePtrs.length = 8 ∧
  (∀ i < 8, pt.piecePtrs.getD i 0 + 1 + 4 * (pieces.getD i sp.W1).piece.F < 2 ^ w) ∧
  pt.pSides + 8 < 2 ^ w ∧ pt.sidePtrs.length = 8 ∧
  (∀ i < 8, pt.sidePtrs.getD i 0 + (pieces.getD i sp.W1).side.length < 2 ^ w) ∧
  pt.pOtns + 8 < 2 ^ w ∧ pt.otnPtrs.length = 8 ∧
  (∀ i < 8, pt.otnPtrs.getD i 0 + (pieces.getD i sp.W1).otn.length < 2 ^ w)

/-- Input index for callee spec `lhRunBuildChordPiecesSpec` (for `lhBuildChordPieces`). -/
structure LhRunBuildChordPiecesInput where
  idx : Lemma107Idx
  st : LetterHandleStripOut
  pIn : LhRunInputPtrs
  pCr : LhRunCropPtrs
  pRc0 : LhRunRectPtrs
  pRc1 : LhRunRectPtrs
  pRf : LhRunRefinePtrs
  rem : ℕ

/-- Heap space budget for `lhBuildChordPieces` (linear in graph, map, and encoding sizes). -/
noncomputable def lhRunBuildChordPiecesSpace (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  let rc := lhRcD idx st
  let rfA := lhRfA idx
  let rfR := lhRfR idx st
  let sp := lhSpD idx st
  let edges := lhRunSphSkelEdges rc sp
  100 * (idx.S.graph.n + idx.S.graph.m + idx.cylEnc.length +
    rfA.M.F + (rfR 0).M.F + (rfR 1).M.F + edges.flatten.length + 1)

/-- Linear cost bound for `lhBuildChordPieces` (explicit numeral constant). -/
noncomputable def lhRunBuildChordPiecesCost (idx : Lemma107Idx) (st : LetterHandleStripOut) : ℕ :=
  let rc := lhRcD idx st
  let rfA := lhRfA idx
  let rfR := lhRfR idx st
  let sp := lhSpD idx st
  let edges := lhRunSphSkelEdges rc sp
  12000 * (idx.S.graph.n + idx.S.graph.m + idx.cylEnc.length +
    rfA.M.F + (rfR 0).M.F + (rfR 1).M.F + edges.flatten.length + 1)

/-- Callee specification for `lhBuildChordPieces`: reads Stages (a)–(c) tables, computes the 4
extra-level arcs, the 8 chord pieces `W1..W4, S1 0/1, S2 0/1`, banks/gaps
`Xb, Yb, Λ, Ωc, inG1..inG4`, glue flags `pXs`, and `letterHandleSkelDet` CSR inputs
`(pCorners, pOffs, pFlat)`, writing the 29-word summary at `pMeta` and returning the updated bump
pointer `ret`. -/
def lhRunBuildChordPiecesSpec (w : ℕ) : Spec LhRunBuildChordPiecesInput where
  pre := fun x args =>
    ⨆ (hp : ℕ) (pMeta : ℕ),
      let cr := letterHandleCropDet x.idx
      let rc := lhRcD x.idx x.st
      let space := lhRunBuildChordPiecesSpace x.idx x.st
      ⌜args = [x.pIn.cylPtr, x.pCr.pDesc, x.pRc0.pDesc, x.pRc1.pDesc,
          x.pRf.ann.pDesc, x.pRf.recA.pDesc, x.pRf.recB.pDesc, hp, pMeta] ∧
        x.idx.ℓ = .handle ∧ Lemma107Pre wallBandStepD x.idx ∧ lhRunStripPost x.idx x.st ∧
        x.pIn.Fits x.idx w ∧ x.pCr.Fits x.idx w ∧
        x.pRc0.Fits x.idx.S.graph (rc 0) w ∧ x.pRc1.Fits x.idx.S.graph (rc 1) w ∧
        x.pRf.Fits x.idx cr rc w ∧
        hp + space + x.rem < 2 ^ w ∧ pMeta + 32 < 2 ^ w ∧ 128 < 2 ^ w⌝ *
      lhRunInputTabs x.idx x.pIn *
      lhRunCropTabs x.idx x.pCr *
      lhRunRectTabs x.idx.S.graph (rc 0) x.pRc0 *
      lhRunRectTabs x.idx.S.graph (rc 1) x.pRc1 *
      lhRunRefineTabs x.idx cr rc x.pRf *
      Assn.free hp (space + x.rem) *
      Assn.free pMeta 32
  post := fun x args ret =>
    ⨆ (hp : ℕ) (pMeta : ℕ) (po : LhRunChordBuildPtrs) (junk : Assn),
      let cr := letterHandleCropDet x.idx
      let rc := lhRcD x.idx x.st
      let sp := lhSpD x.idx x.st
      let space := lhRunBuildChordPiecesSpace x.idx x.st
      ⌜args = [x.pIn.cylPtr, x.pCr.pDesc, x.pRc0.pDesc, x.pRc1.pDesc,
          x.pRf.ann.pDesc, x.pRf.recA.pDesc, x.pRf.recB.pDesc, hp, pMeta] ∧
        hp ≤ ret ∧ ret ≤ hp + space ∧ po.Fits rc sp w ∧
        lhRunChordKeepTabs sp po * lhRunChordSkelTabs rc sp po * junk ≤ Assn.block hp (ret - hp)⌝ *
      lhRunInputTabs x.idx x.pIn *
      lhRunCropTabs x.idx x.pCr *
      lhRunRectTabs x.idx.S.graph (rc 0) x.pRc0 *
      lhRunRectTabs x.idx.S.graph (rc 1) x.pRc1 *
      lhRunRefineTabs x.idx cr rc x.pRf *
      lhRunChordKeepTabs sp po *
      lhRunChordSkelTabs rc sp po *
      junk *
      Assn.free ret (hp + space + x.rem - ret) *
      Assn.list pMeta (po.metaWords rc sp)

end

end MinorDecomp
