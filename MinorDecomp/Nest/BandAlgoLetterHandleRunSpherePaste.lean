/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterBuildProcs
public import MinorDecomp.Nest.BandAlgoPasteTwo
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePrims
import all MinorDecomp.Surface.PasteWords
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Tracked Multi-Piece Simple-Face Paste Cycle (`BandAlgoLetterHandleRunPaste`)

Implements and verifies `lhRunPasteRing`: a single linear-time Word-RAM loop executing
`letterPasteRingDet B pcs` (`pcs.foldl letterPasteStepDet (B, id, [])`) for any `k > 0` pieces
(`k = 8` for the handle sphere in Stage (d), `k = 4` for the handle host in Stage (e)).

At each step `i < k`, `lhRunPasteRing` calls:
- `pcPeriod` to measure `M_i.faceLength q_i`,
- `lbSimplePaste` (`NodeMap.pasteN`) to glue piece `P_i` at `x_i` into `M_i` at `q_i`,
- `lbRemapFlags` twice to remap a single contiguous tracked buffer `pTrack` holding
  `[q_0, ..., q_{k-1}] ++ extras ++ slot_0 ++ ... ++ slot_{k-1}` through `pasteInLN` and
  `pasteInRN` (using the full `F + 1`-entry rank tables, so `z ≤ F` is unconditionally preserved!).

After all `k` steps:
- `pFinal` (written to `mem[pOutPtr]`) holds `(letterPasteRingDet B pcs).1.encode`;
- `pTrack` holds `(qs.map liftB) ++ (extras.map liftB) ++ flatMap (i => slot_i.map (liftP i))`;
- `junk` satisfies `Assn.list pFinal P.encode * junk ≤ Assn.block hp0 (ret - hp0)`.

Total time is `k * (700 * totF + 120 * trackLen + 1100) + 120` (`O(totF + trackLen + 1)` for
fixed `k ∈ {4, 8}`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest

/-! ## 1. Pure Definitions and Spec -/

@[expose] public section

/-- State of `letterPasteRingDet B pcs` after the first `i` pastes. -/
noncomputable def lhRunPastePref (B : NodeMap) (pcs : List (ℕ × NodeMap × ℕ)) (i : ℕ) :
    NodeMap × (ℕ → ℕ) × List (ℕ → ℕ) :=
  (pcs.take i).foldl letterPasteStepDet (B, id, [])

/-- Sum of flag counts `B.F + ∑_{pc ∈ pcs} pc.2.1.F`. -/
def lhRunPasteTotF (B : NodeMap) (pcs : List (ℕ × NodeMap × ℕ)) : ℕ :=
  B.F + (pcs.map fun pc => pc.2.1.F).sum

/-- Total tracked-buffer length `|pcs| + |extras| + ∑ |slot_j|`. -/
def lhRunPasteTrackLen (pcs : List (ℕ × NodeMap × ℕ)) (extras : List ℕ) (slots : List (List ℕ)) :
    ℕ :=
  pcs.length + extras.length + slots.flatten.length

/-- Separating conjunction of the `k` piece-map encodings at pointers `pPtrs`. -/
def lhRunPieceMapsAssn : List ℕ → List (ℕ × NodeMap × ℕ) → Assn
  | [], [] => Assn.emp
  | p :: ps, pc :: pcs => Assn.list p pc.2.1.encode * lhRunPieceMapsAssn ps pcs
  | _, _ => Assn.emp

/-- Step-by-step simple-face paste validity predicate for `letterPasteRingDet B pcs`. -/
def LhRunPasteRingValid (B : NodeMap) (pcs : List (ℕ × NodeMap × ℕ)) : Prop :=
  B.IsClosed ∧
  ∀ i (hi : i < pcs.length),
    let st := lhRunPastePref B pcs i
    let pc := pcs[i]'hi
    ∃ (hq : st.2.1 pc.1 < st.1.F) (hx : pc.2.2 < pc.2.1.F),
      st.1.IsClosed ∧ pc.2.1.IsClosed ∧
      st.1.faceLength ⟨st.2.1 pc.1, hq⟩ = pc.2.1.faceLength ⟨pc.2.2, hx⟩ ∧
      st.1.IsSimpleFace ⟨st.2.1 pc.1, hq⟩ ∧
      pc.2.1.IsSimpleFace ⟨pc.2.2, hx⟩

/-- Tracked active prefix (already mapped into `M_i`) after `i` pastes. -/
noncomputable def lhRunPasteTrackActive (B : NodeMap) (pcs : List (ℕ × NodeMap × ℕ))
    (extras : List ℕ) (slots : List (List ℕ)) (i : ℕ) : List ℕ :=
  let st := lhRunPastePref B pcs i
  (pcs.map fun pc => st.2.1 pc.1) ++
  (extras.map st.2.1) ++
  ((List.range i).flatMap fun j => (slots.getD j []).map (st.2.2.getD j id))

/-- Full tracked buffer contents after `i` pastes. -/
noncomputable def lhRunPasteTrackBuf (B : NodeMap) (pcs : List (ℕ × NodeMap × ℕ))
    (extras : List ℕ) (slots : List (List ℕ)) (i : ℕ) : List ℕ :=
  lhRunPasteTrackActive B pcs extras slots i ++ (slots.drop i).flatten

/-- Input of `lhRunPasteRing`. -/
structure LhRunPasteRingInput where
  B : NodeMap
  pcs : List (ℕ × NodeMap × ℕ)
  extras : List ℕ
  slots : List (List ℕ)
  piecePtrs : List ℕ
  rem : ℕ

/-- Upper bound on heap space consumed by `lhRunPasteRing`. -/
def lhRunPasteRingSpace (B : NodeMap) (pcs : List (ℕ × NodeMap × ℕ)) : ℕ :=
  pcs.length * (7 * lhRunPasteTotF B pcs + 3)

/-- Execute `letterPasteRingDet B pcs`, bump-allocating intermediate maps and work arrays from `hp`,
remapping `pTrack` in place via `lbSimplePaste` + `lbRemapFlags`, writing the final map pointer
`pCur` into `mem[pOutPtr]`, and returning the updated bump pointer `hp`. -/
wram_def lhRunPasteRing (periodP pasteP remapP : ℕ)
    (pB, k, pPieces, pXs, pLens, eLen, pTrack, hp, pOutPtr) {
  pCur := pB
  c1 := k + eLen
  for i in 0 .. k {
    q := mem[pTrack + i]
    pP := mem[pPieces + i]
    x := mem[pXs + i]
    c2 := mem[pLens + i]
    F1 := mem[pCur]
    F2 := mem[pP]
    m := periodP(pCur + 1, pCur + 1 + F1, q, F1)
    pWk := hp
    wkLen := 3 * F1 + 3 * F2 + 2
    pNxt := pWk + wkLen
    r := 1 + 4 * (F1 + F2)
    hp := pNxt + r
    len := pasteP(pCur, q, pP, x, m, pWk, pNxt)
    rk1 := pWk + 2 * F1
    n1 := mem[rk1 + F1]
    rk2 := pWk + 3 * F1 + 1 + 2 * F2
    t1 := remapP(pTrack, c1, rk1, 0)
    t2 := remapP(pTrack + c1, c2, rk2, n1)
    pCur := pNxt
    c1 := c1 + c2
  }
  mem[pOutPtr] := pCur
  return hp
}

/-- Specification of `lhRunPasteRing`. -/
def lhRunPasteRingSpec (w : ℕ) : Spec LhRunPasteRingInput where
  pre := fun x args =>
    ⨆ (pB : ℕ) (pPieces : ℕ) (pXs : ℕ) (pLens : ℕ) (pTrack : ℕ) (hp0 : ℕ) (pOutPtr : ℕ),
      let totF := lhRunPasteTotF x.B x.pcs
      let tLen := lhRunPasteTrackLen x.pcs x.extras x.slots
      let space := lhRunPasteRingSpace x.B x.pcs
      ⌜args = [pB, x.pcs.length, pPieces, pXs, pLens, x.extras.length, pTrack, hp0, pOutPtr] ∧
        0 < x.pcs.length ∧
        x.slots.length = x.pcs.length ∧
        x.piecePtrs.length = x.pcs.length ∧
        LhRunPasteRingValid x.B x.pcs ∧
        (∀ pc ∈ x.pcs, pc.1 ≤ x.B.F) ∧
        (∀ z ∈ x.extras, z ≤ x.B.F) ∧
        (∀ i (hi : i < x.pcs.length), ∀ z ∈ x.slots.getD i [], z ≤ (x.pcs[i]'hi).2.1.F) ∧
        (∀ i (hi : i < x.pcs.length), x.piecePtrs.getD i 0 + 1 + 4 * (x.pcs[i]'hi).2.1.F < 2 ^ w) ∧
        pB + 1 + 4 * x.B.F < 2 ^ w ∧
        pPieces + x.pcs.length < 2 ^ w ∧
        pXs + x.pcs.length < 2 ^ w ∧
        pLens + x.pcs.length < 2 ^ w ∧
        pTrack + tLen < 2 ^ w ∧
        hp0 + space + x.rem < 2 ^ w ∧
        pOutPtr + 1 < 2 ^ w ∧
        2 * totF + 2 < 2 ^ w ∧
        1 < 2 ^ w⌝ *
      Assn.list pB x.B.encode *
      lhRunPieceMapsAssn x.piecePtrs x.pcs *
      Assn.list pPieces x.piecePtrs *
      Assn.list pXs (x.pcs.map fun pc => pc.2.2) *
      Assn.list pLens (x.slots.map List.length) *
      Assn.list pTrack ((x.pcs.map fun pc => pc.1) ++ x.extras ++ x.slots.flatten) *
      Assn.free hp0 (space + x.rem) *
      Assn.free pOutPtr 1
  post := fun x args ret =>
    ⨆ (pB : ℕ) (pPieces : ℕ) (pXs : ℕ) (pLens : ℕ) (pTrack : ℕ) (hp0 : ℕ) (pOutPtr : ℕ)
      (pFinal : ℕ) (junk : Assn),
      let res := letterPasteRingDet x.B x.pcs
      let space := lhRunPasteRingSpace x.B x.pcs
      ⌜args = [pB, x.pcs.length, pPieces, pXs, pLens, x.extras.length, pTrack, hp0, pOutPtr] ∧
        hp0 ≤ ret ∧ ret ≤ hp0 + space ∧
        pFinal + res.1.encode.length ≤ ret ∧
        Assn.list pFinal res.1.encode * junk ≤ Assn.block hp0 (ret - hp0)⌝ *
      Assn.list pB x.B.encode *
      lhRunPieceMapsAssn x.piecePtrs x.pcs *
      Assn.list pPieces x.piecePtrs *
      Assn.list pXs (x.pcs.map fun pc => pc.2.2) *
      Assn.list pLens (x.slots.map List.length) *
      Assn.list pTrack (lhRunPasteTrackBuf x.B x.pcs x.extras x.slots x.pcs.length) *
      Assn.list pFinal res.1.encode *
      junk *
      Assn.free ret (hp0 + space + x.rem - ret) *
      Assn.list pOutPtr [pFinal]

/-- Cost of `lhRunPasteRing`: `O(k * (totF + trackLen + 1))`. -/
def lhRunPasteRingCost (x : LhRunPasteRingInput) : ℕ :=
  x.pcs.length * (700 * lhRunPasteTotF x.B x.pcs +
    120 * lhRunPasteTrackLen x.pcs x.extras x.slots + 1120) + 120

end

/-! ## 2. Structural Lemmas -/

private lemma lhRunPastePref_full (B : NodeMap) (pcs : List (ℕ × NodeMap × ℕ)) :
    lhRunPastePref B pcs pcs.length = letterPasteRingDet B pcs := by
  simp [lhRunPastePref, letterPasteRingDet]

private lemma lhRunPastePref_succ (B : NodeMap) (pcs : List (ℕ × NodeMap × ℕ))
    (i : ℕ) (hi : i < pcs.length) :
    lhRunPastePref B pcs (i + 1) =
      letterPasteStepDet (lhRunPastePref B pcs i) (pcs[i]'hi) := by
  unfold lhRunPastePref
  rw [List.take_succ_eq_append_getElem hi, List.foldl_append]
  rfl

private lemma lcPasteNDet_eq_pasteN {M₁ M₂ : NodeMap} {x₁ x₂ : ℕ}
    (hx1 : x₁ < M₁.F) (hx2 : x₂ < M₂.F) (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength ⟨x₁, hx1⟩ = M₂.faceLength ⟨x₂, hx2⟩) (hS₂ : M₂.IsSimpleFace ⟨x₂, hx2⟩) :
    lcPasteNDet M₁ M₂ x₁ x₂ =
      (NodeMap.pasteN M₁ M₂ ⟨x₁, hx1⟩ ⟨x₂, hx2⟩ h1 h2 hL hS₂,
       NodeMap.pasteInLN M₁ ⟨x₁, hx1⟩,
       NodeMap.pasteInRN M₁ M₂ ⟨x₁, hx1⟩ ⟨x₂, hx2⟩) := by
  unfold lcPasteNDet
  have hex : ∃ (hx1' : x₁ < M₁.F) (hx2' : x₂ < M₂.F), M₁.IsClosed ∧ M₂.IsClosed ∧
      M₁.faceLength ⟨x₁, hx1'⟩ = M₂.faceLength ⟨x₂, hx2'⟩ ∧ M₂.IsSimpleFace ⟨x₂, hx2'⟩ :=
    ⟨hx1, hx2, h1, h2, hL, hS₂⟩
  exact dite_eq_left hex

private lemma lhRunPastePref_lifts_len (B : NodeMap) (pcs : List (ℕ × NodeMap × ℕ))
    (i : ℕ) (hi : i ≤ pcs.length) :
    (lhRunPastePref B pcs i).2.2.length = i := by
  induction i with
  | zero => rfl
  | succ j ih =>
    rw [lhRunPastePref_succ B pcs j (by wr_omega)]
    simp [letterPasteStepDet, ih (by wr_omega)]

private lemma pasteInLN_le (M₁ M₂ : NodeMap) (x₁ : Fin M₁.F) (x₂ : Fin M₂.F)
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    (z : ℕ) (hz : z ≤ M₁.F) :
    NodeMap.pasteInLN M₁ x₁ z ≤ (NodeMap.pasteN M₁ M₂ x₁ x₂ h1 h2 hL hS₂).F := by
  have h1' : surfCount (M₁.outFace x₁) z ≤ surfCount (M₁.outFace x₁) M₁.F :=
    surfCount_mono (M₁.outFace x₁) hz
  have hF : (NodeMap.pasteN M₁ M₂ x₁ x₂ h1 h2 hL hS₂).F =
      surfCount (M₁.outFace x₁) M₁.F + surfCount (M₂.outFace x₂) M₂.F := rfl
  unfold NodeMap.pasteInLN; wr_omega

private lemma pasteInRN_le (M₁ M₂ : NodeMap) (x₁ : Fin M₁.F) (x₂ : Fin M₂.F)
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂) (hS₂ : M₂.IsSimpleFace x₂)
    (z : ℕ) (hz : z ≤ M₂.F) :
    NodeMap.pasteInRN M₁ M₂ x₁ x₂ z ≤ (NodeMap.pasteN M₁ M₂ x₁ x₂ h1 h2 hL hS₂).F := by
  have h2' : surfCount (M₂.outFace x₂) z ≤ surfCount (M₂.outFace x₂) M₂.F :=
    surfCount_mono (M₂.outFace x₂) hz
  have hF : (NodeMap.pasteN M₁ M₂ x₁ x₂ h1 h2 hL hS₂).F =
      surfCount (M₁.outFace x₁) M₁.F + surfCount (M₂.outFace x₂) M₂.F := rfl
  unfold NodeMap.pasteInRN; wr_omega

private lemma lhRunPastePref_F_le (B : NodeMap) (pcs : List (ℕ × NodeMap × ℕ))
    (hV : LhRunPasteRingValid B pcs) (i : ℕ) (hi : i ≤ pcs.length) :
    (lhRunPastePref B pcs i).1.F ≤ B.F + ((pcs.take i).map fun pc => pc.2.1.F).sum := by
  induction i with
  | zero => simp [lhRunPastePref]
  | succ j ih =>
    have hj : j < pcs.length := by wr_omega
    obtain ⟨hq, hx, h1, h2, hL, _, hS2⟩ := hV.2 j hj
    rw [lhRunPastePref_succ B pcs j hj]
    simp only [letterPasteStepDet, lcPasteNDet_eq_pasteN hq hx h1 h2 hL hS2]
    have hF : (NodeMap.pasteN (lhRunPastePref B pcs j).1 (pcs[j]'hj).2.1
        ⟨_, hq⟩ ⟨_, hx⟩ h1 h2 hL hS2).F =
        surfCount ((lhRunPastePref B pcs j).1.outFace ⟨_, hq⟩) (lhRunPastePref B pcs j).1.F +
        surfCount ((pcs[j]'hj).2.1.outFace ⟨_, hx⟩) (pcs[j]'hj).2.1.F := rfl
    have hc1 := surfCount_le ((lhRunPastePref B pcs j).1.outFace ⟨_, hq⟩) (lhRunPastePref B pcs j).1.F
    have hc2 := surfCount_le ((pcs[j]'hj).2.1.outFace ⟨_, hx⟩) (pcs[j]'hj).2.1.F
    have hih := ih (by wr_omega)
    rw [List.take_succ_eq_append_getElem hj, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    wr_omega

private lemma lhRunPastePref_F_add_le (B : NodeMap) (pcs : List (ℕ × NodeMap × ℕ))
    (hV : LhRunPasteRingValid B pcs) (i : ℕ) (hi : i < pcs.length) :
    (lhRunPastePref B pcs i).1.F + (pcs[i]'hi).2.1.F ≤ lhRunPasteTotF B pcs := by
  have h1 := lhRunPastePref_F_le B pcs hV i (by wr_omega)
  have hsplit : pcs = pcs.take i ++ [pcs[i]'hi] ++ pcs.drop (i + 1) := by
    have ha := (List.take_append_drop i pcs).symm
    have hb : pcs.drop i = pcs[i]'hi :: pcs.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [hb] at ha; simpa only [List.append_assoc, List.cons_append, List.nil_append] using ha
  have hsum : (pcs.map fun pc => pc.2.1.F).sum =
      ((pcs.take i).map fun pc => pc.2.1.F).sum + (pcs[i]'hi).2.1.F +
        ((pcs.drop (i + 1)).map fun pc => pc.2.1.F).sum := by
    have hm := congrArg (fun l => (l.map fun pc : ℕ × NodeMap × ℕ => pc.2.1.F).sum) hsplit
    rw [List.map_append, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] at hm
    exact hm
  unfold lhRunPasteTotF; wr_omega

private lemma lhRunPasteTrackActive_zero (B : NodeMap) (pcs : List (ℕ × NodeMap × ℕ))
    (extras : List ℕ) (slots : List (List ℕ)) :
    lhRunPasteTrackBuf B pcs extras slots 0 =
      (pcs.map fun pc => pc.1) ++ extras ++ slots.flatten := by
  simp [lhRunPasteTrackBuf, lhRunPasteTrackActive, lhRunPastePref]

private lemma lhRunPasteTrackActive_len (B : NodeMap) (pcs : List (ℕ × NodeMap × ℕ))
    (extras : List ℕ) (slots : List (List ℕ)) (i : ℕ) :
    (lhRunPasteTrackActive B pcs extras slots i).length =
      pcs.length + extras.length + (slots.take i).flatten.length := by
  unfold lhRunPasteTrackActive
  simp only [List.length_append, List.length_map]
  congr 1
  have h2 : (slots.take i).flatten.length =
      ((List.range i).map fun j => (slots.getD j []).length).sum := by
    induction i with
    | zero => simp
    | succ j ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [← ih]
      by_cases hj : j < slots.length
      · rw [List.take_succ_eq_append_getElem hj, List.flatten_append, List.flatten_cons,
          List.flatten_nil, List.append_nil, List.length_append, List.getD_eq_getElem _ _ hj]
      · have hle1 : slots.length ≤ j := by wr_omega
        have hle2 : slots.length ≤ j + 1 := by wr_omega
        simp [List.take_of_length_le hle2, List.take_of_length_le hle1,
          List.getElem?_eq_none hle1]
  have h1 : ((List.range i).flatMap fun j => (slots.getD j []).map
      ((lhRunPastePref B pcs i).2.2.getD j id)).length =
      ((List.range i).map fun j => (slots.getD j []).length).sum := by
    rw [List.length_flatMap]; simp
  rw [h1, h2]

private lemma lhRunPasteTrackActive_step (B : NodeMap) (pcs : List (ℕ × NodeMap × ℕ))
    (extras : List ℕ) (slots : List (List ℕ))
    (i : ℕ) (hi : i < pcs.length) :
    let st := lhRunPastePref B pcs i
    let pc := pcs[i]'hi
    let r := lcPasteNDet st.1 pc.2.1 (st.2.1 pc.1) pc.2.2
    lhRunPasteTrackActive B pcs extras slots (i + 1) =
      (lhRunPasteTrackActive B pcs extras slots i).map r.2.1 ++
      (slots.getD i []).map r.2.2 := by
  intro st pc r
  have hlen : (lhRunPastePref B pcs i).2.2.length = i := lhRunPastePref_lifts_len B pcs i (by wr_omega)
  unfold lhRunPasteTrackActive
  rw [lhRunPastePref_succ B pcs i hi]
  dsimp only [letterPasteStepDet]
  simp only [List.map_append, List.map_map, List.range_succ, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  congr 1; congr 1; congr 1
  · rw [List.map_flatMap]
    refine List.flatMap_congr fun j hj => ?_
    have hj' : j < i := List.mem_range.mp hj
    wr_set ls := (lhRunPastePref B pcs i).2.2
    have hlt1 : j < (ls.map (fun l => r.2.1 ∘ l) ++ [r.2.2]).length := by simp [ls, hlen]; wr_omega
    have hlt2 : j < ls.length := by rw [hlen]; exact hj'
    rw [List.map_map]
    congr 1
    rw [List.getD_eq_getElem (ls.map (fun l => r.2.1 ∘ l) ++ [r.2.2]) id hlt1,
      List.getElem_append_left (by simp [ls, hlen]; exact hj'), List.getElem_map,
      List.getD_eq_getElem ls id hlt2]
  · wr_set ls := (lhRunPastePref B pcs i).2.2
    have hlt1 : i < (ls.map (fun l => r.2.1 ∘ l) ++ [r.2.2]).length := by simp [ls, hlen]
    congr 1
    rw [List.getD_eq_getElem (ls.map (fun l => r.2.1 ∘ l) ++ [r.2.2]) id hlt1,
      List.getElem_append_right (by simp [ls, hlen])]
    simp [ls, hlen]

private lemma lhRunPasteTrackActive_le (B : NodeMap) (pcs : List (ℕ × NodeMap × ℕ))
    (extras : List ℕ) (slots : List (List ℕ)) (hV : LhRunPasteRingValid B pcs)
    (hQ : ∀ pc ∈ pcs, pc.1 ≤ B.F) (hE : ∀ z ∈ extras, z ≤ B.F)
    (hS : ∀ j (hj : j < pcs.length), ∀ z ∈ slots.getD j [], z ≤ (pcs[j]'hj).2.1.F)
    (i : ℕ) (hi : i ≤ pcs.length) :
    ∀ z ∈ lhRunPasteTrackActive B pcs extras slots i, z ≤ (lhRunPastePref B pcs i).1.F := by
  induction i with
  | zero =>
    intro z hz
    simp only [lhRunPasteTrackActive, lhRunPastePref, List.take_zero, List.foldl_nil,
      List.range_zero, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map] at hz
    rcases hz with ⟨pc, hpc, rfl⟩ | ⟨e, he, rfl⟩
    · exact hQ pc hpc
    · exact hE e he
  | succ j ih =>
    have hj : j < pcs.length := by wr_omega
    obtain ⟨hq, hx, h1, h2, hL, _, hS2⟩ := hV.2 j hj
    rw [lhRunPasteTrackActive_step B pcs extras slots j hj]
    have hstep := lcPasteNDet_eq_pasteN hq hx h1 h2 hL hS2
    rw [lhRunPastePref_succ B pcs j hj]
    simp only [letterPasteStepDet, hstep, List.mem_append, List.mem_map]
    intro z hz
    rcases hz with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · exact pasteInLN_le _ _ _ _ h1 h2 hL hS2 u (ih (by wr_omega) u hu)
    · exact pasteInRN_le _ _ _ _ h1 h2 hL hS2 u (hS j hj u hu)

private lemma lhRunPieceMapsAssn_split (ptrs : List ℕ) (pcs : List (ℕ × NodeMap × ℕ))
    (hlen : ptrs.length = pcs.length) (i : ℕ) (hi : i < pcs.length) :
    lhRunPieceMapsAssn ptrs pcs =
      lhRunPieceMapsAssn (ptrs.take i) (pcs.take i) *
      Assn.list (ptrs[i]'(by wr_omega)) (pcs[i]'hi).2.1.encode *
      lhRunPieceMapsAssn (ptrs.drop (i + 1)) (pcs.drop (i + 1)) := by
  induction ptrs generalizing pcs i with
  | nil => simp at hlen; wr_omega
  | cons p ps ih =>
    rcases pcs with _ | ⟨pc, pcs'⟩
    · simp at hlen
    · cases i with
      | zero =>
        simp only [lhRunPieceMapsAssn, List.take_zero, List.drop_succ_cons, List.drop_zero,
          List.getElem_cons_zero]
        rw [show Assn.emp = (1 : Assn) from rfl, one_mul]
      | succ j =>
        have hih := ih pcs' (by simpa using hlen) j (by simpa using hi)
        simp only [lhRunPieceMapsAssn, List.take_succ_cons, List.drop_succ_cons,
          List.getElem_cons_succ, hih]
        ac_rfl

private lemma pasteN_encode_len_le' {M₁ M₂ : NodeMap} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed) (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (hS₂ : M₂.IsSimpleFace x₂) :
    (NodeMap.pasteN M₁ M₂ x₁ x₂ h1 h2 hL hS₂).encode.length ≤ 1 + 4 * (M₁.F + M₂.F) := by
  have hF : (NodeMap.pasteN M₁ M₂ x₁ x₂ h1 h2 hL hS₂).F =
      surfCount (M₁.outFace x₁) M₁.F + surfCount (M₂.outFace x₂) M₂.F := rfl
  have hc1 := surfCount_le (M₁.outFace x₁) M₁.F
  have hc2 := surfCount_le (M₂.outFace x₂) M₂.F
  have hl := surf_encode_length (NodeMap.pasteN M₁ M₂ x₁ x₂ h1 h2 hL hS₂)
  wr_omega

private lemma nodeMap_encode_get0' (M : NodeMap) :
    M.encode[0]'(by rw [surf_encode_length]; wr_omega) = M.F := by
  simp [NodeMap.encode, Map.encode]

private lemma flatten_drop_cons (slots : List (List ℕ)) (i : ℕ) (hi : i < slots.length) :
    (slots.drop i).flatten = slots[i]'hi ++ (slots.drop (i + 1)).flatten := by
  rw [List.drop_eq_getElem_cons hi, List.flatten_cons]

private lemma flatten_take_add_drop (slots : List (List ℕ)) (i : ℕ) :
    (slots.take i).flatten.length + (slots.drop i).flatten.length = slots.flatten.length := by
  rw [← List.length_append, ← List.flatten_append, List.take_append_drop]

/-! ## 3. Main Verification Theorem `lhRunPasteRing_meets` -/

set_option maxHeartbeats 2400000 in
public theorem lhRunPasteRing_meets {w : ℕ} {p : Program} {fn periodP pasteP remapP : ℕ}
    (hp : p.procs[fn]? = some (lhRunPasteRing periodP pasteP remapP))
    (hPer : Meets w p periodP ((pcPeriodSpec w).withCost fun x _ => 40 * x.1.F + 70))
    (hPaste : Meets w p pasteP ((lbSimplePasteSpec w).withCost fun x _ =>
      lbSimplePasteCost x.M₁.F x.M₂.F))
    (hRemap : Meets w p remapP ((lbRemapFlagsSpec w).withCost fun x _ =>
      lbRemapFlagsCost x.fs.length)) :
    Meets w p fn ((lhRunPasteRingSpec w).withCost fun x _ => lhRunPasteRingCost x) := by
  sep_enter x with hkPos hSlotsL hPtrsL hValid hQ hE hS hPtrFit hpB hpPieces hpXs hpLens
    hpTrack hhpFit hpOut h2totF hw1
  rcases x with ⟨B, pcs, extras, slots, piecePtrs, rem⟩
  dsimp only [lhRunPasteRingCost] at *
  wr_set k := pcs.length with hk
  wr_set totF := lhRunPasteTotF B pcs with htotF
  wr_set tLen := lhRunPasteTrackLen pcs extras slots with htLen
  wr_set space := lhRunPasteRingSpace B pcs with hspace
  wr_set perStep := 7 * totF + 3 with hperStep
  wr_set stepCost := 700 * totF + 120 * tLen + 1100 with hstepCost
  have htrack0 : (pcs.map fun pc => pc.1) ++ extras ++ slots.flatten =
      lhRunPasteTrackBuf B pcs extras slots 0 := (lhRunPasteTrackActive_zero B pcs extras slots).symm
  rw [htrack0]
  have hkeFit : k + extras.length < 2 ^ w := by
    dsimp only [tLen, lhRunPasteTrackLen] at hpTrack; wr_omega
  sep_step; sep_step
  sep_for (fun i (st0 : ℕ × ℕ ×
      ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let curM := (lhRunPastePref B pcs i).1
    let pCur := st0.1
    let hpCur := st0.2.1
    let r := st0.2.2
    ⟨[pB, k, pPieces, pXs, pLens, extras.length, pTrack, hpCur, pOutPtr,
      pCur, k + extras.length + (slots.take i).flatten.length, i,
      r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1,
      r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.1,
      r.2.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.2.2.1,
      r.2.2.2.2.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2],
     i ≤ k ∧ hp0 ≤ hpCur ∧ hpCur ≤ hp0 + i * perStep ∧
       (i = 0 → pCur = pB ∧ hpCur = hp0) ∧
       (0 < i → hp0 ≤ pCur ∧ pCur + curM.encode.length ≤ hpCur),
     (k - i) * stepCost + 50,
     [Assn.list pCur curM.encode,
      if i = 0 then Assn.emp else Assn.list pB B.encode,
      if i = 0 then Assn.emp else Assn.block hp0 (pCur - hp0),
      if i = 0 then Assn.emp else
        Assn.free (pCur + curM.encode.length) (hpCur - (pCur + curM.encode.length)),
      lhRunPieceMapsAssn piecePtrs pcs,
      Assn.list pPieces piecePtrs,
      Assn.list pXs (pcs.map fun pc => pc.2.2),
      Assn.list pLens (slots.map List.length),
      Assn.list pTrack (lhRunPasteTrackBuf B pcs extras slots i),
      Assn.free hpCur (hp0 + space + rem - hpCur),
      Assn.free pOutPtr 1]⟩)
    with ⟨pCur, hpCur,
      q0, pP0, x0, c20, F10, F20, m0, pWk0, wkLen0, pNxt0, r0, len0, rk10, n10, rk20, t10, t20⟩
  · -- Loop body: iteration `i < k`
    have hiLe := hinv
    have hhpLo := hinv_1
    have hhpHi := hinv_2
    have hZero := hinv_3
    have hPos := hinv_4
    have hi : i < k := by wr_omega
    have hiS : i < slots.length := by wr_omega
    have hiP : i < piecePtrs.length := by wr_omega
    wr_set st := lhRunPastePref B pcs i with hst
    wr_set pc := pcs[i]'hi with hpc
    wr_set M₁ := st.1 with hM1
    wr_set M₂ := pc.2.1 with hM2
    obtain ⟨hq, hx, h1, h2, hL, hS1, hS2⟩ := hValid.2 i hi
    have hF12 : M₁.F + M₂.F ≤ totF := lhRunPastePref_F_add_le B pcs hValid i hi
    have hM1encL : M₁.encode.length = 1 + 4 * M₁.F := surf_encode_length M₁
    have hM2encL : M₂.encode.length = 1 + 4 * M₂.F := surf_encode_length M₂
    have hpCurFit : pCur + 1 + 4 * M₁.F < 2 ^ w := by
      by_cases hiz : i = 0
      · rcases hZero hiz with ⟨rfl, -⟩
        have hM1B : M₁ = B := by simp [M₁, st, lhRunPastePref, hiz]
        rw [hM1B]; exact hpB
      · have hpos := hPos (by wr_omega)
        have hmul : i * perStep ≤ space := Nat.mul_le_mul_right perStep (by wr_omega)
        wr_omega
    -- Tracked buffer facts at iteration `i`
    wr_set act := lhRunPasteTrackActive B pcs extras slots i with hact
    wr_set slI := slots[i]'hiS with hslI
    wr_set slRest := (slots.drop (i + 1)).flatten with hslRest
    have hactL : act.length = k + extras.length + (slots.take i).flatten.length :=
      lhRunPasteTrackActive_len B pcs extras slots i
    have hbuf_split : lhRunPasteTrackBuf B pcs extras slots i = act ++ slI ++ slRest := by
      simp only [lhRunPasteTrackBuf, hact, flatten_drop_cons slots i hiS, hslI, hslRest,
        List.append_assoc]
    have hbufL : (lhRunPasteTrackBuf B pcs extras slots i).length = tLen := by
      rw [hbuf_split, List.length_append, List.length_append, hactL]
      have hfl := flatten_take_add_drop slots i
      rw [flatten_drop_cons slots i hiS, List.length_append] at hfl
      dsimp only [tLen, lhRunPasteTrackLen, slI, slRest]; wr_omega
    have hi_act : i < act.length := by wr_omega
    have hi_buf : i < (lhRunPasteTrackBuf B pcs extras slots i).length := by
      rw [hbufL]; dsimp only [tLen, lhRunPasteTrackLen]; wr_omega
    have hq_get : (lhRunPasteTrackBuf B pcs extras slots i)[i]'hi_buf = st.2.1 pc.1 := by
      simp only [hbuf_split]
      rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left hi_act]
      simp only [act, lhRunPasteTrackActive]
      rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega),
        List.getElem_map]
    -- Read q, pP, x, c2
    sep_step with hq_1; rw [hq_get] at hq_1; subst q
    sep_step
    sep_step
    sep_step
    -- Extract piece map `M₂.encode` from `lhRunPieceMapsAssn`
    have hpieceEq : lhRunPieceMapsAssn piecePtrs pcs =
        lhRunPieceMapsAssn (piecePtrs.take i) (pcs.take i) *
        Assn.list (piecePtrs[i]'hiP) M₂.encode *
        lhRunPieceMapsAssn (piecePtrs.drop (i + 1)) (pcs.drop (i + 1)) :=
      lhRunPieceMapsAssn_split piecePtrs pcs hPtrsL i hi
    sep_apply hpieceEq
    -- Read F1 and F2
    sep_step with hF1; rw [nodeMap_encode_get0' M₁] at hF1; subst F1
    sep_step with hF2; rw [nodeMap_encode_get0' M₂] at hF2; subst F2
    -- Call `pcPeriod` on `M₁`
    sep_apply (assn_list_nodeMap_encode pCur M₁)
    sep_step from (⟨M₁.toMap, M₁.F, ⟨st.2.1 pc.1, hq⟩⟩ : (M : Map) × ℕ × Fin M.F)
    sep_apply (assn_list_nodeMap_encode pCur M₁).symm
    -- Carve `pWk` and `pNxt` from `Assn.free hpCur`
    wr_set wkLen := 3 * M₁.F + 3 * M₂.F + 2 with hwkLen
    wr_set rLen := 1 + 4 * (M₁.F + M₂.F) with hrLen
    have hstep_le : wkLen + rLen ≤ perStep := by wr_omega
    have hhp_room : hpCur + (wkLen + rLen) ≤ hp0 + space := by
      have h1 : (i + 1) * perStep ≤ space := Nat.mul_le_mul_right perStep (by wr_omega)
      have h2 : i * perStep + perStep = (i + 1) * perStep := by ring
      wr_omega
    have h4w : 4 < 2 ^ w := by
      have ⟨hq0, _⟩ := hValid.2 0 hkPos
      have hBpos : 0 < B.F := by simpa [lhRunPastePref] using Nat.lt_of_le_of_lt (Nat.zero_le _) hq0
      have htot : 1 ≤ totF := by dsimp only [totF, lhRunPasteTotF]; wr_omega
      have hsp : 10 ≤ space := by
        dsimp only [space, lhRunPasteRingSpace]
        have : 1 * (7 * 1 + 3) ≤ k * (7 * totF + 3) :=
          Nat.mul_le_mul hkPos (by wr_omega)
        wr_omega
      wr_omega
    sep_step; sep_step with hwk_eq; subst hwk_eq; sep_step with hpNxt; subst hpNxt
    sep_step with hr_eq; subst hr_eq; sep_step with hhp_eq; subst hhp_eq
    have hpeel1 := lhRunSph_free_peel_le hpCur wkLen (hp0 + space + rem - hpCur) (by wr_omega)
    have hpeel2 := lhRunSph_free_peel_le (hpCur + wkLen) rLen
      (hp0 + space + rem - hpCur - wkLen) (by wr_omega)
    sep_apply hpeel1
    sep_apply hpeel2
    -- Call `lbSimplePaste`
    have hM2fit : piecePtrs[i]'hiP + 1 + 4 * M₂.F < 2 ^ w := by
      have h0 := hPtrFit i hi; rwa [List.getD_eq_getElem _ _ hiP] at h0
    sep_step from (⟨M₁, M₂, ⟨st.2.1 pc.1, hq⟩, ⟨pc.2.2, hx⟩, h1, h2, hL, hS1, hS2, rLen⟩ :
      SimplePasteInput)
    wr_set M_next := NodeMap.pasteN M₁ M₂ ⟨st.2.1 pc.1, hq⟩ ⟨pc.2.2, hx⟩ h1 h2 hL hS2 with hMnext
    have hMnext_len : M_next.encode.length ≤ rLen := pasteN_encode_len_le' h1 h2 hL hS2
    -- Read `n1` from `rk1 + M₁.F`
    wr_set rk1L := tab (M₁.F + 1) (NodeMap.pasteInLN M₁ ⟨st.2.1 pc.1, hq⟩) with hrk1L
    wr_set rk2L := tab (M₂.F + 1) fun z => if z ≤ M₂.F then surfCount (M₂.outFace ⟨pc.2.2, hx⟩) z else 0 with hrk2L
    have hrk1L_len : rk1L.length = M₁.F + 1 := surf_length_tab _ _
    have hrk2L_len : rk2L.length = M₂.F + 1 := surf_length_tab _ _
    sep_step with hrk1; subst rk1
    sep_step with hn1
    have hn1_eq : rk1L[M₁.F]'(by simp [rk1L]) = surfCount (M₁.outFace ⟨st.2.1 pc.1, hq⟩) M₁.F := by
      simp [rk1L, NodeMap.pasteInLN]
    rw [hn1_eq] at hn1; subst n1
    sep_step with hrk2; subst rk2
    -- Split `pTrack` into `act`, `slI`, `slRest`
    have htrack_sep : Assn.list pTrack (lhRunPasteTrackBuf B pcs extras slots i) =
        Assn.list pTrack act * Assn.list (pTrack + act.length) slI *
        Assn.list (pTrack + act.length + slI.length) slRest := by
      rw [hbuf_split, Assn.list_append, Assn.list_append, List.length_append, Nat.add_assoc]
    sep_apply htrack_sep
    -- Bounds for `lbRemapFlags` on `act` and `slI`
    have hact_le : ∀ z ∈ act, z ≤ M₁.F :=
      lhRunPasteTrackActive_le B pcs extras slots hValid hQ hE hS i (by wr_omega)
    have hbd1 : ∀ z ∈ act, z < rk1L.length ∧ 0 + rk1L.getD z 0 < 2 ^ w := by
      intro z hz
      have hle := hact_le z hz
      have hc := surfCount_le (M₁.outFace ⟨st.2.1 pc.1, hq⟩) z
      refine ⟨by simp [rk1L]; wr_omega, ?_⟩
      rw [List.getD_eq_getElem _ _ (by simp [rk1L]; wr_omega)]
      simp only [rk1L, surf_getElem_tab, NodeMap.pasteInLN]
      wr_omega
    have hslI_le : ∀ z ∈ slI, z ≤ M₂.F := by
      have h := hS i hi
      rwa [List.getD_eq_getElem _ _ hiS] at h
    have hbd2 : ∀ z ∈ slI, z < rk2L.length ∧
        surfCount (M₁.outFace ⟨st.2.1 pc.1, hq⟩) M₁.F + rk2L.getD z 0 < 2 ^ w := by
      intro z hz
      have hle := hslI_le z hz
      have hc1 := surfCount_le (M₁.outFace ⟨st.2.1 pc.1, hq⟩) M₁.F
      have hc2 := surfCount_le (M₂.outFace ⟨pc.2.2, hx⟩) z
      refine ⟨by simp [rk2L]; wr_omega, ?_⟩
      rw [List.getD_eq_getElem _ _ (by simp [rk2L]; wr_omega)]
      simp only [rk2L, surf_getElem_tab, hle, ↓reduceIte]
      wr_omega
    -- Call `lbRemapFlags` twice
    have hTrackFit1 : pTrack + act.length + slI.length < 2 ^ w := by
      have hlen_eq : act.length + slI.length + slRest.length = tLen := by
        rw [← hbufL, hbuf_split, List.length_append, List.length_append]
      wr_omega
    sep_step from (⟨act, rk1L, 0⟩ : RemapFlagsInput)
    sep_step from (⟨slI, rk2L, surfCount (M₁.outFace ⟨st.2.1 pc.1, hq⟩) M₁.F⟩ : RemapFlagsInput)
    -- Reassemble `pTrack` for `i + 1`
    have hmap1 : (act.map fun z => 0 + rk1L.getD z 0) =
        act.map (NodeMap.pasteInLN M₁ ⟨st.2.1 pc.1, hq⟩) := by
      apply List.map_congr_left; intro z hz
      have hle := hact_le z hz
      rw [List.getD_eq_getElem _ _ (by simp [rk1L]; wr_omega)]
      simp [rk1L]
    have hmap2 : (slI.map fun z => surfCount (M₁.outFace ⟨st.2.1 pc.1, hq⟩) M₁.F + rk2L.getD z 0) =
        slI.map (NodeMap.pasteInRN M₁ M₂ ⟨st.2.1 pc.1, hq⟩ ⟨pc.2.2, hx⟩) := by
      apply List.map_congr_left; intro z hz
      have hle := hslI_le z hz
      rw [List.getD_eq_getElem _ _ (by simp [rk2L]; wr_omega)]
      simp [rk2L, hle, NodeMap.pasteInRN]
    rw [hmap1, hmap2]
    have hstep_eq := lcPasteNDet_eq_pasteN hq hx h1 h2 hL hS2
    have hact_next : lhRunPasteTrackActive B pcs extras slots (i + 1) =
        act.map (NodeMap.pasteInLN M₁ ⟨st.2.1 pc.1, hq⟩) ++
        slI.map (NodeMap.pasteInRN M₁ M₂ ⟨st.2.1 pc.1, hq⟩ ⟨pc.2.2, hx⟩) := by
      have h0 := lhRunPasteTrackActive_step B pcs extras slots i hi
      simp only [← hst, ← hpc, ← hM1, ← hM2, List.getD_eq_getElem _ _ hiS] at h0
      rw [hstep_eq] at h0
      exact h0
    have htrack_reasm :
        Assn.list pTrack (act.map (NodeMap.pasteInLN M₁ ⟨st.2.1 pc.1, hq⟩)) *
        Assn.list (pTrack + act.length) (slI.map (NodeMap.pasteInRN M₁ M₂ ⟨st.2.1 pc.1, hq⟩ ⟨pc.2.2, hx⟩)) *
        Assn.list (pTrack + act.length + slI.length) slRest =
        Assn.list pTrack (lhRunPasteTrackBuf B pcs extras slots (i + 1)) := by
      rw [show lhRunPasteTrackBuf B pcs extras slots (i + 1) =
        lhRunPasteTrackActive B pcs extras slots (i + 1) ++ slRest from rfl, hact_next]
      simp only [Assn.list_append, List.length_append, List.length_map, Nat.add_assoc]
    sep_apply htrack_reasm
    -- Reassemble piece maps
    sep_apply hpieceEq.symm
    -- Collapse workspace + padding of `pNxt`
    have hwk_blk :
        Assn.list hpCur (tab M₁.F (surfMarkUpTo M₁.toMap ⟨st.2.1 pc.1, hq⟩ (M₁.faceLength ⟨st.2.1 pc.1, hq⟩))) *
        Assn.list (hpCur + M₁.F) (tab M₁.F (surfWalkUpTo M₁.toMap ⟨st.2.1 pc.1, hq⟩ (M₁.faceLength ⟨st.2.1 pc.1, hq⟩))) *
        Assn.list (hpCur + 2 * M₁.F) rk1L *
        Assn.list (hpCur + 3 * M₁.F + 1) (tab M₂.F (surfMarkUpTo M₂.toMap ⟨pc.2.2, hx⟩ (M₂.faceLength ⟨pc.2.2, hx⟩))) *
        Assn.list (hpCur + 3 * M₁.F + 1 + M₂.F) (tab M₂.F (surfWalkUpTo M₂.toMap ⟨pc.2.2, hx⟩ (M₂.faceLength ⟨pc.2.2, hx⟩))) *
        Assn.list (hpCur + 3 * M₁.F + 1 + 2 * M₂.F) rk2L ≤
        Assn.block hpCur wkLen := by
      calc _ ≤ Assn.block hpCur M₁.F * Assn.block (hpCur + M₁.F) M₁.F *
               Assn.block (hpCur + 2 * M₁.F) (M₁.F + 1) *
               Assn.block (hpCur + 3 * M₁.F + 1) M₂.F *
               Assn.block (hpCur + 3 * M₁.F + 1 + M₂.F) M₂.F *
               Assn.block (hpCur + 3 * M₁.F + 1 + 2 * M₂.F) (M₂.F + 1) := by
            gcongr <;> exact Assn.list_le_block (surf_length_tab _ _)
        _ = Assn.block hpCur wkLen := by
            rw [← Assn.block_add hpCur M₁.F M₁.F,
              show hpCur + 2 * M₁.F = hpCur + (M₁.F + M₁.F) by wr_omega,
              ← Assn.block_add hpCur (M₁.F + M₁.F) (M₁.F + 1),
              show hpCur + 3 * M₁.F + 1 = hpCur + (M₁.F + M₁.F + (M₁.F + 1)) by wr_omega,
              ← Assn.block_add hpCur (M₁.F + M₁.F + (M₁.F + 1)) M₂.F,
              show hpCur + (M₁.F + M₁.F + (M₁.F + 1)) + M₂.F =
                hpCur + (M₁.F + M₁.F + (M₁.F + 1) + M₂.F) by wr_omega,
              ← Assn.block_add hpCur (M₁.F + M₁.F + (M₁.F + 1) + M₂.F) M₂.F,
              show hpCur + (M₁.F + M₁.F + (M₁.F + 1)) + 2 * M₂.F =
                hpCur + (M₁.F + M₁.F + (M₁.F + 1) + M₂.F + M₂.F) by wr_omega,
              ← Assn.block_add hpCur (M₁.F + M₁.F + (M₁.F + 1) + M₂.F + M₂.F) (M₂.F + 1)]
            congr 1; wr_omega
    sep_apply hwk_blk
    sep_apply (lhRunSph_list_pad_split (hpCur + wkLen) M_next.encode rLen)
    -- Update `pCur := pNxt` and `c1 := c1 + c2`
    have hMnext_eq : (lhRunPastePref B pcs (i + 1)).1 = M_next := by
      rw [lhRunPastePref_succ B pcs i hi]
      simp only [letterPasteStepDet, ← hst, ← hpc, ← hM1, ← hM2]
      rw [hstep_eq]
    have htake_succ : (slots.take (i + 1)).flatten.length =
        (slots.take i).flatten.length + slI.length := by
      rw [List.take_succ_eq_append_getElem hiS, List.flatten_append, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.length_append]
    have hhp_next_le : hpCur + wkLen + rLen ≤ hp0 + (i + 1) * perStep := by
      have : (i + 1) * perStep = i * perStep + perStep := by ring
      wr_omega
    have hrem_eq : hp0 + space + rem - hpCur - wkLen - rLen =
        hp0 + space + rem - (hpCur + wkLen + rLen) := by wr_omega
    rw [hrem_eq]
    sep_step with hpCur_1; subst hpCur_1
    -- Finish iteration by folding old `M₁` + old block + old pad + `block hpCur wkLen` into new `block hp0 (pNxt - hp0)`
    have hcost_it : ((k : ℤ) - (i : ℤ)) * (stepCost : ℤ) + 50 ≥
        ((k : ℤ) - ((i + 1 : ℕ) : ℤ)) * (stepCost : ℤ) + 50 +
        ((40 * M₁.F + 70 : ℕ) : ℤ) + (lbSimplePasteCost M₁.F M₂.F : ℤ) +
        (lbRemapFlagsCost act.length : ℤ) + (lbRemapFlagsCost slI.length : ℤ) + 200 := by
      have hact_le_t : act.length + slI.length ≤ tLen := by
        rw [← hbufL, hbuf_split, List.length_append, List.length_append]; wr_omega
      have hlin : ((k : ℤ) - (i : ℤ)) * (stepCost : ℤ) =
          (stepCost : ℤ) + ((k : ℤ) - ((i + 1 : ℕ) : ℤ)) * (stepCost : ℤ) := by
        push_cast; ring
      dsimp only [lbSimplePasteCost, lbRemapFlagsCost, stepCost] at hlin ⊢
      wr_omega
    by_cases hiz : i = 0
    · subst hiz
      rcases hZero rfl with ⟨hpCur_eq, hhp_eq⟩
      subst hpCur_eq; subst hhp_eq
      have hM1B : M₁ = B := by simp [M₁, st, lhRunPastePref]
      simp only [↓reduceIte, hM1B, ← hMnext_eq] at hcost_it hMnext_len hwkLen hrLen ⊢
      sep_step
      all_goals (simp only [Nat.add_one_ne_zero, ↓reduceIte, hwkLen, hrLen]; sep_entail)
    · rcases hPos (by wr_omega) with ⟨hp0LeCur, hpCurLe⟩
      simp only [hiz, ↓reduceIte]
      have hfold : Assn.block hp0 (pCur - hp0) * Assn.list pCur M₁.encode *
          Assn.free (pCur + M₁.encode.length) (hpCur - (pCur + M₁.encode.length)) *
          Assn.block hpCur wkLen ≤ Assn.block hp0 (hpCur + wkLen - hp0) := by
        calc _ ≤ Assn.block hp0 (pCur - hp0) * Assn.block pCur M₁.encode.length *
                 Assn.block (pCur + M₁.encode.length) (hpCur - (pCur + M₁.encode.length)) *
                 Assn.block hpCur wkLen := by
              gcongr
              · exact Assn.list_le_block rfl
              · exact lhRunSph_free_le_block _ _
          _ = Assn.block hp0 (hpCur + wkLen - hp0) := by
              rw [lhRunSph_block_add_eq (show pCur = hp0 + (pCur - hp0) by wr_omega),
                lhRunSph_block_add_eq (show pCur + M₁.encode.length = hp0 + (pCur - hp0 + M₁.encode.length) by wr_omega),
                lhRunSph_block_add_eq (show hpCur = hp0 + (pCur - hp0 + M₁.encode.length + (hpCur - (pCur + M₁.encode.length))) by wr_omega)]
              congr 1; wr_omega
      sep_apply hfold
      simp only [← hMnext_eq]
      sep_step
      all_goals try (intro _; rw [hMnext_eq]; exact ⟨by wr_omega, by wr_omega⟩)
      all_goals (simp only [Nat.add_one_ne_zero, ↓reduceIte, hwkLen, hrLen]; sep_entail)
  · -- Post-loop: write `mem[pOutPtr] := pCur` and return `hpCur`
    have hhpLo := hinv_1
    have hhpHi : hpCur ≤ hp0 + space := hinv_2
    have hPos := hinv_4
    rcases hPos hkPos with ⟨hp0LeFinal, hpFinalLe⟩
    rw [lhRunPastePref_full B pcs] at *
    simp only [show k ≠ 0 by wr_omega, ↓reduceIte]
    wr_set res := letterPasteRingDet B pcs
    have hpFinalLe' : pCur + res.1.encode.length ≤ hpCur := hpFinalLe
    obtain ⟨junkOut, hjunkEq, hjunkOut_le⟩ : ∃ J : Assn,
        Assn.block hp0 (pCur - hp0) *
          Assn.free (pCur + res.1.encode.length) (hpCur - (pCur + res.1.encode.length)) = J ∧
        Assn.list pCur res.1.encode * J ≤ Assn.block hp0 (hpCur - hp0) := by
      refine ⟨_, rfl, ?_⟩
      calc Assn.list pCur res.1.encode *
            (Assn.block hp0 (pCur - hp0) *
              Assn.free (pCur + res.1.encode.length) (hpCur - (pCur + res.1.encode.length)))
          = Assn.block hp0 (pCur - hp0) * Assn.list pCur res.1.encode *
            Assn.free (pCur + res.1.encode.length) (hpCur - (pCur + res.1.encode.length)) := by
            ac_rfl
        _ ≤ Assn.block hp0 (pCur - hp0) * Assn.block pCur res.1.encode.length *
            Assn.block (pCur + res.1.encode.length) (hpCur - (pCur + res.1.encode.length)) := by
            gcongr
            · exact Assn.list_le_block rfl
            · exact lhRunSph_free_le_block _ _
        _ = Assn.block hp0 (hpCur - hp0) := by
            rw [lhRunSph_block_add_eq (show pCur = hp0 + (pCur - hp0) by wr_omega),
              lhRunSph_block_add_eq (show pCur + res.1.encode.length = hp0 + (pCur - hp0 + res.1.encode.length) by wr_omega)]
            congr 1; wr_omega
    sep_apply hjunkEq
    sep_step
    sep_step
  · simp only [↓reduceIte]; sep_entail
    have hmul : k * (700 * totF + 120 * tLen + 1120) = k * stepCost + 20 * k := by
      dsimp only [stepCost]; ring
    rw [hmul]
    simp only [Nat.sub_zero, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    wr_omega

end MinorDecomp
