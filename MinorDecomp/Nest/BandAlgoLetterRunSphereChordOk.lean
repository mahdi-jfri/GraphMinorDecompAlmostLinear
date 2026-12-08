/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGluePiece2
public import MinorDecomp.Nest.BandAlgoGluePlanarRef
public import MinorDecomp.Nest.BandAlgoLetterHandleDet
import MinorDecomp.Wram.FastArithHook

/-!
# Shared Stage (d) Chord-Table Agreement (`BandAlgoLetterRunSphereChordOk`)

Shared `lpChordLookup10` agreement lemmas used by both the handle and crosscap Stage (d) sphere
stages (for `4` pieces in crosscap and `8` pieces in handle).

- `letterSph_lpChordLookup10_lt_of_slots`: slot-wise upper bound implies lookup bound.
- `letterSph_lpChordLookup10_mapRow`: one mapped 10-word row agrees with `mp.getD (lookup src) 0`.
- `letterSph_pieceRec_one_lpChord`: single-piece `lcPieceCellRec` chord table matches `lhKeepFrom`.
- `letterSph_flatMap_lpChordLookup10`: flatMap over any piece list preserves chord table length and
  `lpChordLookup10` agreement on all terminal pairs `(a, b)` (including `a = b`).
-/

namespace MinorDecomp

open WordRAM MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

private lemma letterSph_lpChordLookup10_append_left {t1 t2 : List ℕ} {n1 k a b : ℕ}
    (h1 : t1.length = 10 * n1) (hk : k < n1) :
    lpChordLookup10 (t1 ++ t2) k a b = lpChordLookup10 t1 k a b := by
  have hg : ∀ s < 10, (t1 ++ t2).getD (10 * k + s) 0 = t1.getD (10 * k + s) 0 := fun s hs => by
    rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left (by wr_omega),
      ← List.getD_eq_getElem _ _ (by wr_omega)]
  unfold lpChordLookup10
  have h0 : (t1 ++ t2).getD (10 * k) 0 = t1.getD (10 * k) 0 := by simpa using hg 0 (by wr_omega)
  simp only [h0, hg 1 (by wr_omega), hg 2 (by wr_omega), hg 3 (by wr_omega), hg 4 (by wr_omega),
    hg 5 (by wr_omega), hg 6 (by wr_omega), hg 7 (by wr_omega), hg 8 (by wr_omega), hg 9 (by wr_omega)]

private lemma letterSph_lpChordLookup10_append_right {t1 t2 : List ℕ} {n1 k a b : ℕ}
    (h1 : t1.length = 10 * n1) (hk : n1 ≤ k) :
    lpChordLookup10 (t1 ++ t2) k a b = lpChordLookup10 t2 (k - n1) a b := by
  have hg : ∀ s < 10, (t1 ++ t2).getD (10 * k + s) 0 = t2.getD (10 * (k - n1) + s) 0 := fun s hs => by
    simp only [List.getD_eq_getElem?_getD]
    rw [show 10 * k + s = t1.length + (10 * (k - n1) + s) by wr_omega,
      List.getElem?_append_right (by wr_omega), Nat.add_sub_cancel_left]
  unfold lpChordLookup10
  have h0 : (t1 ++ t2).getD (10 * k) 0 = t2.getD (10 * (k - n1)) 0 := by simpa using hg 0 (by wr_omega)
  simp only [h0, hg 1 (by wr_omega), hg 2 (by wr_omega), hg 3 (by wr_omega), hg 4 (by wr_omega),
    hg 5 (by wr_omega), hg 6 (by wr_omega), hg 7 (by wr_omega), hg 8 (by wr_omega), hg 9 (by wr_omega)]

private lemma letterSph_flatten_len10 {R : List (Cell × ℕ × ℕ × List ℕ)}
    (h10 : ∀ r ∈ R, r.2.2.2.length = 10) :
    (R.map (·.2.2.2)).flatten.length = 10 * R.length := by
  induction R with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      h10 r (List.mem_cons_self ..), ih (fun x hx => h10 x (List.mem_cons_of_mem _ hx))]
    wr_omega

public section

theorem letterSph_lpChordLookup10_lt_of_slots {tb : List ℕ} {k a b F : ℕ}
    (h : ∀ s, 4 ≤ s → s < 10 → tb.getD (10 * k + s) 0 < F) :
    lpChordLookup10 tb k a b < F := by
  unfold lpChordLookup10
  dsimp only
  split_ifs <;> exact h _ (by wr_omega) (by wr_omega)

theorem letterSph_lpChordLookup10_mapRow (dst src mp : List ℕ) (j k a b : ℕ)
    (hrow : ∀ s < 10, dst.getD (10 * j + s) 0 = (lcMapChordRowDet src mp k).getD s 0) :
    lpChordLookup10 dst j a b = mp.getD (lpChordLookup10 src k a b) 0 := by
  refine lpChordLookup10_remap src dst (fun z => mp.getD z 0) ?_ ?_
  · intro s hs
    rw [hrow s (by wr_omega)]
    unfold lcMapChordRowDet
    interval_cases s <;> rfl
  · intro s hs4 hs10
    rw [hrow s hs10]
    unfold lcMapChordRowDet
    interval_cases s <;> rfl

theorem letterSph_pieceRec_one_lpChord
    {cells : List Cell} {fAs fBs side mp srcCh : List ℕ} {srcF : ℕ}
    {mpFn : ℕ → ℕ} {ch : ℕ → ℕ → ℕ → ℕ}
    (hmp : ∀ z < srcF, mp.getD z 0 = mpFn z)
    (hch : ∀ k < cells.length, ∀ a ∈ (cells.getD k emptyCell).ports,
      ∀ b ∈ (cells.getD k emptyCell).ports,
      lpChordLookup10 srcCh k a b = ch k a b ∧ ch k a b < srcF) :
    let R := (List.range cells.length).filterMap (lcPieceCellRec cells fAs fBs side mp srcCh)
    let K := lhKeepFrom cells fAs fBs side mpFn ch
    R.length = K.length ∧
    (∀ r ∈ R, r.2.2.2.length = 10) ∧
    ∀ j < R.length,
      ∀ a ∈ (K.getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
      ∀ b ∈ (K.getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
      lpChordLookup10 (R.map (·.2.2.2)).flatten j a b =
        (K.getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b := by
  have h10_ks : ∀ ks : List ℕ,
      ∀ r ∈ ks.filterMap (lcPieceCellRec cells fAs fBs side mp srcCh), r.2.2.2.length = 10 := by
    intro ks r hr
    obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp hr
    unfold lcPieceCellRec at hk; split_ifs at hk; cases hk
    exact lcMapChordRowDet_length srcCh mp k
  have key : ∀ ks : List ℕ, (∀ k ∈ ks, k < cells.length) →
      let R := ks.filterMap (lcPieceCellRec cells fAs fBs side mp srcCh)
      let K := (ks.filter fun k =>
        decide (side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1)).map fun k =>
        (cells.getD k emptyCell, mpFn (fAs.getD k 0), mpFn (fBs.getD k 0), fun a b => mpFn (ch k a b))
      R.length = K.length ∧
      ∀ j < R.length,
        ∀ a ∈ (K.getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
        ∀ b ∈ (K.getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
        lpChordLookup10 (R.map (·.2.2.2)).flatten j a b =
          (K.getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b := by
    intro ks
    induction ks with
    | nil => intro _; exact ⟨rfl, fun j hj => by simp at hj⟩
    | cons k ks ih =>
      intro hks
      have hklt : k < cells.length := hks k (by simp)
      obtain ⟨ihLen, ihLk⟩ := ih (fun x hx => hks x (by simp [hx]))
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases hc : side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1
      · have hsome : lcPieceCellRec cells fAs fBs side mp srcCh k =
            some (cells.getD k emptyCell, mp.getD (fAs.getD k 0) 0,
              mp.getD (fBs.getD k 0) 0, lcMapChordRowDet srcCh mp k) := by
          unfold lcPieceCellRec; exact ite_eq_left hc
        simp only [hsome, hc, and_self, decide_true, ↓reduceIte, List.map_cons, List.flatten_cons,
          List.length_cons]
        refine ⟨congrArg (· + 1) ihLen, fun j hj a ha b hb => ?_⟩
        have hlen10 : (lcMapChordRowDet srcCh mp k).length = 10 * 1 := by
          rw [lcMapChordRowDet_length]
        cases j with
        | zero =>
          simp only [List.getD_cons_zero] at ha hb ⊢
          rw [letterSph_lpChordLookup10_append_left hlen10 (by wr_omega),
            letterSph_lpChordLookup10_mapRow _ srcCh mp 0 k a b (fun s _ => by simp),
            (hch k hklt a ha b hb).1, hmp _ (hch k hklt a ha b hb).2]
        | succ j' =>
          simp only [List.getD_cons_succ] at ha hb ⊢
          rw [letterSph_lpChordLookup10_append_right hlen10 (by wr_omega)]
          exact ihLk j' (by wr_omega) a ha b hb
      · have hnone : lcPieceCellRec cells fAs fBs side mp srcCh k = none := by
          unfold lcPieceCellRec; exact ite_eq_right hc
        simp only [hnone, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ihLen, ihLk⟩
  obtain ⟨hLen, hLk⟩ := key (List.range cells.length) (fun _ hk => List.mem_range.mp hk)
  exact ⟨hLen, h10_ks (List.range cells.length), hLk⟩

theorem letterSph_flatMap_lpChordLookup10 {ι : Type*}
    (l : List ι) (R : ι → List (Cell × ℕ × ℕ × List ℕ))
    (K : ι → List (Cell × ℕ × ℕ × (ℕ → ℕ → ℕ)))
    (h10 : ∀ x ∈ l, ∀ r ∈ R x, r.2.2.2.length = 10)
    (hlen : ∀ x ∈ l, (R x).length = (K x).length)
    (hcell : ∀ x ∈ l, ∀ j < (R x).length,
      ∀ a ∈ ((K x).getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
      ∀ b ∈ ((K x).getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
      lpChordLookup10 ((R x).map (·.2.2.2)).flatten j a b =
        ((K x).getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b) :
    ((l.flatMap R).map (·.2.2.2)).flatten.length = 10 * (l.flatMap K).length ∧
    ∀ k < (l.flatMap K).length,
      ∀ a ∈ ((l.flatMap K).getD k (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
      ∀ b ∈ ((l.flatMap K).getD k (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
      lpChordLookup10 ((l.flatMap R).map (·.2.2.2)).flatten k a b =
        ((l.flatMap K).getD k (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b := by
  induction l with
  | nil => exact ⟨rfl, fun k hk => by simp at hk⟩
  | cons x xs ih =>
    obtain ⟨ihLen, ihLk⟩ := ih
      (fun y hy => h10 y (List.mem_cons_of_mem _ hy))
      (fun y hy => hlen y (List.mem_cons_of_mem _ hy))
      (fun y hy => hcell y (List.mem_cons_of_mem _ hy))
    have hx10 : ((R x).map (·.2.2.2)).flatten.length = 10 * (K x).length := by
      rw [letterSph_flatten_len10 (h10 x (List.mem_cons_self ..)), hlen x (List.mem_cons_self ..)]
    have hflat : (((x :: xs).flatMap R).map (·.2.2.2)).flatten =
        ((R x).map (·.2.2.2)).flatten ++ ((xs.flatMap R).map (·.2.2.2)).flatten := by
      simp [List.flatMap_cons, List.map_append, List.flatten_append]
    rw [hflat]
    refine ⟨?_, ?_⟩
    · simp only [List.length_append, List.flatMap_cons, hx10, ihLen]; wr_omega
    · intro k hk a ha b hb
      simp only [List.flatMap_cons, List.length_append] at hk
      simp only [List.flatMap_cons] at ha hb ⊢
      by_cases hlt : k < (K x).length
      · have hKget : (K x ++ xs.flatMap K).getD k (emptyCell, 0, 0, fun _ _ => 0) =
            (K x).getD k (emptyCell, 0, 0, fun _ _ => 0) := by
          rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left hlt,
            ← List.getD_eq_getElem _ _ hlt]
        rw [hKget] at ha hb ⊢
        rw [letterSph_lpChordLookup10_append_left hx10 hlt]
        exact hcell x (List.mem_cons_self ..) k (by rw [hlen x (List.mem_cons_self ..)]; exact hlt) a ha b hb
      · have hKget : (K x ++ xs.flatMap K).getD k (emptyCell, 0, 0, fun _ _ => 0) =
            (xs.flatMap K).getD (k - (K x).length) (emptyCell, 0, 0, fun _ _ => 0) := by
          simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by wr_omega)]
        rw [hKget] at ha hb ⊢
        rw [letterSph_lpChordLookup10_append_right hx10 (by wr_omega)]
        exact ihLk (k - (K x).length) (by wr_omega) a ha b hb

theorem letterSph_cat4_lpChordLookup10
    {R0 R1 R2 R3 : List (Cell × ℕ × ℕ × List ℕ)}
    {K0 K1 K2 K3 : List (Cell × ℕ × ℕ × (ℕ → ℕ → ℕ))}
    (h0 : R0.length = K0.length ∧ (∀ r ∈ R0, r.2.2.2.length = 10) ∧
      ∀ j < R0.length, ∀ a ∈ (K0.getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
        ∀ b ∈ (K0.getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
        lpChordLookup10 (R0.map (·.2.2.2)).flatten j a b =
          (K0.getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b)
    (h1 : R1.length = K1.length ∧ (∀ r ∈ R1, r.2.2.2.length = 10) ∧
      ∀ j < R1.length, ∀ a ∈ (K1.getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
        ∀ b ∈ (K1.getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
        lpChordLookup10 (R1.map (·.2.2.2)).flatten j a b =
          (K1.getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b)
    (h2 : R2.length = K2.length ∧ (∀ r ∈ R2, r.2.2.2.length = 10) ∧
      ∀ j < R2.length, ∀ a ∈ (K2.getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
        ∀ b ∈ (K2.getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
        lpChordLookup10 (R2.map (·.2.2.2)).flatten j a b =
          (K2.getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b)
    (h3 : R3.length = K3.length ∧ (∀ r ∈ R3, r.2.2.2.length = 10) ∧
      ∀ j < R3.length, ∀ a ∈ (K3.getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
        ∀ b ∈ (K3.getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
        lpChordLookup10 (R3.map (·.2.2.2)).flatten j a b =
          (K3.getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b) :
    ((((R0 ++ R1) ++ R2) ++ R3).map (·.2.2.2)).flatten.length =
      10 * (((K0 ++ K1) ++ K2) ++ K3).length ∧
    ∀ k < (((K0 ++ K1) ++ K2) ++ K3).length,
      ∀ a ∈ ((((K0 ++ K1) ++ K2) ++ K3).getD k (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
      ∀ b ∈ ((((K0 ++ K1) ++ K2) ++ K3).getD k (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
      lpChordLookup10 ((((R0 ++ R1) ++ R2) ++ R3).map (·.2.2.2)).flatten k a b =
        ((((K0 ++ K1) ++ K2) ++ K3).getD k (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b := by
  let Rfn : ℕ → List (Cell × ℕ × ℕ × List ℕ) := fun i =>
    match i with | 0 => R0 | 1 => R1 | 2 => R2 | _ => R3
  let Kfn : ℕ → List (Cell × ℕ × ℕ × (ℕ → ℕ → ℕ)) := fun i =>
    match i with | 0 => K0 | 1 => K1 | 2 => K2 | _ => K3
  have hAll := letterSph_flatMap_lpChordLookup10 [0, 1, 2, 3] Rfn Kfn
    (by intro i hi; rcases (by simpa using hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl; exacts [h0.2.1, h1.2.1, h2.2.1, h3.2.1])
    (by intro i hi; rcases (by simpa using hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl; exacts [h0.1, h1.1, h2.1, h3.1])
    (by intro i hi; rcases (by simpa using hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl; exacts [h0.2.2, h1.2.2, h2.2.2, h3.2.2])
  have hR : [0, 1, 2, 3].flatMap Rfn = ((R0 ++ R1) ++ R2) ++ R3 := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Rfn, List.append_assoc]
  have hK : [0, 1, 2, 3].flatMap Kfn = ((K0 ++ K1) ++ K2) ++ K3 := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Kfn, List.append_assoc]
  rwa [hR, hK] at hAll

end

end MinorDecomp
