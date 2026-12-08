module

public import MinorDecomp.Nest.LetterHandleInputSrc
import all MinorDecomp.Nest.Lemma107LetterOfChords
import MinorDecomp.Nest.LetterCrossHostSeg
import MinorDecomp.Nest.LetterHandleRaysUnpack
import MinorDecomp.Nest.Lemma107LetterHandleSphereEx
import MinorDecomp.Nest.Lemma107LetterFar
import MinorDecomp.Wram.FastArithHook

/-!
# Outside face and top-cycle avoidance for the host input of a handle band

Supports the proof of `LetterHandleInputStatement` (Lemma 10.7, `lem:band-step`) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026).

This file proves:
1. Seam identities connecting `letterSlice` and `letterSeg`, yielding `ft_labs` (the outside face
   of `sph` reads a rotation of `letterHandleFt`).
2. `Vout_sph` (any vertex of `sph` in `su.Vout` lies in `sph.ports`).
3. `top_Ω_on_rail` and `ft_top` (every label of `letterHandleFt` misses the top cycle `D_{3n+1}`).
-/

namespace MinorDecomp

namespace HandleInput

/-! ## Pure `letterSeg` and `letterSlice` seam identities -/

/-- Seam identity at a `min`-corner of a boundary. -/
private theorem letterSlice_min_seam {bank : List ℕ} {p q : ℕ}
    (hp : p ∈ bank) (hq : q ∈ bank) :
    let i := bank.idxOf p
    let j := bank.idxOf q
    (letterSlice bank (min i j + 1) (i + 1)).reverse ++ [bank.getD (min i j) 0] ++
        letterSlice bank (min i j + 1) (j + 1) =
      letterSeg bank p q ++ [q] := by
  intro i j
  have hi : i < bank.length := List.idxOf_lt_length_of_mem hp
  have hj : j < bank.length := List.idxOf_lt_length_of_mem hq
  have hqj : bank.getD j 0 = q := by
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_idxOf hj
  rcases le_or_gt i j with hle | hgt
  · rw [min_eq_left hle, letterSlice_empty (le_refl _), List.reverse_nil, List.nil_append,
      ← letterSlice_single hi, letterSlice_append (by wr_omega) (by wr_omega),
      letterSeg_of_le hle]
    change letterSlice bank i (j + 1) = letterSlice bank i j ++ [q]
    rw [← hqj, ← letterSlice_single hj, letterSlice_append hle (by wr_omega)]
  · rw [min_eq_right (le_of_lt hgt), letterSlice_empty (le_refl _), List.append_nil, hqj,
      letterSeg_of_gt hgt]
    unfold letterSlice
    rw [show i + 1 - (j + 1) = i - j by wr_omega]

/-- Seam identity at a `max`-corner of a boundary. -/
private theorem letterSlice_max_seam {bank : List ℕ} {p q : ℕ}
    (hp : p ∈ bank) (hq : q ∈ bank) :
    let i := bank.idxOf p
    let j := bank.idxOf q
    letterSlice bank i (max i j) ++ [bank.getD (max i j) 0] ++
        (letterSlice bank j (max i j)).reverse =
      letterSeg bank p q ++ [q] := by
  intro i j
  have hi : i < bank.length := List.idxOf_lt_length_of_mem hp
  have hj : j < bank.length := List.idxOf_lt_length_of_mem hq
  have hqj : bank.getD j 0 = q := by
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_idxOf hj
  rcases le_or_gt i j with hle | hgt
  · rw [max_eq_right hle, letterSlice_empty (le_refl _), List.reverse_nil, List.append_nil, hqj,
      letterSeg_of_le hle]
    rfl
  · rw [max_eq_left (le_of_lt hgt), letterSlice_empty (le_refl _), List.nil_append,
      letterSeg_of_gt hgt]
    have hsplit : letterSlice bank j i = [q] ++ letterSlice bank (j + 1) i := by
      rw [← hqj, ← letterSlice_single hj, letterSlice_append (by wr_omega) (by wr_omega)]
    rw [hsplit, List.reverse_append, List.reverse_singleton, ← List.append_assoc]
    have hfront : [bank.getD i 0] ++ (letterSlice bank (j + 1) i).reverse =
        (letterSlice bank (j + 1) (i + 1)).reverse := by
      rw [show ([bank.getD i 0] : List ℕ) = [bank.getD i 0].reverse from rfl,
        ← List.reverse_append, ← letterSlice_single hi, letterSlice_append (by wr_omega) (by wr_omega)]
    rw [hfront]
    unfold letterSlice
    rw [show i + 1 - (j + 1) = i - j by wr_omega]

private theorem chord_nds_dropLast {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    (W : LetterChord M f Ω) :
    W.nds.dropLast = [W.startLab] ++ W.mid := by
  rw [W.nds_eq, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
  simp [LetterChord.startLab]

private theorem chord_nds_reverse_dropLast {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    (W : LetterChord M f Ω) :
    W.nds.reverse.dropLast = [W.endLab] ++ W.mid.reverse := by
  rw [W.nds_eq, List.reverse_append, List.reverse_append, List.reverse_singleton,
    List.reverse_singleton, ← List.append_assoc,
    List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
  simp [LetterChord.endLab]

/-- Every element of `letterSeg bank p q` lies in `bank` with index between `idxOf p` and
`idxOf q`. -/
private theorem mem_letterSeg_idx_bounds {bank : List ℕ} (hnd : bank.Nodup) {p q v : ℕ}
    (hp : p ∈ bank) (hq : q ∈ bank) (hv : v ∈ letterSeg bank p q) :
    v ∈ bank ∧
      min (bank.idxOf p) (bank.idxOf q) ≤ bank.idxOf v ∧
      bank.idxOf v ≤ max (bank.idxOf p) (bank.idxOf q) := by
  have hp_lt : bank.idxOf p < bank.length := List.idxOf_lt_length_of_mem hp
  have hq_lt : bank.idxOf q < bank.length := List.idxOf_lt_length_of_mem hq
  rcases le_or_gt (bank.idxOf p) (bank.idxOf q) with hle | hgt
  · rw [letterSeg_of_le hle] at hv
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
    simp only [List.length_take, List.length_drop] at hk
    have hlt : bank.idxOf p + k < bank.length := by wr_omega
    have hget : ((bank.drop (bank.idxOf p)).take (bank.idxOf q - bank.idxOf p))[k] =
        bank[bank.idxOf p + k]'hlt := by simp [List.getElem_take, List.getElem_drop]
    rw [hget]
    refine ⟨List.getElem_mem hlt, ?_, ?_⟩ <;>
      rw [List.Nodup.idxOf_getElem hnd (bank.idxOf p + k) hlt] <;> wr_omega
  · rw [letterSeg_of_gt hgt, List.mem_reverse] at hv
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
    simp only [List.length_take, List.length_drop] at hk
    have hlt : bank.idxOf q + 1 + k < bank.length := by wr_omega
    have hget : ((bank.drop (bank.idxOf q + 1)).take (bank.idxOf p - bank.idxOf q))[k] =
        bank[bank.idxOf q + 1 + k]'hlt := by simp [List.getElem_take, List.getElem_drop]
    rw [hget]
    refine ⟨List.getElem_mem hlt, ?_, ?_⟩ <;>
      rw [List.Nodup.idxOf_getElem hnd (bank.idxOf q + 1 + k) hlt] <;> wr_omega

section Ft

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g : ℕ} {P_paths radX₀ radY₀ : Fin 2 → Fin mP → Path} {radG : Fin g → Path}
  (su : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)
  (ch : su.Chords)

private theorem ft_skeleton_eq_rotate :
    ∃ r,
      [ch.labels.b 0] ++ ch.labels.inO 0 ++ [ch.labels.b 1] ++ ch.labels.inO 1 ++
        [ch.labels.b 2] ++ ch.labels.inO 2 ++ [ch.labels.b 3] ++ ch.labels.inO 3 ++
        [ch.labels.b 4] ++ ch.labels.inO 4 ++ [ch.labels.b 5] ++ ch.labels.inO 5 ++
        [ch.labels.b 6] ++ ch.labels.inO 6 ++ [ch.labels.b 7] ++ ch.labels.inO 7 =
      (letterHandleFt ch.W1 (ch.S1 1) ch.W4 (ch.S1 0) ch.W3 (ch.S2 1) ch.W2 (ch.S2 0)
        (su.Xb 0) (su.Yb 0) (su.Xb 1) (su.Yb 1)).rotate r := by
  have hmXa : ∀ φ, su.wX φ su.aS ∈ su.Xb φ := fun φ => su.mem_Xb_of_inX (su.wX_inX φ su.aS_inner)
  have hmXb : ∀ φ, su.wX φ su.bS ∈ su.Xb φ := fun φ => su.mem_Xb_of_inX (su.wX_inX φ su.bS_inner)
  have hmYa : ∀ φ, su.wY φ su.aS ∈ su.Yb φ := fun φ => su.mem_Yb_of_inY (su.wY_inY φ su.aS_inner)
  have hmYb : ∀ φ, su.wY φ su.bS ∈ su.Yb φ := fun φ => su.mem_Yb_of_inY (su.wY_inY φ su.bS_inner)
  have hcXa : ∀ φ, su.cX φ su.aS ∈ su.Xb φ := fun φ => su.mem_Xb_of_inX (su.cX_inX φ su.aS_inner)
  have hcXb : ∀ φ, su.cX φ su.bS ∈ su.Xb φ := fun φ => su.mem_Xb_of_inX (su.cX_inX φ su.bS_inner)
  have hcYa : ∀ φ, su.cY φ su.aS ∈ su.Yb φ := fun φ => su.mem_Yb_of_inY (su.cY_inY φ su.aS_inner)
  have hcYb : ∀ φ, su.cY φ su.bS ∈ su.Yb φ := fun φ => su.mem_Yb_of_inY (su.cY_inY φ su.bS_inner)
  -- The eight seam identities.
  have hs0 :
      letterSlice (su.Xb 0) (su.pcB 0) su.b0p ++ [(su.Xb 0).getD su.b0p 0] ++
          (letterSlice (su.Xb 0) (su.pwB 0) su.b0p).reverse =
        letterSeg (su.Xb 0) (ch.S2 0).endLab ch.W1.endLab ++ [ch.W1.endLab] := by
    rw [S2_endLab su ch 0, W1_endLab su ch]
    simpa only [LetterHandleSetup.b0p, max_comm, LetterHandleSetup.pcB, LetterHandleSetup.pwB] using
      letterSlice_max_seam (hcXb 0) (hmXb 0)
  have hs1 :
      (letterSlice (su.Xb 1) (su.b1p + 1) (su.pwA 1 + 1)).reverse ++ [(su.Xb 1).getD su.b1p 0] ++
          letterSlice (su.Xb 1) (su.b1p + 1) (su.pcA 1 + 1) =
        letterSeg (su.Xb 1) ch.W1.startLab (ch.S1 1).startLab ++ [(ch.S1 1).startLab] := by
    rw [W1_startLab su ch, S1_startLab su ch 1]
    exact letterSlice_min_seam (hmXa 1) (hcXa 1)
  have hs2 :
      letterSlice (su.Yb 1) (su.qcA 1) su.b2p ++ [(su.Yb 1).getD su.b2p 0] ++
          (letterSlice (su.Yb 1) (su.qwA 1) su.b2p).reverse =
        letterSeg (su.Yb 1) (ch.S1 1).endLab ch.W4.endLab ++ [ch.W4.endLab] := by
    rw [S1_endLab su ch 1, W4_endLab su ch]
    simpa only [LetterHandleSetup.b2p, max_comm, LetterHandleSetup.qcA, LetterHandleSetup.qwA] using
      letterSlice_max_seam (hcYa 1) (hmYa 1)
  have hs3 :
      (letterSlice (su.Xb 0) (su.b3p + 1) (su.pwA 0 + 1)).reverse ++ [(su.Xb 0).getD su.b3p 0] ++
          letterSlice (su.Xb 0) (su.b3p + 1) (su.pcA 0 + 1) =
        letterSeg (su.Xb 0) ch.W4.startLab (ch.S1 0).startLab ++ [(ch.S1 0).startLab] := by
    rw [W4_startLab su ch, S1_startLab su ch 0]
    exact letterSlice_min_seam (hmXa 0) (hcXa 0)
  have hs4 :
      letterSlice (su.Yb 0) (su.qcA 0) su.b4p ++ [(su.Yb 0).getD su.b4p 0] ++
          (letterSlice (su.Yb 0) (su.qwA 0) su.b4p).reverse =
        letterSeg (su.Yb 0) (ch.S1 0).endLab ch.W3.endLab ++ [ch.W3.endLab] := by
    rw [S1_endLab su ch 0, W3_endLab su ch]
    simpa only [LetterHandleSetup.b4p, max_comm, LetterHandleSetup.qcA, LetterHandleSetup.qwA] using
      letterSlice_max_seam (hcYa 0) (hmYa 0)
  have hs5 :
      (letterSlice (su.Yb 1) (su.b5p + 1) (su.qwB 1 + 1)).reverse ++ [(su.Yb 1).getD su.b5p 0] ++
          letterSlice (su.Yb 1) (su.b5p + 1) (su.qcB 1 + 1) =
        letterSeg (su.Yb 1) ch.W3.startLab (ch.S2 1).startLab ++ [(ch.S2 1).startLab] := by
    rw [W3_startLab su ch, S2_startLab su ch 1]
    exact letterSlice_min_seam (hmYb 1) (hcYb 1)
  have hs6 :
      letterSlice (su.Xb 1) (su.pcB 1) su.b6p ++ [(su.Xb 1).getD su.b6p 0] ++
          (letterSlice (su.Xb 1) (su.pwB 1) su.b6p).reverse =
        letterSeg (su.Xb 1) (ch.S2 1).endLab ch.W2.endLab ++ [ch.W2.endLab] := by
    rw [S2_endLab su ch 1, W2_endLab su ch]
    simpa only [LetterHandleSetup.b6p, max_comm, LetterHandleSetup.pcB, LetterHandleSetup.pwB] using
      letterSlice_max_seam (hcXb 1) (hmXb 1)
  have hs7 :
      (letterSlice (su.Yb 0) (su.b7p + 1) (su.qwB 0 + 1)).reverse ++ [(su.Yb 0).getD su.b7p 0] ++
          letterSlice (su.Yb 0) (su.b7p + 1) (su.qcB 0 + 1) =
        letterSeg (su.Yb 0) ch.W2.startLab (ch.S2 0).startLab ++ [(ch.S2 0).startLab] := by
    rw [W2_startLab su ch, S2_startLab su ch 0]
    exact letterSlice_min_seam (hmYb 0) (hcYb 0)
  let A := letterSlice (su.Xb 0) (su.pcB 0) su.b0p
  let B := [(su.Xb 0).getD su.b0p 0] ++ (letterSlice (su.Xb 0) (su.pwB 0) su.b0p).reverse ++
    ch.W1.mid.reverse ++ (letterSlice (su.Xb 1) (su.b1p + 1) (su.pwA 1 + 1)).reverse ++
    [(su.Xb 1).getD su.b1p 0] ++ letterSlice (su.Xb 1) (su.b1p + 1) (su.pcA 1 + 1) ++
    (ch.S1 1).mid ++ letterSlice (su.Yb 1) (su.qcA 1) su.b2p ++
    [(su.Yb 1).getD su.b2p 0] ++ (letterSlice (su.Yb 1) (su.qwA 1) su.b2p).reverse ++
    ch.W4.mid.reverse ++ (letterSlice (su.Xb 0) (su.b3p + 1) (su.pwA 0 + 1)).reverse ++
    [(su.Xb 0).getD su.b3p 0] ++ letterSlice (su.Xb 0) (su.b3p + 1) (su.pcA 0 + 1) ++
    (ch.S1 0).mid ++ letterSlice (su.Yb 0) (su.qcA 0) su.b4p ++
    [(su.Yb 0).getD su.b4p 0] ++ (letterSlice (su.Yb 0) (su.qwA 0) su.b4p).reverse ++
    ch.W3.mid.reverse ++ (letterSlice (su.Yb 1) (su.b5p + 1) (su.qwB 1 + 1)).reverse ++
    [(su.Yb 1).getD su.b5p 0] ++ letterSlice (su.Yb 1) (su.b5p + 1) (su.qcB 1 + 1) ++
    (ch.S2 1).mid ++ letterSlice (su.Xb 1) (su.pcB 1) su.b6p ++
    [(su.Xb 1).getD su.b6p 0] ++ (letterSlice (su.Xb 1) (su.pwB 1) su.b6p).reverse ++
    ch.W2.mid.reverse ++ (letterSlice (su.Yb 0) (su.b7p + 1) (su.qwB 0 + 1)).reverse ++
    [(su.Yb 0).getD su.b7p 0] ++ letterSlice (su.Yb 0) (su.b7p + 1) (su.qcB 0 + 1) ++
    (ch.S2 0).mid
  let M :=
    ch.W1.nds.reverse.dropLast ++ letterSeg (su.Xb 1) ch.W1.startLab (ch.S1 1).startLab ++
    (ch.S1 1).nds.dropLast ++ letterSeg (su.Yb 1) (ch.S1 1).endLab ch.W4.endLab ++
    ch.W4.nds.reverse.dropLast ++ letterSeg (su.Xb 0) ch.W4.startLab (ch.S1 0).startLab ++
    (ch.S1 0).nds.dropLast ++ letterSeg (su.Yb 0) (ch.S1 0).endLab ch.W3.endLab ++
    ch.W3.nds.reverse.dropLast ++ letterSeg (su.Yb 1) ch.W3.startLab (ch.S2 1).startLab ++
    (ch.S2 1).nds.dropLast ++ letterSeg (su.Xb 1) (ch.S2 1).endLab ch.W2.endLab ++
    ch.W2.nds.reverse.dropLast ++ letterSeg (su.Yb 0) ch.W2.startLab (ch.S2 0).startLab ++
    (ch.S2 0).nds.dropLast
  let S_end := letterSeg (su.Xb 0) (ch.S2 0).endLab ch.W1.endLab
  have hftX :
      [ch.labels.b 0] ++ ch.labels.inO 0 ++ [ch.labels.b 1] ++ ch.labels.inO 1 ++
        [ch.labels.b 2] ++ ch.labels.inO 2 ++ [ch.labels.b 3] ++ ch.labels.inO 3 ++
        [ch.labels.b 4] ++ ch.labels.inO 4 ++ [ch.labels.b 5] ++ ch.labels.inO 5 ++
        [ch.labels.b 6] ++ ch.labels.inO 6 ++ [ch.labels.b 7] ++ ch.labels.inO 7 = B ++ A := by
    simp only [LetterHandleSetup.Chords.labels, letterFin8, LetterHandleSetup.Chords.outerF,
      LetterHandleSetup.Chords.outerB, List.reverse_append, B, A, List.append_assoc]
  have hAB : A ++ B = S_end ++ M := by
    have hlhs : A ++ B =
        ((letterSlice (su.Xb 0) (su.pcB 0) su.b0p ++ [(su.Xb 0).getD su.b0p 0] ++
          (letterSlice (su.Xb 0) (su.pwB 0) su.b0p).reverse) ++ ch.W1.mid.reverse) ++
        (((letterSlice (su.Xb 1) (su.b1p + 1) (su.pwA 1 + 1)).reverse ++
          [(su.Xb 1).getD su.b1p 0] ++
          letterSlice (su.Xb 1) (su.b1p + 1) (su.pcA 1 + 1)) ++ (ch.S1 1).mid) ++
        ((letterSlice (su.Yb 1) (su.qcA 1) su.b2p ++ [(su.Yb 1).getD su.b2p 0] ++
          (letterSlice (su.Yb 1) (su.qwA 1) su.b2p).reverse) ++ ch.W4.mid.reverse) ++
        (((letterSlice (su.Xb 0) (su.b3p + 1) (su.pwA 0 + 1)).reverse ++
          [(su.Xb 0).getD su.b3p 0] ++
          letterSlice (su.Xb 0) (su.b3p + 1) (su.pcA 0 + 1)) ++ (ch.S1 0).mid) ++
        ((letterSlice (su.Yb 0) (su.qcA 0) su.b4p ++ [(su.Yb 0).getD su.b4p 0] ++
          (letterSlice (su.Yb 0) (su.qwA 0) su.b4p).reverse) ++ ch.W3.mid.reverse) ++
        (((letterSlice (su.Yb 1) (su.b5p + 1) (su.qwB 1 + 1)).reverse ++
          [(su.Yb 1).getD su.b5p 0] ++
          letterSlice (su.Yb 1) (su.b5p + 1) (su.qcB 1 + 1)) ++ (ch.S2 1).mid) ++
        ((letterSlice (su.Xb 1) (su.pcB 1) su.b6p ++ [(su.Xb 1).getD su.b6p 0] ++
          (letterSlice (su.Xb 1) (su.pwB 1) su.b6p).reverse) ++ ch.W2.mid.reverse) ++
        (((letterSlice (su.Yb 0) (su.b7p + 1) (su.qwB 0 + 1)).reverse ++
          [(su.Yb 0).getD su.b7p 0] ++
          letterSlice (su.Yb 0) (su.b7p + 1) (su.qcB 0 + 1)) ++ (ch.S2 0).mid) := by
      simp only [A, B, List.append_assoc]
    have hrhs : S_end ++ M =
        ((letterSeg (su.Xb 0) (ch.S2 0).endLab ch.W1.endLab ++ [ch.W1.endLab]) ++
          ch.W1.mid.reverse) ++
        ((letterSeg (su.Xb 1) ch.W1.startLab (ch.S1 1).startLab ++ [(ch.S1 1).startLab]) ++
          (ch.S1 1).mid) ++
        ((letterSeg (su.Yb 1) (ch.S1 1).endLab ch.W4.endLab ++ [ch.W4.endLab]) ++
          ch.W4.mid.reverse) ++
        ((letterSeg (su.Xb 0) ch.W4.startLab (ch.S1 0).startLab ++ [(ch.S1 0).startLab]) ++
          (ch.S1 0).mid) ++
        ((letterSeg (su.Yb 0) (ch.S1 0).endLab ch.W3.endLab ++ [ch.W3.endLab]) ++
          ch.W3.mid.reverse) ++
        ((letterSeg (su.Yb 1) ch.W3.startLab (ch.S2 1).startLab ++ [(ch.S2 1).startLab]) ++
          (ch.S2 1).mid) ++
        ((letterSeg (su.Xb 1) (ch.S2 1).endLab ch.W2.endLab ++ [ch.W2.endLab]) ++
          ch.W2.mid.reverse) ++
        ((letterSeg (su.Yb 0) ch.W2.startLab (ch.S2 0).startLab ++ [(ch.S2 0).startLab]) ++
          (ch.S2 0).mid) := by
      dsimp only [S_end, M]
      rw [chord_nds_reverse_dropLast ch.W1, chord_nds_dropLast (ch.S1 1),
        chord_nds_reverse_dropLast ch.W4, chord_nds_dropLast (ch.S1 0),
        chord_nds_reverse_dropLast ch.W3, chord_nds_dropLast (ch.S2 1),
        chord_nds_reverse_dropLast ch.W2, chord_nds_dropLast (ch.S2 0)]
      simp only [List.append_assoc]
    rw [hlhs, hrhs, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
  have hftH : letterHandleFt ch.W1 (ch.S1 1) ch.W4 (ch.S1 0) ch.W3 (ch.S2 1) ch.W2 (ch.S2 0)
      (su.Xb 0) (su.Yb 0) (su.Xb 1) (su.Yb 1) = M ++ S_end := by
    simp only [letterHandleFt, M, S_end, List.append_assoc]
  refine ⟨M.length + A.length, ?_⟩
  rw [hftX, hftH, ← List.rotate_rotate, List.rotate_append_length_eq, ← hAB,
    List.rotate_append_length_eq]

private theorem unpack_sph_ft (X : ch.PieceRing) (sph : BandSphere S.graph n)
    (hsM : sph.M = X.toChordRing.toRing.fin.A)
    (hsft : HEq sph.fOut X.toChordRing.toRing.ft)
    (hscs : sph.cells = X.toChordRing.cells) :
    (sph.M.faceLabs sph.fOut =
      ([ch.labels.b 0] ++ ch.labels.inO 0 ++ [ch.labels.b 1] ++ ch.labels.inO 1 ++
        [ch.labels.b 2] ++ ch.labels.inO 2 ++ [ch.labels.b 3] ++ ch.labels.inO 3 ++
        [ch.labels.b 4] ++ ch.labels.inO 4 ++ [ch.labels.b 5] ++ ch.labels.inO 5 ++
        [ch.labels.b 6] ++ ch.labels.inO 6 ++ [ch.labels.b 7] ++ ch.labels.inO 7).map some) ∧
    (∀ c ∈ sph.cells, c ∈ (Ma su).cells ∨ c ∈ (MR su 0).cells ∨ c ∈ (MR su 1).cells) := by
  cases sph
  dsimp only at hsM hsft hscs
  subst hsM; subst hsft; subst hscs
  dsimp only
  constructor
  · rw [X.toChordRing.toRing.ft_faceLabs]
    exact X.hfs1
  · intro c hc
    obtain ⟨i, hi⟩ := (mem_letterCells X.toChordRing.keptCells).mp hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hi
    have hmem_src : ∀ {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (W : LetterChord M f Ω)
        {cs : List Cell} (refs : ∀ t : Fin cs.length, CellRefinement M cs[t])
        {j : ℕ} (hj : j < (letterKeptCells W cs refs).length),
        (letterKeptCells W cs refs)[j]'hj ∈ cs := by
      intro M f Ω W cs refs j hj
      have hget : (letterKeptCells W cs refs)[j]'hj = cs[letterKeptAt W cs refs ⟨j, hj⟩] :=
        letterKeptCells_getElem W cs refs ⟨j, hj⟩
      rw [hget]; exact List.getElem_mem _
    fin_cases i
    · exact Or.inl (hmem_src ch.W1 su.msA.refs hj)
    · exact Or.inr (Or.inr (hmem_src (ch.S1 1) (su.msR 1).refs hj))
    · exact Or.inl (hmem_src ch.W4 su.msA.refs hj)
    · exact Or.inr (Or.inl (hmem_src (ch.S1 0) (su.msR 0).refs hj))
    · exact Or.inl (hmem_src ch.W3 su.msA.refs hj)
    · exact Or.inr (Or.inr (hmem_src (ch.S2 1) (su.msR 1).refs hj))
    · exact Or.inl (hmem_src ch.W2 su.msA.refs hj)
    · exact Or.inr (Or.inl (hmem_src (ch.S2 0) (su.msR 0).refs hj))

public section

/-- The outside face of `sph` reads a rotation of `letterHandleFt`. -/
theorem ft_labs (X : ch.PieceRing) (sph : BandSphere S.graph n)
    (hsM : sph.M = X.toChordRing.toRing.fin.A)
    (hsft : HEq sph.fOut X.toChordRing.toRing.ft)
    (hscs : sph.cells = X.toChordRing.cells) :
    ∃ r,
      sph.M.faceLabs sph.fOut =
        ((letterHandleFt ch.W1 (ch.S1 1) ch.W4 (ch.S1 0) ch.W3 (ch.S2 1) ch.W2 (ch.S2 0)
          ([su.x1' 0] ++ su.inX' 0 ++ [su.xR' 0]) ([su.yR' 0] ++ su.inY' 0 ++ [su.y1' 0])
          ([su.x1' 1] ++ su.inX' 1 ++ [su.xR' 1]) ([su.yR' 1] ++ su.inY' 1 ++ [su.y1' 1])).rotate
            r).map some ∨
      sph.M.faceLabs sph.fOut =
        ((letterHandleFt ch.W1 (ch.S1 1) ch.W4 (ch.S1 0) ch.W3 (ch.S2 1) ch.W2 (ch.S2 0)
          ([su.x1' 0] ++ su.inX' 0 ++ [su.xR' 0]) ([su.yR' 0] ++ su.inY' 0 ++ [su.y1' 0])
          ([su.x1' 1] ++ su.inX' 1 ++ [su.xR' 1]) ([su.yR' 1] ++ su.inY' 1 ++ [su.y1' 1])).rotate
            r).reverse.map some := by
  obtain ⟨r, hr⟩ := ft_skeleton_eq_rotate su ch
  refine ⟨r, Or.inl ?_⟩
  rw [(unpack_sph_ft su ch X sph hsM hsft hscs).1, hr]
  rfl

/-- Any vertex of `sph` (node or cell vertex) that belongs to `su.Vout` is an opening terminal. -/
theorem Vout_sph (X : ch.PieceRing) (sph : BandSphere S.graph n)
    (hsM : sph.M = X.toChordRing.toRing.fin.A)
    (hsft : HEq sph.fOut X.toChordRing.toRing.ft)
    (hscs : sph.cells = X.toChordRing.cells)
    (hports : sph.ports = su.openPorts) :
    ∀ v ∈ su.Vout, (sph.M.IsNode v ∨ ∃ c ∈ sph.cells, v ∈ c.verts) → v ∈ sph.ports := by
  intro v hv hsph
  rw [hports]
  have hsrc : su.InA v ∨ su.InR 0 v ∨ su.InR 1 v := by
    rcases hsph with hnode | ⟨c, hc, hvc⟩
    · obtain ⟨i, hi⟩ := (HandleRays.sph_isNode_iff X sph hsM hsft hscs v).mp hnode
      fin_cases i
      · exact Or.inl (Or.inl (ch.W1.node_of_piece hi))
      · exact Or.inr (Or.inr (Or.inl ((ch.S1 1).node_of_piece hi)))
      · exact Or.inl (Or.inl (ch.W4.node_of_piece hi))
      · exact Or.inr (Or.inl (Or.inl ((ch.S1 0).node_of_piece hi)))
      · exact Or.inl (Or.inl (ch.W3.node_of_piece hi))
      · exact Or.inr (Or.inr (Or.inl ((ch.S2 1).node_of_piece hi)))
      · exact Or.inl (Or.inl (ch.W2.node_of_piece hi))
      · exact Or.inr (Or.inl (Or.inl ((ch.S2 0).node_of_piece hi)))
    · rcases (unpack_sph_ft su ch X sph hsM hsft hscs).2 c hc with hA | h0 | h1
      · exact Or.inl (Or.inr ⟨c, hA, hvc⟩)
      · exact Or.inr (Or.inl (Or.inr ⟨c, h0, hvc⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨c, h1, hvc⟩))
  rcases hv.2.2 with ⟨hnotA, hnot0, hnot1⟩ | hport
  · rcases hsrc with hA | h0 | h1
    · exact absurd hA hnotA
    · exact absurd h0 hnot0
    · exact absurd h1 hnot1
  · exact hport

/-! ## Avoidance of the top cycle `D_{3n+1}` -/

/-- A vertex on `Ω_g` lying on the `top` cycle `D_{3n+1}` lies on the prefix of path `kA_top` or
`kB_top` of some family `φ : Fin 2` up to its restriction point. -/
theorem top_Ω_on_rail {v : ℕ}
    (hvD : v ∈ (su.cyc.D ⟨3 * n + 1, by wr_omega⟩).verts) (hvΩ : v ∈ su.ext.rc.Ω_g) :
    let top : Fin (3 * n + 3) := ⟨3 * n + 1, by wr_omega⟩
    let kA := letterRailA hn top
    let kB := letterRailB hn top
    ∃ φ : Fin 2,
      (v ∈ ((su.radX φ kA).subpath 0 (su.ext.bX0 φ (su.ext.sel φ kA))).verts ∨
       v ∈ ((su.radY φ kA).subpath 0 (su.ext.bY0 φ (su.ext.sel φ kA))).verts) ∨
      (v ∈ ((su.radX φ kB).subpath 0 (su.ext.bX0 φ (su.ext.sel φ kB))).verts ∨
       v ∈ ((su.radY φ kB).subpath 0 (su.ext.bY0 φ (su.ext.sel φ kB))).verts) := by
  intro top kA kB
  have hmid_Ω : ∀ (φ : Fin 2) (k : Fin (8 * n)),
      v ∈ (su.railMid top φ k).verts →
      v ∈ ((su.radX φ k).subpath 0 (su.ext.bX0 φ (su.ext.sel φ k))).verts ∨
      v ∈ ((su.radY φ k).subpath 0 (su.ext.bY0 φ (su.ext.sel φ k))).verts := by
    intro φ k hvm
    rcases (su.cyc.hmid_verts top φ k v).mp hvm with hX | hR' | hY
    · left
      obtain ⟨q, -, hq2, hq_lt, rfl⟩ :=
        (Path.mem_subpath_verts_iff (le_of_lt (su.cyc.hax top φ k))
          (Nat.lt_of_succ_lt (su.ext.hbX0 φ _)) _).mp hX
      exact (Path.mem_subpath_verts_iff (Nat.zero_le _)
        (Nat.lt_of_succ_lt (su.ext.hbX0 φ _)) _).mpr ⟨q, Nat.zero_le _, hq2, hq_lt, rfl⟩
    · by_cases hx : v = su.cX φ k
      · left; exact hx ▸ su.cX_mem_pre φ k
      · by_cases hy : v = su.cY φ k
        · right; exact hy ▸ su.cY_mem_pre φ k
        · exact ((su.rail_inner hR' hx hy).2 hvΩ).elim
    · right
      obtain ⟨q, -, hq2, hq_lt, rfl⟩ :=
        (Path.mem_subpath_verts_iff (le_of_lt (su.cyc.hay top φ k))
          (Nat.lt_of_succ_lt (su.ext.hbY0 φ _)) _).mp hY
      exact (Path.mem_subpath_verts_iff (Nat.zero_le _)
        (Nat.lt_of_succ_lt (su.ext.hbY0 φ _)) _).mpr ⟨q, Nat.zero_le _, hq2, hq_lt, rfl⟩
  have hCg : v ∈ (C su.gR).verts := su.pre_C hvΩ
  have hring_ne : su.gR ≠ su.ring top := by
    intro h; have := congrArg Fin.val h; dsimp [LetterHandleSetup.gR, LetterHandleSetup.ring, top] at this
    wr_omega
  rcases (su.cyc.hD_verts top v).mp hvD with ⟨φ, k, hk, hvm⟩ | ⟨P, hP, hvP⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact ⟨φ, Or.inl (hmid_Ω φ kA hvm)⟩
    · exact ⟨φ, Or.inr (hmid_Ω φ kB hvm)⟩
  · exact (Set.disjoint_left.mp (hN.disjoint _ _ hring_ne) hCg
      ((su.cyc.harc top P hP).2.2.1 v hvP)).elim

/-- Any vertex on the leg `legX φ k` (for `k ∈ {aS, bS}`) lies on `D (letterEx n)`. -/
private theorem legX_mem_D_ex {φ : Fin 2} {k : Fin (8 * n)} (hk : k = su.aS ∨ k = su.bS) {u : ℕ}
    (hu : u ∈ (su.legX φ k).verts) : u ∈ (su.cyc.D (letterEx n)).verts := by
  refine (su.cyc.hD_verts (letterEx n) u).mpr (Or.inl ⟨φ, k, ?_, ?_⟩)
  · rcases hk with rfl | rfl <;> simp [LetterHandleSetup.aS, LetterHandleSetup.bS]
  · rw [su.cyc.hmid_verts]
    left
    obtain ⟨q, hq1, hq2, hq_lt, rfl⟩ :=
      (Path.mem_subpath_verts_iff (le_of_lt (su.ax_lt_fX (letterEx n) φ k))
        (su.fX_lt φ k) _).mp hu
    exact (Path.mem_subpath_verts_iff (le_of_lt (su.cyc.hax (letterEx n) φ k))
      (Nat.lt_of_succ_lt (su.ext.hbX0 φ _)) _).mpr
      ⟨q, hq1, le_trans hq2 (su.fX_le φ k), hq_lt, rfl⟩

/-- Any vertex on the leg `legY φ k` (for `k ∈ {aS, bS}`) lies on `D (letterEx n)`. -/
private theorem legY_mem_D_ex {φ : Fin 2} {k : Fin (8 * n)} (hk : k = su.aS ∨ k = su.bS) {u : ℕ}
    (hu : u ∈ (su.legY φ k).verts) : u ∈ (su.cyc.D (letterEx n)).verts := by
  refine (su.cyc.hD_verts (letterEx n) u).mpr (Or.inl ⟨φ, k, ?_, ?_⟩)
  · rcases hk with rfl | rfl <;> simp [LetterHandleSetup.aS, LetterHandleSetup.bS]
  · rw [su.cyc.hmid_verts]
    right; right
    obtain ⟨q, hq1, hq2, hq_lt, rfl⟩ :=
      (Path.mem_subpath_verts_iff (le_of_lt (su.ay_lt_fY (letterEx n) φ k))
        (su.fY_lt φ k) _).mp hu
    exact (Path.mem_subpath_verts_iff (le_of_lt (su.cyc.hay (letterEx n) φ k))
      (Nat.lt_of_succ_lt (su.ext.hbY0 φ _)) _).mpr
      ⟨q, hq1, le_trans hq2 (su.fY_le φ k), hq_lt, rfl⟩

/-- Distinct boundaries (`Xb 0`, `Xb 1`, `Yb 0`, `Yb 1`) are pairwise disjoint. -/
private theorem banks_disj {v : ℕ} :
    (v ∈ su.Xb 0 → v ∉ su.Xb 1 ∧ v ∉ su.Yb 0 ∧ v ∉ su.Yb 1) ∧
    (v ∈ su.Xb 1 → v ∉ su.Xb 0 ∧ v ∉ su.Yb 0 ∧ v ∉ su.Yb 1) ∧
    (v ∈ su.Yb 0 → v ∉ su.Xb 0 ∧ v ∉ su.Xb 1 ∧ v ∉ su.Yb 1) ∧
    (v ∈ su.Yb 1 → v ∉ su.Xb 0 ∧ v ∉ su.Xb 1 ∧ v ∉ su.Yb 0) := by
  have hnd := su.Ωc_nodup
  rw [su.Ωc_eq] at hnd
  have hcnt := List.nodup_iff_count_le_one.mp hnd v
  simp only [List.count_append] at hcnt
  have hx0 : v ∈ su.Xb 0 → 0 < (su.Xb 0).count v := List.count_pos_iff.mpr
  have hx1 : v ∈ su.Xb 1 → 0 < (su.Xb 1).count v := List.count_pos_iff.mpr
  have hy0 : v ∈ su.Yb 0 → 0 < (su.Yb 0).count v := List.count_pos_iff.mpr
  have hy1 : v ∈ su.Yb 1 → 0 < (su.Yb 1).count v := List.count_pos_iff.mpr
  refine ⟨fun h => ⟨fun h' => by have := hx0 h; have := hx1 h'; wr_omega,
      fun h' => by have := hx0 h; have := hy0 h'; wr_omega,
      fun h' => by have := hx0 h; have := hy1 h'; wr_omega⟩,
    fun h => ⟨fun h' => by have := hx1 h; have := hx0 h'; wr_omega,
      fun h' => by have := hx1 h; have := hy0 h'; wr_omega,
      fun h' => by have := hx1 h; have := hy1 h'; wr_omega⟩,
    fun h => ⟨fun h' => by have := hy0 h; have := hx0 h'; wr_omega,
      fun h' => by have := hy0 h; have := hx1 h'; wr_omega,
      fun h' => by have := hy0 h; have := hy1 h'; wr_omega⟩,
    fun h => ⟨fun h' => by have := hy1 h; have := hx0 h'; wr_omega,
      fun h' => by have := hy1 h; have := hx1 h'; wr_omega,
      fun h' => by have := hy1 h; have := hy0 h'; wr_omega⟩⟩

/-- Every label of `letterHandleFt` misses the top cycle `D_{3n+1}`. -/
theorem ft_top (sph : BandSphere S.graph n)
    (hD : ∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩) :
    ∀ v ∈ letterHandleFt ch.W1 (ch.S1 1) ch.W4 (ch.S1 0) ch.W3 (ch.S2 1) ch.W2 (ch.S2 0)
        ([su.x1' 0] ++ su.inX' 0 ++ [su.xR' 0]) ([su.yR' 0] ++ su.inY' 0 ++ [su.y1' 0])
        ([su.x1' 1] ++ su.inX' 1 ++ [su.xR' 1]) ([su.yR' 1] ++ su.inY' 1 ++ [su.y1' 1]),
      v ∉ (sph.D (BandSphere.top n)).verts := by
  intro v hv hvD
  rw [hD (BandSphere.top n)] at hvD
  let top : Fin (3 * n + 3) := ⟨3 * n + 1, by wr_omega⟩
  change v ∈ (su.cyc.D top).verts at hvD
  have htop_ne : top ≠ letterEx n := by
    intro h; have := congrArg Fin.val h; dsimp [top, letterEx] at this; wr_omega
  have hD_disj : v ∉ (su.cyc.D (letterEx n)).verts := fun hEx =>
    Set.disjoint_left.mp (su.cyc.hD_disj top (letterEx n) htop_ne) hvD hEx
  -- Every vertex of the 8 chords lies on `D (letterEx n)`.
  have hW1_sub : ∀ u ∈ ch.W1.nds, u ∈ (su.cyc.D (letterEx n)).verts := fun u hu => by
    rcases (su.pathW1_props.2.2.2.2.1 u).mp ((ch.W1_nds u).mp hu).1 with h1 | h2 | h3
    · exact legX_mem_D_ex su (Or.inl rfl) h1
    · exact (su.cyc.hD_verts (letterEx n) u).mpr (Or.inr ⟨_, by simp, h2⟩)
    · exact legX_mem_D_ex su (Or.inr rfl) h3
  have hW2_sub : ∀ u ∈ ch.W2.nds, u ∈ (su.cyc.D (letterEx n)).verts := fun u hu => by
    rcases (su.pathW2_props.2.2.2.2.1 u).mp ((ch.W2_nds u).mp hu).1 with h1 | h2 | h3
    · exact legY_mem_D_ex su (Or.inr rfl) h1
    · exact (su.cyc.hD_verts (letterEx n) u).mpr (Or.inr ⟨_, by simp, h2⟩)
    · exact legX_mem_D_ex su (Or.inr rfl) h3
  have hW3_sub : ∀ u ∈ ch.W3.nds, u ∈ (su.cyc.D (letterEx n)).verts := fun u hu => by
    rcases (su.pathW3_props.2.2.2.2.1 u).mp ((ch.W3_nds u).mp hu).1 with h1 | h2 | h3
    · exact legY_mem_D_ex su (Or.inr rfl) h1
    · exact (su.cyc.hD_verts (letterEx n) u).mpr (Or.inr ⟨_, by simp, h2⟩)
    · exact legY_mem_D_ex su (Or.inl rfl) h3
  have hW4_sub : ∀ u ∈ ch.W4.nds, u ∈ (su.cyc.D (letterEx n)).verts := fun u hu => by
    rcases (su.pathW4_props.2.2.2.2.1 u).mp ((ch.W4_nds u).mp hu).1 with h1 | h2 | h3
    · exact legX_mem_D_ex su (Or.inl rfl) h1
    · exact (su.cyc.hD_verts (letterEx n) u).mpr (Or.inr ⟨_, by simp, h2⟩)
    · exact legY_mem_D_ex su (Or.inl rfl) h3
  have hS1_sub : ∀ φ u, u ∈ (ch.S1 φ).nds → u ∈ (su.cyc.D (letterEx n)).verts := fun φ u hu => by
    refine (su.cyc.hD_verts (letterEx n) u).mpr (Or.inl ⟨φ, su.aS, by simp [LetterHandleSetup.aS], ?_⟩)
    rw [su.cyc.hmid_verts]
    exact Or.inr (Or.inl ((ch.S1_nds φ u).mp hu).1)
  have hS2_sub : ∀ φ u, u ∈ (ch.S2 φ).nds → u ∈ (su.cyc.D (letterEx n)).verts := fun φ u hu => by
    refine (su.cyc.hD_verts (letterEx n) u).mpr (Or.inl ⟨φ, su.bS, by simp [LetterHandleSetup.bS], ?_⟩)
    rw [su.cyc.hmid_verts]
    have hp : u ∈ (su.ext.rc.emb.pushPath ((su.ext.st φ).rails su.bS)).verts := by
      simpa [LetterHandleSetup.pathS2, Path.reverse] using ((ch.S2_nds φ u).mp hu).1
    exact Or.inr (Or.inl hp)
  -- Path bounds for `top`.
  let kA := letterRailA hn top
  let kB := letterRailB hn top
  have hkA_val : kA.1 = 3 * n + 3 := by simp only [kA, letterRailA, top]; wr_omega
  have hkB_val : kB.1 = 5 * n - 4 := by simp only [kB, letterRailB, top]; wr_omega
  have haS := su.aS_val
  have hbS := su.bS_val
  have hkA_in : 2 ≤ kA.1 ∧ kA.1 ≤ 8 * n - 3 := by wr_omega
  have hkB_in : 2 ≤ kB.1 ∧ kB.1 ≤ 8 * n - 3 := by wr_omega
  have hkA_lt : kA < su.aS := Fin.lt_def.mpr (by wr_omega)
  have hlt_kB : su.bS < kB := Fin.lt_def.mpr (by wr_omega)
  -- Boundary-index exclusions on `D top`.
  have hX_out : ∀ φ : Fin 2, v ∈ su.Xb φ →
      (su.Xb φ).idxOf v < min (su.pwA φ) (su.pcA φ) ∨
      max (su.pwB φ) (su.pcB φ) < (su.Xb φ).idxOf v := by
    intro φ hvX
    have hvΩ : v ∈ su.ext.rc.Ω_g := su.Xb_Ω hvX
    obtain ⟨ψ, (hX | hY) | (hX | hY)⟩ := top_Ω_on_rail su hvD hvΩ
    · have hψ : ψ = φ := by
        have hmem := su.mem_Xb_of_inX (su.mem_inX hkA_in.1 hkA_in.2 hX hvΩ)
        fin_cases φ <;> fin_cases ψ
        · rfl
        · exact ((banks_disj su).1 hvX).1 hmem |>.elim
        · exact ((banks_disj su).2.1 hvX).1 hmem |>.elim
        · rfl
      subst hψ
      left
      exact lt_min
        (su.X_order hkA_in.1 hkA_lt su.aS_inner.2 hX hvΩ (su.wX_mem_pre _ _) (su.wX_Ω _ _))
        (su.X_order hkA_in.1 hkA_lt su.aS_inner.2 hX hvΩ (su.cX_mem_pre _ _) (su.cX_Ω _ _))
    · have hmem := su.mem_Yb_of_inY (su.mem_inY hkA_in.1 hkA_in.2 hY hvΩ)
      fin_cases φ <;> fin_cases ψ
      · exact ((banks_disj su).1 hvX).2.1 hmem |>.elim
      · exact ((banks_disj su).1 hvX).2.2 hmem |>.elim
      · exact ((banks_disj su).2.1 hvX).2.1 hmem |>.elim
      · exact ((banks_disj su).2.1 hvX).2.2 hmem |>.elim
    · have hψ : ψ = φ := by
        have hmem := su.mem_Xb_of_inX (su.mem_inX hkB_in.1 hkB_in.2 hX hvΩ)
        fin_cases φ <;> fin_cases ψ
        · rfl
        · exact ((banks_disj su).1 hvX).1 hmem |>.elim
        · exact ((banks_disj su).2.1 hvX).1 hmem |>.elim
        · rfl
      subst hψ
      right
      exact max_lt
        (su.X_order su.bS_inner.1 hlt_kB hkB_in.2 (su.wX_mem_pre _ _) (su.wX_Ω _ _) hX hvΩ)
        (su.X_order su.bS_inner.1 hlt_kB hkB_in.2 (su.cX_mem_pre _ _) (su.cX_Ω _ _) hX hvΩ)
    · have hmem := su.mem_Yb_of_inY (su.mem_inY hkB_in.1 hkB_in.2 hY hvΩ)
      fin_cases φ <;> fin_cases ψ
      · exact ((banks_disj su).1 hvX).2.1 hmem |>.elim
      · exact ((banks_disj su).1 hvX).2.2 hmem |>.elim
      · exact ((banks_disj su).2.1 hvX).2.1 hmem |>.elim
      · exact ((banks_disj su).2.1 hvX).2.2 hmem |>.elim
  have hY_out : ∀ φ : Fin 2, v ∈ su.Yb φ →
      (su.Yb φ).idxOf v < min (su.qwB φ) (su.qcB φ) ∨
      max (su.qwA φ) (su.qcA φ) < (su.Yb φ).idxOf v := by
    intro φ hvY
    have hvΩ : v ∈ su.ext.rc.Ω_g := su.Yb_Ω hvY
    obtain ⟨ψ, (hX | hY) | (hX | hY)⟩ := top_Ω_on_rail su hvD hvΩ
    · have hmem := su.mem_Xb_of_inX (su.mem_inX hkA_in.1 hkA_in.2 hX hvΩ)
      fin_cases φ <;> fin_cases ψ
      · exact ((banks_disj su).2.2.1 hvY).1 hmem |>.elim
      · exact ((banks_disj su).2.2.1 hvY).2.1 hmem |>.elim
      · exact ((banks_disj su).2.2.2 hvY).1 hmem |>.elim
      · exact ((banks_disj su).2.2.2 hvY).2.1 hmem |>.elim
    · have hψ : ψ = φ := by
        have hmem := su.mem_Yb_of_inY (su.mem_inY hkA_in.1 hkA_in.2 hY hvΩ)
        fin_cases φ <;> fin_cases ψ
        · rfl
        · exact ((banks_disj su).2.2.1 hvY).2.2 hmem |>.elim
        · exact ((banks_disj su).2.2.2 hvY).2.2 hmem |>.elim
        · rfl
      subst hψ
      right
      exact max_lt
        (su.Y_order hkA_in.1 hkA_lt su.aS_inner.2 hY hvΩ (su.wY_mem_pre _ _) (su.wY_Ω _ _))
        (su.Y_order hkA_in.1 hkA_lt su.aS_inner.2 hY hvΩ (su.cY_mem_pre _ _) (su.cY_Ω _ _))
    · have hmem := su.mem_Xb_of_inX (su.mem_inX hkB_in.1 hkB_in.2 hX hvΩ)
      fin_cases φ <;> fin_cases ψ
      · exact ((banks_disj su).2.2.1 hvY).1 hmem |>.elim
      · exact ((banks_disj su).2.2.1 hvY).2.1 hmem |>.elim
      · exact ((banks_disj su).2.2.2 hvY).1 hmem |>.elim
      · exact ((banks_disj su).2.2.2 hvY).2.1 hmem |>.elim
    · have hψ : ψ = φ := by
        have hmem := su.mem_Yb_of_inY (su.mem_inY hkB_in.1 hkB_in.2 hY hvΩ)
        fin_cases φ <;> fin_cases ψ
        · rfl
        · exact ((banks_disj su).2.2.1 hvY).2.2 hmem |>.elim
        · exact ((banks_disj su).2.2.2 hvY).2.2 hmem |>.elim
        · rfl
      subst hψ
      left
      exact lt_min
        (su.Y_order su.bS_inner.1 hlt_kB hkB_in.2 (su.wY_mem_pre _ _) (su.wY_Ω _ _) hY hvΩ)
        (su.Y_order su.bS_inner.1 hlt_kB hkB_in.2 (su.cY_mem_pre _ _) (su.cY_Ω _ _) hY hvΩ)
  -- Helper for boundary segments on `Xb φ` and `Yb φ`.
  have hsegX : ∀ (φ : Fin 2) {p q : ℕ} (hp : p ∈ su.Xb φ) (hq : q ∈ su.Xb φ),
      min (su.pwA φ) (su.pcA φ) ≤ min ((su.Xb φ).idxOf p) ((su.Xb φ).idxOf q) →
      max ((su.Xb φ).idxOf p) ((su.Xb φ).idxOf q) ≤ max (su.pwB φ) (su.pcB φ) →
      v ∉ letterSeg (su.Xb φ) p q := by
    intro φ p q hp hq h1 h2 hseg
    obtain ⟨hvX, hlo, hhi⟩ := mem_letterSeg_idx_bounds (su.Xb_nodup φ) hp hq hseg
    rcases hX_out φ hvX with h | h <;> wr_omega
  have hsegY : ∀ (φ : Fin 2) {p q : ℕ} (hp : p ∈ su.Yb φ) (hq : q ∈ su.Yb φ),
      min (su.qwB φ) (su.qcB φ) ≤ min ((su.Yb φ).idxOf p) ((su.Yb φ).idxOf q) →
      max ((su.Yb φ).idxOf p) ((su.Yb φ).idxOf q) ≤ max (su.qwA φ) (su.qcA φ) →
      v ∉ letterSeg (su.Yb φ) p q := by
    intro φ p q hp hq h1 h2 hseg
    obtain ⟨hvY, hlo, hhi⟩ := mem_letterSeg_idx_bounds (su.Yb_nodup φ) hp hq hseg
    rcases hY_out φ hvY with h | h <;> wr_omega
  have ho0 := su.ends_order 0
  have ho1 := su.ends_order 1
  change v ∈ letterHandleFt ch.W1 (ch.S1 1) ch.W4 (ch.S1 0) ch.W3 (ch.S2 1) ch.W2 (ch.S2 0)
    (su.Xb 0) (su.Yb 0) (su.Xb 1) (su.Yb 1) at hv
  unfold letterHandleFt at hv
  simp only [List.mem_append] at hv
  rcases hv with ((((((((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) |
      h9) | h10) | h11) | h12) | h13) | h14) | h15) | h16
  · exact hD_disj (hW1_sub v (List.mem_reverse.mp ((List.dropLast_sublist _).subset h1)))
  · rw [W1_startLab su ch, S1_startLab su ch 1] at h2
    exact hsegX 1 (su.mem_Xb_of_inX (su.wX_inX 1 su.aS_inner))
      (su.mem_Xb_of_inX (su.cX_inX 1 su.aS_inner)) (le_refl _) (by
        dsimp only [LetterHandleSetup.pwA, LetterHandleSetup.pcA,
          LetterHandleSetup.pwB, LetterHandleSetup.pcB] at ho1 ⊢; wr_omega) h2
  · exact hD_disj (hS1_sub 1 v ((List.dropLast_sublist _).subset h3))
  · rw [S1_endLab su ch 1, W4_endLab su ch] at h4
    exact hsegY 1 (su.mem_Yb_of_inY (su.cY_inY 1 su.aS_inner))
      (su.mem_Yb_of_inY (su.wY_inY 1 su.aS_inner)) (by
        dsimp only [LetterHandleSetup.qwA, LetterHandleSetup.qcA,
          LetterHandleSetup.qwB, LetterHandleSetup.qcB] at ho1 ⊢; wr_omega)
      (by dsimp only [LetterHandleSetup.qwA, LetterHandleSetup.qcA]; wr_omega) h4
  · exact hD_disj (hW4_sub v (List.mem_reverse.mp ((List.dropLast_sublist _).subset h5)))
  · rw [W4_startLab su ch, S1_startLab su ch 0] at h6
    exact hsegX 0 (su.mem_Xb_of_inX (su.wX_inX 0 su.aS_inner))
      (su.mem_Xb_of_inX (su.cX_inX 0 su.aS_inner)) (le_refl _) (by
        dsimp only [LetterHandleSetup.pwA, LetterHandleSetup.pcA,
          LetterHandleSetup.pwB, LetterHandleSetup.pcB] at ho0 ⊢; wr_omega) h6
  · exact hD_disj (hS1_sub 0 v ((List.dropLast_sublist _).subset h7))
  · rw [S1_endLab su ch 0, W3_endLab su ch] at h8
    exact hsegY 0 (su.mem_Yb_of_inY (su.cY_inY 0 su.aS_inner))
      (su.mem_Yb_of_inY (su.wY_inY 0 su.aS_inner)) (by
        dsimp only [LetterHandleSetup.qwA, LetterHandleSetup.qcA,
          LetterHandleSetup.qwB, LetterHandleSetup.qcB] at ho0 ⊢; wr_omega)
      (by dsimp only [LetterHandleSetup.qwA, LetterHandleSetup.qcA]; wr_omega) h8
  · exact hD_disj (hW3_sub v (List.mem_reverse.mp ((List.dropLast_sublist _).subset h9)))
  · rw [W3_startLab su ch, S2_startLab su ch 1] at h10
    exact hsegY 1 (su.mem_Yb_of_inY (su.wY_inY 1 su.bS_inner))
      (su.mem_Yb_of_inY (su.cY_inY 1 su.bS_inner)) (le_refl _) (by
        dsimp only [LetterHandleSetup.qwA, LetterHandleSetup.qcA,
          LetterHandleSetup.qwB, LetterHandleSetup.qcB] at ho1 ⊢; wr_omega) h10
  · exact hD_disj (hS2_sub 1 v ((List.dropLast_sublist _).subset h11))
  · rw [S2_endLab su ch 1, W2_endLab su ch] at h12
    exact hsegX 1 (su.mem_Xb_of_inX (su.cX_inX 1 su.bS_inner))
      (su.mem_Xb_of_inX (su.wX_inX 1 su.bS_inner)) (by
        dsimp only [LetterHandleSetup.pwA, LetterHandleSetup.pcA,
          LetterHandleSetup.pwB, LetterHandleSetup.pcB] at ho1 ⊢; wr_omega)
      (by dsimp only [LetterHandleSetup.pwB, LetterHandleSetup.pcB]; wr_omega) h12
  · exact hD_disj (hW2_sub v (List.mem_reverse.mp ((List.dropLast_sublist _).subset h13)))
  · rw [W2_startLab su ch, S2_startLab su ch 0] at h14
    exact hsegY 0 (su.mem_Yb_of_inY (su.wY_inY 0 su.bS_inner))
      (su.mem_Yb_of_inY (su.cY_inY 0 su.bS_inner)) (le_refl _) (by
        dsimp only [LetterHandleSetup.qwA, LetterHandleSetup.qcA,
          LetterHandleSetup.qwB, LetterHandleSetup.qcB] at ho0 ⊢; wr_omega) h14
  · exact hD_disj (hS2_sub 0 v ((List.dropLast_sublist _).subset h15))
  · rw [S2_endLab su ch 0, W1_endLab su ch] at h16
    exact hsegX 0 (su.mem_Xb_of_inX (su.cX_inX 0 su.bS_inner))
      (su.mem_Xb_of_inX (su.wX_inX 0 su.bS_inner)) (by
        dsimp only [LetterHandleSetup.pwA, LetterHandleSetup.pcA,
          LetterHandleSetup.pwB, LetterHandleSetup.pcB] at ho0 ⊢; wr_omega)
      (by dsimp only [LetterHandleSetup.pwB, LetterHandleSetup.pcB]; wr_omega) h16

end

end Ft

end HandleInput

end MinorDecomp
