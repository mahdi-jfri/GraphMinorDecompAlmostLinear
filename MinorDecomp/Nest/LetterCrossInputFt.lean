module

public import MinorDecomp.Nest.LetterCrossInputSrc
import all MinorDecomp.Nest.Lemma107LetterOfChords
import MinorDecomp.Nest.LetterCrossHostSeg
import MinorDecomp.Nest.LetterCrossRaysUnpack
import MinorDecomp.Wram.FastArithHook

/-!
# Outside face, terminals, and top-cycle avoidance for the host input of a crosscap band

Supports the proof of `LetterCrossInputStatement` (Lemma 10.7, `lem:band-step`) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026).

This file proves:
1. Seam identities connecting `letterSlice` and `letterSeg`, yielding `ft_labs` (the outside face
   of `sph` reads a rotation of `letterCrossFt`).
2. `Vout_sph` (any vertex of `sph` in `su.Vout` lies in `sph.ports`).
3. `ft_top` (every label of `letterCrossFt` misses the top cycle `D_{3n+1}`).
4. `ports_src` and `ports_top` (the opening terminals are the corners, gaps, and long sides, and
   miss the top cycle `D_{3n+1}`).
-/

namespace MinorDecomp

namespace CrossInput

/-! ## Pure `letterSeg` and `letterSlice` seam identities -/

private theorem letterSlice_reverse_eq {l : List ℕ} {a b : ℕ} (hab : a ≤ b) (hb : b ≤ l.length) :
    (letterSlice l a b).reverse = letterSlice l.reverse (l.length - b) (l.length - a) := by
  unfold letterSlice
  apply List.ext_getElem
  · simp; wr_omega
  · intro k hk1 hk2
    simp only [List.length_reverse, List.length_take, List.length_drop] at hk1
    rw [List.getElem_reverse]
    simp only [List.getElem_take, List.getElem_drop, List.getElem_reverse, List.length_take,
      List.length_drop]
    congr 1
    wr_omega

/-- `letterSeg` is invariant under reversing the boundary. -/
private theorem letterSeg_reverse {bank : List ℕ} (hnd : bank.Nodup) {p q : ℕ}
    (hp : p ∈ bank) (hq : q ∈ bank) :
    letterSeg bank.reverse p q = letterSeg bank p q := by
  have hp_lt : bank.idxOf p < bank.length := List.idxOf_lt_length_of_mem hp
  have hq_lt : bank.idxOf q < bank.length := List.idxOf_lt_length_of_mem hq
  have hp_rev : bank.reverse.idxOf p = bank.length - 1 - bank.idxOf p := by
    conv_lhs => rw [← List.getElem_idxOf hp_lt]
    exact letterIdxOf_reverse hnd hp_lt
  have hq_rev : bank.reverse.idxOf q = bank.length - 1 - bank.idxOf q := by
    conv_lhs => rw [← List.getElem_idxOf hq_lt]
    exact letterIdxOf_reverse hnd hq_lt
  rcases lt_trichotomy (bank.idxOf p) (bank.idxOf q) with hlt | heq | hgt
  · rw [letterSeg_of_le (le_of_lt hlt), letterSeg_of_gt (by wr_omega), hp_rev, hq_rev]
    have h2 : bank.length - 1 - bank.idxOf p - (bank.length - 1 - bank.idxOf q) =
        bank.idxOf q - bank.idxOf p := by wr_omega
    have h1 : bank.length - 1 - bank.idxOf q + 1 = bank.length - bank.idxOf q := by wr_omega
    rw [h2, h1]
    have hrev := letterSlice_reverse_eq (l := bank) (le_of_lt hlt) (le_of_lt hq_lt)
    have hsub : bank.length - bank.idxOf p - (bank.length - bank.idxOf q) =
        bank.idxOf q - bank.idxOf p := by wr_omega
    unfold letterSlice at hrev
    rw [hsub] at hrev
    rw [← hrev, List.reverse_reverse]
  · have hpq : p = q := by
      rw [← List.getElem_idxOf hp_lt, ← List.getElem_idxOf hq_lt]; congr 1
    subst hpq
    simp [letterSeg_self]
  · rw [letterSeg_of_gt hgt, letterSeg_of_le (by wr_omega), hp_rev, hq_rev]
    have h2 : bank.length - 1 - bank.idxOf q - (bank.length - 1 - bank.idxOf p) =
        bank.idxOf p - bank.idxOf q := by wr_omega
    have h1 : bank.length - 1 - bank.idxOf p = bank.length - (bank.idxOf p + 1) := by wr_omega
    rw [h2, h1]
    have hrev := letterSlice_reverse_eq (l := bank) (a := bank.idxOf q + 1) (b := bank.idxOf p + 1)
      (by wr_omega) (by wr_omega)
    have hsub1 : bank.length - (bank.idxOf q + 1) - (bank.length - (bank.idxOf p + 1)) =
        bank.idxOf p - bank.idxOf q := by wr_omega
    have hsub2 : bank.idxOf p + 1 - (bank.idxOf q + 1) = bank.idxOf p - bank.idxOf q := by wr_omega
    unfold letterSlice at hrev
    rw [hsub1, hsub2] at hrev
    exact hrev.symm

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
  {mP g1 g2 : ℕ} {P_paths radX₀ radY₀ : Fin mP → Path}
  {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
  (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)
  (ch : su.Chords)

private theorem ft_skeleton_eq_rotate :
    ∃ r,
      [ch.labels.b 0] ++ ch.labels.inO 0 ++ [ch.labels.b 1] ++ ch.labels.inO 1 ++
        [ch.labels.b 2] ++ ch.labels.inO 2 ++ [ch.labels.b 3] ++ ch.labels.inO 3 =
      (letterCrossFt ch.W1 ch.S1 ch.W2 ch.S2
        ([su.x1'] ++ su.inX' ++ [su.xR']) ([su.yR'] ++ su.inY' ++ [su.y1'])).rotate r := by
  have hYb_rev : [su.yR'] ++ su.inY' ++ [su.y1'] = su.Yb.reverse := su.Yb_reverse.symm
  rw [hYb_rev]
  have hmXa : su.wX su.aS ∈ su.Xb := su.mem_Xb_of_inX (su.wX_inX su.aS_inner)
  have hmXb : su.wX su.bS ∈ su.Xb := su.mem_Xb_of_inX (su.wX_inX su.bS_inner)
  have hmYa : su.wY su.aS ∈ su.Yb := su.mem_Yb_of_inY (su.wY_inY su.aS_inner)
  have hmYb : su.wY su.bS ∈ su.Yb := su.mem_Yb_of_inY (su.wY_inY su.bS_inner)
  have hcXa : su.cX su.aS ∈ su.Xb := su.mem_Xb_of_inX (su.cX_inX su.aS_inner)
  have hcXb : su.cX su.bS ∈ su.Xb := su.mem_Xb_of_inX (su.cX_inX su.bS_inner)
  have hcYa : su.cY su.aS ∈ su.Yb := su.mem_Yb_of_inY (su.cY_inY su.aS_inner)
  have hcYb : su.cY su.bS ∈ su.Yb := su.mem_Yb_of_inY (su.cY_inY su.bS_inner)
  -- The four seam identities.
  have hseam0 :
      letterSlice su.Xb su.pcB ch.b0p ++ [su.Xb.getD ch.b0p 0] ++
          (letterSlice su.Xb su.pwB ch.b0p).reverse =
        letterSeg su.Xb ch.S2.endLab ch.W1.endLab ++ [ch.W1.endLab] := by
    rw [S2_endLab su ch, W1_endLab su ch]
    have h := letterSlice_max_seam hcXb hmXb
    simpa only [LetterCrossSetup.Chords.b0p, max_comm, LetterCrossSetup.pcB,
      LetterCrossSetup.pwB] using h
  have hseam1 :
      (letterSlice su.Yb (ch.b1p + 1) (su.qwA + 1)).reverse ++ [su.Yb.getD ch.b1p 0] ++
          letterSlice su.Yb (ch.b1p + 1) (su.qcA + 1) =
        letterSeg su.Yb.reverse ch.W1.startLab ch.S1.endLab ++ [ch.S1.endLab] := by
    rw [W1_startLab su ch, S1_endLab su ch, letterSeg_reverse su.Yb_nodup hmYa hcYa]
    exact letterSlice_min_seam hmYa hcYa
  have hseam2 :
      (letterSlice su.Xb (ch.b2p + 1) (su.pcA + 1)).reverse ++ [su.Xb.getD ch.b2p 0] ++
          letterSlice su.Xb (ch.b2p + 1) (su.pwA + 1) =
        letterSeg su.Xb ch.S1.startLab ch.W2.startLab ++ [ch.W2.startLab] := by
    rw [S1_startLab su ch, W2_startLab su ch]
    have h := letterSlice_min_seam hcXa hmXa
    simpa only [LetterCrossSetup.Chords.b2p, min_comm, LetterCrossSetup.pcA,
      LetterCrossSetup.pwA] using h
  have hseam3 :
      letterSlice su.Yb su.qwB ch.b3p ++ [su.Yb.getD ch.b3p 0] ++
          (letterSlice su.Yb su.qcB ch.b3p).reverse =
        letterSeg su.Yb.reverse ch.W2.endLab ch.S2.startLab ++ [ch.S2.startLab] := by
    rw [W2_endLab su ch, S2_startLab su ch, letterSeg_reverse su.Yb_nodup hmYb hcYb]
    exact letterSlice_max_seam hmYb hcYb
  let A := letterSlice su.Xb su.pcB ch.b0p
  let B := [su.Xb.getD ch.b0p 0] ++ (letterSlice su.Xb su.pwB ch.b0p).reverse ++
    ch.W1.mid.reverse ++ (letterSlice su.Yb (ch.b1p + 1) (su.qwA + 1)).reverse ++
    [su.Yb.getD ch.b1p 0] ++ letterSlice su.Yb (ch.b1p + 1) (su.qcA + 1) ++
    ch.S1.mid.reverse ++ (letterSlice su.Xb (ch.b2p + 1) (su.pcA + 1)).reverse ++
    [su.Xb.getD ch.b2p 0] ++ letterSlice su.Xb (ch.b2p + 1) (su.pwA + 1) ++
    ch.W2.mid ++ letterSlice su.Yb su.qwB ch.b3p ++
    [su.Yb.getD ch.b3p 0] ++ (letterSlice su.Yb su.qcB ch.b3p).reverse ++
    ch.S2.mid
  let M := ch.W1.nds.reverse.dropLast ++ letterSeg su.Yb.reverse ch.W1.startLab ch.S1.endLab ++
    ch.S1.nds.reverse.dropLast ++ letterSeg su.Xb ch.S1.startLab ch.W2.startLab ++
    ch.W2.nds.dropLast ++ letterSeg su.Yb.reverse ch.W2.endLab ch.S2.startLab ++
    ch.S2.nds.dropLast
  let S_end := letterSeg su.Xb ch.S2.endLab ch.W1.endLab
  have hftX :
      [ch.labels.b 0] ++ ch.labels.inO 0 ++ [ch.labels.b 1] ++ ch.labels.inO 1 ++
        [ch.labels.b 2] ++ ch.labels.inO 2 ++ [ch.labels.b 3] ++ ch.labels.inO 3 = B ++ A := by
    simp only [LetterCrossSetup.Chords.labels, letterFin4, LetterCrossSetup.Chords.inO0,
      LetterCrossSetup.Chords.inO1, LetterCrossSetup.Chords.inO2, LetterCrossSetup.Chords.inO3,
      List.reverse_append, List.reverse_reverse, B, A, List.append_assoc]
  have hAB : A ++ B = S_end ++ M := by
    have hjoin :
        ((letterSlice su.Xb su.pcB ch.b0p ++ [su.Xb.getD ch.b0p 0] ++
          (letterSlice su.Xb su.pwB ch.b0p).reverse) ++ ch.W1.mid.reverse) ++
        (((letterSlice su.Yb (ch.b1p + 1) (su.qwA + 1)).reverse ++ [su.Yb.getD ch.b1p 0] ++
          letterSlice su.Yb (ch.b1p + 1) (su.qcA + 1)) ++ ch.S1.mid.reverse) ++
        (((letterSlice su.Xb (ch.b2p + 1) (su.pcA + 1)).reverse ++ [su.Xb.getD ch.b2p 0] ++
          letterSlice su.Xb (ch.b2p + 1) (su.pwA + 1)) ++ ch.W2.mid) ++
        ((letterSlice su.Yb su.qwB ch.b3p ++ [su.Yb.getD ch.b3p 0] ++
          (letterSlice su.Yb su.qcB ch.b3p).reverse) ++ ch.S2.mid) =
        ((letterSeg su.Xb ch.S2.endLab ch.W1.endLab ++ [ch.W1.endLab]) ++ ch.W1.mid.reverse) ++
        ((letterSeg su.Yb.reverse ch.W1.startLab ch.S1.endLab ++ [ch.S1.endLab]) ++ ch.S1.mid.reverse) ++
        ((letterSeg su.Xb ch.S1.startLab ch.W2.startLab ++ [ch.W2.startLab]) ++ ch.W2.mid) ++
        ((letterSeg su.Yb.reverse ch.W2.endLab ch.S2.startLab ++ [ch.S2.startLab]) ++ ch.S2.mid) := by
      rw [hseam0, hseam1, hseam2, hseam3]
    have hlhs : A ++ B =
        ((letterSlice su.Xb su.pcB ch.b0p ++ [su.Xb.getD ch.b0p 0] ++
          (letterSlice su.Xb su.pwB ch.b0p).reverse) ++ ch.W1.mid.reverse) ++
        (((letterSlice su.Yb (ch.b1p + 1) (su.qwA + 1)).reverse ++ [su.Yb.getD ch.b1p 0] ++
          letterSlice su.Yb (ch.b1p + 1) (su.qcA + 1)) ++ ch.S1.mid.reverse) ++
        (((letterSlice su.Xb (ch.b2p + 1) (su.pcA + 1)).reverse ++ [su.Xb.getD ch.b2p 0] ++
          letterSlice su.Xb (ch.b2p + 1) (su.pwA + 1)) ++ ch.W2.mid) ++
        ((letterSlice su.Yb su.qwB ch.b3p ++ [su.Yb.getD ch.b3p 0] ++
          (letterSlice su.Yb su.qcB ch.b3p).reverse) ++ ch.S2.mid) := by
      simp only [A, B, List.append_assoc]
    have hrhs : S_end ++ M =
        ((letterSeg su.Xb ch.S2.endLab ch.W1.endLab ++ [ch.W1.endLab]) ++ ch.W1.mid.reverse) ++
        ((letterSeg su.Yb.reverse ch.W1.startLab ch.S1.endLab ++ [ch.S1.endLab]) ++ ch.S1.mid.reverse) ++
        ((letterSeg su.Xb ch.S1.startLab ch.W2.startLab ++ [ch.W2.startLab]) ++ ch.W2.mid) ++
        ((letterSeg su.Yb.reverse ch.W2.endLab ch.S2.startLab ++ [ch.S2.startLab]) ++ ch.S2.mid) := by
      dsimp only [S_end, M]
      rw [chord_nds_reverse_dropLast ch.W1, chord_nds_reverse_dropLast ch.S1,
        chord_nds_dropLast ch.W2, chord_nds_dropLast ch.S2]
      simp only [List.append_assoc]
    rw [hlhs, hrhs, hjoin]
  have hftC : letterCrossFt ch.W1 ch.S1 ch.W2 ch.S2
      ([su.x1'] ++ su.inX' ++ [su.xR']) su.Yb.reverse = M ++ S_end := by
    simp only [letterCrossFt, M, S_end, LetterCrossSetup.Xb, List.append_assoc]
  refine ⟨M.length + A.length, ?_⟩
  rw [hftX, hftC, ← List.rotate_rotate, List.rotate_append_length_eq, ← hAB,
    List.rotate_append_length_eq]

private theorem unpack_sph_ft (X : ch.PieceRing) (sph : BandSphere S.graph n)
    (hsM : sph.M = X.toChordRing.toRing.fin.A)
    (hsft : HEq sph.fOut X.toChordRing.toRing.ft)
    (hscs : sph.cells = X.toChordRing.cells) :
    (sph.M.faceLabs sph.fOut =
      ([ch.labels.b 0] ++ ch.labels.inO 0 ++ [ch.labels.b 1] ++ ch.labels.inO 1 ++
        [ch.labels.b 2] ++ ch.labels.inO 2 ++ [ch.labels.b 3] ++ ch.labels.inO 3).map some) ∧
    (∀ c ∈ sph.cells, c ∈ (Ma su).cells ∨ c ∈ (Mr su).cells) := by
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
    fin_cases i
    · left
      have hget : (letterKeptCells ch.W1 su.ext.rc.outerCells su.msA.refs)[j]'hj =
          su.ext.rc.outerCells[(letterKeptAt ch.W1 su.ext.rc.outerCells su.msA.refs ⟨j, hj⟩)] :=
        letterKeptCells_getElem ch.W1 su.ext.rc.outerCells su.msA.refs ⟨j, hj⟩
      change (letterKeptCells ch.W1 su.ext.rc.outerCells su.msA.refs)[j]'hj ∈ su.ext.rc.outerCells
      rw [hget]; exact List.getElem_mem _
    · right
      have hget : (letterKeptCells ch.S1 (liftRectCells su.ext.rc su.prep.rect) su.msR.refs)[j]'hj =
          (liftRectCells su.ext.rc su.prep.rect)[(letterKeptAt ch.S1 (liftRectCells su.ext.rc su.prep.rect) su.msR.refs ⟨j, hj⟩)] :=
        letterKeptCells_getElem ch.S1 (liftRectCells su.ext.rc su.prep.rect) su.msR.refs ⟨j, hj⟩
      change (letterKeptCells ch.S1 (liftRectCells su.ext.rc su.prep.rect) su.msR.refs)[j]'hj ∈
        liftRectCells su.ext.rc su.prep.rect
      rw [hget]; exact List.getElem_mem _
    · left
      have hget : (letterKeptCells ch.W2 su.ext.rc.outerCells su.msA.refs)[j]'hj =
          su.ext.rc.outerCells[(letterKeptAt ch.W2 su.ext.rc.outerCells su.msA.refs ⟨j, hj⟩)] :=
        letterKeptCells_getElem ch.W2 su.ext.rc.outerCells su.msA.refs ⟨j, hj⟩
      change (letterKeptCells ch.W2 su.ext.rc.outerCells su.msA.refs)[j]'hj ∈ su.ext.rc.outerCells
      rw [hget]; exact List.getElem_mem _
    · right
      have hget : (letterKeptCells ch.S2 (liftRectCells su.ext.rc su.prep.rect) su.msR.refs)[j]'hj =
          (liftRectCells su.ext.rc su.prep.rect)[(letterKeptAt ch.S2 (liftRectCells su.ext.rc su.prep.rect) su.msR.refs ⟨j, hj⟩)] :=
        letterKeptCells_getElem ch.S2 (liftRectCells su.ext.rc su.prep.rect) su.msR.refs ⟨j, hj⟩
      change (letterKeptCells ch.S2 (liftRectCells su.ext.rc su.prep.rect) su.msR.refs)[j]'hj ∈
        liftRectCells su.ext.rc su.prep.rect
      rw [hget]; exact List.getElem_mem _

public section

/-- The outside face of `sph` reads a rotation of `letterCrossFt`. -/
theorem ft_labs (X : ch.PieceRing) (sph : BandSphere S.graph n)
    (hsM : sph.M = X.toChordRing.toRing.fin.A)
    (hsft : HEq sph.fOut X.toChordRing.toRing.ft)
    (hscs : sph.cells = X.toChordRing.cells) :
    ∃ r,
      sph.M.faceLabs sph.fOut =
        ((letterCrossFt ch.W1 ch.S1 ch.W2 ch.S2
          ([su.x1'] ++ su.inX' ++ [su.xR']) ([su.yR'] ++ su.inY' ++ [su.y1'])).rotate r).map
            some ∨
      sph.M.faceLabs sph.fOut =
        ((letterCrossFt ch.W1 ch.S1 ch.W2 ch.S2
          ([su.x1'] ++ su.inX' ++ [su.xR']) ([su.yR'] ++ su.inY' ++ [su.y1'])).rotate r).reverse.map
            some := by
  obtain ⟨r, hr⟩ := ft_skeleton_eq_rotate su ch
  refine ⟨r, Or.inl ?_⟩
  rw [(unpack_sph_ft su ch X sph hsM hsft hscs).1, hr]

/-- Any vertex of `sph` (node or cell vertex) that belongs to `su.Vout` is an opening terminal. -/
theorem Vout_sph (X : ch.PieceRing) (sph : BandSphere S.graph n)
    (hsM : sph.M = X.toChordRing.toRing.fin.A)
    (hsft : HEq sph.fOut X.toChordRing.toRing.ft)
    (hscs : sph.cells = X.toChordRing.cells)
    (hports : sph.ports = su.openPorts) :
    ∀ v ∈ su.Vout, (sph.M.IsNode v ∨ ∃ c ∈ sph.cells, v ∈ c.verts) → v ∈ sph.ports := by
  intro v hv hsph
  rw [hports]
  have hsrc : su.InA v ∨ su.InR v := by
    rcases hsph with hnode | ⟨c, hc, hvc⟩
    · rcases (CrossRays.sph_isNode_iff X sph hsM hsft hscs v).mp hnode with h | h | h | h
      · exact Or.inl (Or.inl (ch.W1.node_of_piece h))
      · exact Or.inr (Or.inl (ch.S1.node_of_piece h))
      · exact Or.inl (Or.inl (ch.W2.node_of_piece h))
      · exact Or.inr (Or.inl (ch.S2.node_of_piece h))
    · rcases (unpack_sph_ft su ch X sph hsM hsft hscs).2 c hc with hA | hR'
      · exact Or.inl (Or.inr ⟨c, hA, hvc⟩)
      · exact Or.inr (Or.inr ⟨c, hR', hvc⟩)
  rcases hv.2.2 with ⟨hnotA, hnotR⟩ | hport
  · rcases hsrc with hA | hR'
    · exact absurd hA hnotA
    · exact absurd hR' hnotR
  · exact hport

/-! ## Avoidance of the top cycle `D_{3n+1}` -/

/-- A vertex on `Ω_g` lying on the `top` cycle `D_{3n+1}` lies on the prefix of path `kA_top` or
`kB_top` up to its restriction point. -/
private theorem top_Ω_on_rail {v : ℕ}
    (hvD : v ∈ (su.cyc.D ⟨3 * n + 1, by wr_omega⟩).verts) (hvΩ : v ∈ su.ext.rc.Ω_g) :
    let top : Fin (3 * n + 3) := ⟨3 * n + 1, by wr_omega⟩
    let kA := letterRailA hn top
    let kB := letterRailB hn top
    (v ∈ ((su.radX kA).subpath 0 (su.ext.bX0 (su.ext.sel kA))).verts ∨
     v ∈ ((su.radY kA).subpath 0 (su.ext.bY0 (su.ext.sel kA))).verts) ∨
    (v ∈ ((su.radX kB).subpath 0 (su.ext.bX0 (su.ext.sel kB))).verts ∨
     v ∈ ((su.radY kB).subpath 0 (su.ext.bY0 (su.ext.sel kB))).verts) := by
  intro top kA kB
  have hmid_Ω : ∀ k : Fin (8 * n),
      v ∈ (letterMid (su.radX k) (su.cyc.ax top k) (su.ext.bX0 (su.ext.sel k))
        (su.ext.rc.emb.pushPath (su.ext.st.rails k)) (su.radY k) (su.cyc.ay top k)
        (su.ext.bY0 (su.ext.sel k))).verts →
      v ∈ ((su.radX k).subpath 0 (su.ext.bX0 (su.ext.sel k))).verts ∨
      v ∈ ((su.radY k).subpath 0 (su.ext.bY0 (su.ext.sel k))).verts := by
    intro k hvm
    rcases (su.cyc.hmid_verts top k v).mp hvm with hX | hR' | hY
    · left
      obtain ⟨q, -, hq2, hq_lt, rfl⟩ :=
        (Path.mem_subpath_verts_iff (le_of_lt (su.cyc.hax top k))
          (Nat.lt_of_succ_lt (su.ext.hbX0 _)) _).mp hX
      exact (Path.mem_subpath_verts_iff (Nat.zero_le _)
        (Nat.lt_of_succ_lt (su.ext.hbX0 _)) _).mpr ⟨q, Nat.zero_le _, hq2, hq_lt, rfl⟩
    · by_cases hx : v = su.cX k
      · left; exact hx ▸ su.cX_mem_pre k
      · by_cases hy : v = su.cY k
        · right; exact hy ▸ su.cY_mem_pre k
        · exact ((su.rail_inner hR' hx hy).2 hvΩ).elim
    · right
      obtain ⟨q, -, hq2, hq_lt, rfl⟩ :=
        (Path.mem_subpath_verts_iff (le_of_lt (su.cyc.hay top k))
          (Nat.lt_of_succ_lt (su.ext.hbY0 _)) _).mp hY
      exact (Path.mem_subpath_verts_iff (Nat.zero_le _)
        (Nat.lt_of_succ_lt (su.ext.hbY0 _)) _).mpr ⟨q, Nat.zero_le _, hq2, hq_lt, rfl⟩
  have hCg : v ∈ (C su.gR).verts := su.pre_C hvΩ
  have hring_ne : su.gR ≠ ⟨su.gR.1 + 1 + top.1, by
      have := bandStep_g_room hn hc_room; dsimp [LetterCrossSetup.gR, top]; wr_omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp [LetterCrossSetup.gR, top] at this; wr_omega
  rcases (su.cyc.hD_verts top v).mp hvD with hA | hG | hB | hW
  · exact Or.inl (hmid_Ω kA hA)
  · exact (Set.disjoint_left.mp (hN.disjoint _ _ hring_ne) hCg
      ((su.cyc.harcG top).2.2.2.2.1 v hG)).elim
  · exact Or.inr (hmid_Ω kB hB)
  · exact (Set.disjoint_left.mp (hN.disjoint _ _ hring_ne) hCg
      ((su.cyc.harcW top).2.2.2.2.1 v hW)).elim

/-- Every label of `letterCrossFt` misses the top cycle `D_{3n+1}`. -/
theorem ft_top (sph : BandSphere S.graph n)
    (hD : ∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩) :
    ∀ v ∈ letterCrossFt ch.W1 ch.S1 ch.W2 ch.S2
        ([su.x1'] ++ su.inX' ++ [su.xR']) ([su.yR'] ++ su.inY' ++ [su.y1']),
      v ∉ (sph.D (BandSphere.top n)).verts := by
  intro v hv hvD
  rw [hD (BandSphere.top n)] at hvD
  let top : Fin (3 * n + 3) := ⟨3 * n + 1, by wr_omega⟩
  change v ∈ (su.cyc.D top).verts at hvD
  have htop_ne : top ≠ letterEx n := by
    intro h; have := congrArg Fin.val h; dsimp [top, letterEx] at this; wr_omega
  have hD_disj : v ∉ (su.cyc.D (letterEx n)).verts := fun hEx =>
    Set.disjoint_left.mp (su.cyc.hD_disj top (letterEx n) htop_ne) hvD hEx
  have hYb_rev : [su.yR'] ++ su.inY' ++ [su.y1'] = su.Yb.reverse := su.Yb_reverse.symm
  rw [hYb_rev] at hv
  -- Helper: vertices of the 4 chords lie on `D (letterEx n)`.
  have hW1_sub : ∀ u ∈ ch.W1.nds, u ∈ (su.cyc.D (letterEx n)).verts := fun u hu => by
    have hp := ((ch.W1_nds u).mp hu).1
    rcases (su.pathW1_props.2.2.2.2.1 u).mp hp with hY | hG | hX
    · refine (su.cyc.hD_verts (letterEx n) u).mpr (Or.inl ?_)
      rw [su.cyc.hmid_verts]
      right; right
      obtain ⟨q, hq1, hq2, hq_lt, rfl⟩ :=
        (Path.mem_subpath_verts_iff (le_of_lt (su.ay_lt_fY (letterEx n) su.aS))
          (su.fY_lt su.aS) _).mp hY
      exact (Path.mem_subpath_verts_iff (le_of_lt (su.cyc.hay (letterEx n) su.aS))
        (Nat.lt_of_succ_lt (su.ext.hbY0 _)) _).mpr
        ⟨q, hq1, le_trans hq2 (su.fY_le su.aS), hq_lt, rfl⟩
    · exact (su.cyc.hD_verts (letterEx n) u).mpr (Or.inr (Or.inl hG))
    · refine (su.cyc.hD_verts (letterEx n) u).mpr (Or.inr (Or.inr (Or.inl ?_)))
      rw [su.cyc.hmid_verts]
      left
      obtain ⟨q, hq1, hq2, hq_lt, rfl⟩ :=
        (Path.mem_subpath_verts_iff (le_of_lt (su.ax_lt_fX (letterEx n) su.bS))
          (su.fX_lt su.bS) _).mp hX
      exact (Path.mem_subpath_verts_iff (le_of_lt (su.cyc.hax (letterEx n) su.bS))
        (Nat.lt_of_succ_lt (su.ext.hbX0 _)) _).mpr
        ⟨q, hq1, le_trans hq2 (su.fX_le su.bS), hq_lt, rfl⟩
  have hW2_sub : ∀ u ∈ ch.W2.nds, u ∈ (su.cyc.D (letterEx n)).verts := fun u hu => by
    have hp := ((ch.W2_nds u).mp hu).1
    rcases (su.pathW2_props.2.2.2.2.1 u).mp hp with hX | hW | hY
    · refine (su.cyc.hD_verts (letterEx n) u).mpr (Or.inl ?_)
      rw [su.cyc.hmid_verts]
      left
      obtain ⟨q, hq1, hq2, hq_lt, rfl⟩ :=
        (Path.mem_subpath_verts_iff (le_of_lt (su.ax_lt_fX (letterEx n) su.aS))
          (su.fX_lt su.aS) _).mp hX
      exact (Path.mem_subpath_verts_iff (le_of_lt (su.cyc.hax (letterEx n) su.aS))
        (Nat.lt_of_succ_lt (su.ext.hbX0 _)) _).mpr
        ⟨q, hq1, le_trans hq2 (su.fX_le su.aS), hq_lt, rfl⟩
    · exact (su.cyc.hD_verts (letterEx n) u).mpr (Or.inr (Or.inr (Or.inr hW)))
    · refine (su.cyc.hD_verts (letterEx n) u).mpr (Or.inr (Or.inr (Or.inl ?_)))
      rw [su.cyc.hmid_verts]
      right; right
      obtain ⟨q, hq1, hq2, hq_lt, rfl⟩ :=
        (Path.mem_subpath_verts_iff (le_of_lt (su.ay_lt_fY (letterEx n) su.bS))
          (su.fY_lt su.bS) _).mp hY
      exact (Path.mem_subpath_verts_iff (le_of_lt (su.cyc.hay (letterEx n) su.bS))
        (Nat.lt_of_succ_lt (su.ext.hbY0 _)) _).mpr
        ⟨q, hq1, le_trans hq2 (su.fY_le su.bS), hq_lt, rfl⟩
  have hS1_sub : ∀ u ∈ ch.S1.nds, u ∈ (su.cyc.D (letterEx n)).verts := fun u hu => by
    refine (su.cyc.hD_verts (letterEx n) u).mpr (Or.inl ?_)
    rw [su.cyc.hmid_verts]
    exact Or.inr (Or.inl ((ch.S1_nds u).mp hu).1)
  have hS2_sub : ∀ u ∈ ch.S2.nds, u ∈ (su.cyc.D (letterEx n)).verts := fun u hu => by
    refine (su.cyc.hD_verts (letterEx n) u).mpr (Or.inr (Or.inr (Or.inl ?_)))
    rw [su.cyc.hmid_verts]
    have hp : u ∈ (su.ext.rc.emb.pushPath (su.ext.st.rails su.bS)).verts := by
      simpa [LetterCrossSetup.pathS2, Path.reverse] using ((ch.S2_nds u).mp hu).1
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
  -- Helper: any `v ∈ Xb` on `D top` has index `< min pwA pcA` or `> max pwB pcB`.
  have hX_out : v ∈ su.Xb →
      su.Xb.idxOf v < min su.pwA su.pcA ∨ max su.pwB su.pcB < su.Xb.idxOf v := by
    intro hvX
    have hvΩ : v ∈ su.ext.rc.Ω_g := su.mem_Ωc.mp (by rw [su.Ωc_eq]; simp [hvX])
    have hnd := su.Ωc_nodup
    rw [su.Ωc_eq] at hnd
    have hXY_disj : v ∉ su.Yb := fun hvY => by
      have hnd2 : ((su.Xb ++ su.prep.inG1) ++ (su.Yb ++ su.prep.inG2)).Nodup := by
        simpa only [List.append_assoc] using hnd
      exact (List.nodup_append.mp hnd2).2.2 v (List.mem_append_left _ hvX) v
        (List.mem_append_left _ hvY) rfl
    rcases top_Ω_on_rail su hvD hvΩ with (hX | hY) | (hX | hY)
    · left
      have h1 := su.X_order hkA_in.1 hkA_lt su.aS_inner.2 hX hvΩ (su.wX_mem_pre su.aS) (su.wX_Ω su.aS)
      have h2 := su.X_order hkA_in.1 hkA_lt su.aS_inner.2 hX hvΩ (su.cX_mem_pre su.aS) (su.cX_Ω su.aS)
      exact lt_min h1 h2
    · exact (hXY_disj (su.mem_Yb_of_inY (su.mem_inY hkA_in.1 hkA_in.2 hY hvΩ))).elim
    · right
      have h1 := su.X_order su.bS_inner.1 hlt_kB hkB_in.2 (su.wX_mem_pre su.bS) (su.wX_Ω su.bS) hX hvΩ
      have h2 := su.X_order su.bS_inner.1 hlt_kB hkB_in.2 (su.cX_mem_pre su.bS) (su.cX_Ω su.bS) hX hvΩ
      exact max_lt h1 h2
    · exact (hXY_disj (su.mem_Yb_of_inY (su.mem_inY hkB_in.1 hkB_in.2 hY hvΩ))).elim
  have hY_out : v ∈ su.Yb →
      su.Yb.idxOf v < min su.qwA su.qcA ∨ max su.qwB su.qcB < su.Yb.idxOf v := by
    intro hvY
    have hvΩ : v ∈ su.ext.rc.Ω_g := su.mem_Ωc.mp (by rw [su.Ωc_eq]; simp [hvY])
    have hnd := su.Ωc_nodup
    rw [su.Ωc_eq] at hnd
    have hXY_disj : v ∉ su.Xb := fun hvX => by
      have hnd2 : ((su.Xb ++ su.prep.inG1) ++ (su.Yb ++ su.prep.inG2)).Nodup := by
        simpa only [List.append_assoc] using hnd
      exact (List.nodup_append.mp hnd2).2.2 v (List.mem_append_left _ hvX) v
        (List.mem_append_left _ hvY) rfl
    rcases top_Ω_on_rail su hvD hvΩ with (hX | hY) | (hX | hY)
    · exact (hXY_disj (su.mem_Xb_of_inX (su.mem_inX hkA_in.1 hkA_in.2 hX hvΩ))).elim
    · left
      have h1 := su.Y_order hkA_in.1 hkA_lt su.aS_inner.2 hY hvΩ (su.wY_mem_pre su.aS) (su.wY_Ω su.aS)
      have h2 := su.Y_order hkA_in.1 hkA_lt su.aS_inner.2 hY hvΩ (su.cY_mem_pre su.aS) (su.cY_Ω su.aS)
      exact lt_min h1 h2
    · exact (hXY_disj (su.mem_Xb_of_inX (su.mem_inX hkB_in.1 hkB_in.2 hX hvΩ))).elim
    · right
      have h1 := su.Y_order su.bS_inner.1 hlt_kB hkB_in.2 (su.wY_mem_pre su.bS) (su.wY_Ω su.bS) hY hvΩ
      have h2 := su.Y_order su.bS_inner.1 hlt_kB hkB_in.2 (su.cY_mem_pre su.bS) (su.cY_Ω su.bS) hY hvΩ
      exact max_lt h1 h2
  have ho := su.ends_order
  unfold letterCrossFt at hv
  simp only [List.mem_append] at hv
  rcases hv with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8
  · exact hD_disj (hW1_sub v (List.mem_reverse.mp ((List.dropLast_sublist _).subset h1)))
  · rw [W1_startLab su ch, S1_endLab su ch,
      letterSeg_reverse su.Yb_nodup (su.mem_Yb_of_inY (su.wY_inY su.aS_inner))
        (su.mem_Yb_of_inY (su.cY_inY su.aS_inner))] at h2
    obtain ⟨hvY, hlo, hhi⟩ := mem_letterSeg_idx_bounds su.Yb_nodup
      (su.mem_Yb_of_inY (su.wY_inY su.aS_inner)) (su.mem_Yb_of_inY (su.cY_inY su.aS_inner)) h2
    rcases hY_out hvY with h | h <;>
      dsimp only [LetterCrossSetup.qwA, LetterCrossSetup.qcA, LetterCrossSetup.qwB,
        LetterCrossSetup.qcB] at ho h <;> wr_omega
  · exact hD_disj (hS1_sub v (List.mem_reverse.mp ((List.dropLast_sublist _).subset h3)))
  · rw [S1_startLab su ch, W2_startLab su ch] at h4
    obtain ⟨hvX, hlo, hhi⟩ := mem_letterSeg_idx_bounds su.Xb_nodup
      (su.mem_Xb_of_inX (su.cX_inX su.aS_inner)) (su.mem_Xb_of_inX (su.wX_inX su.aS_inner)) h4
    rcases hX_out hvX with h | h <;>
      dsimp only [LetterCrossSetup.pwA, LetterCrossSetup.pcA, LetterCrossSetup.pwB,
        LetterCrossSetup.pcB] at ho h <;> wr_omega
  · exact hD_disj (hW2_sub v ((List.dropLast_sublist _).subset h5))
  · rw [W2_endLab su ch, S2_startLab su ch,
      letterSeg_reverse su.Yb_nodup (su.mem_Yb_of_inY (su.wY_inY su.bS_inner))
        (su.mem_Yb_of_inY (su.cY_inY su.bS_inner))] at h6
    obtain ⟨hvY, hlo, hhi⟩ := mem_letterSeg_idx_bounds su.Yb_nodup
      (su.mem_Yb_of_inY (su.wY_inY su.bS_inner)) (su.mem_Yb_of_inY (su.cY_inY su.bS_inner)) h6
    rcases hY_out hvY with h | h <;>
      dsimp only [LetterCrossSetup.qwA, LetterCrossSetup.qcA, LetterCrossSetup.qwB,
        LetterCrossSetup.qcB] at ho h <;> wr_omega
  · exact hD_disj (hS2_sub v ((List.dropLast_sublist _).subset h7))
  · rw [S2_endLab su ch, W1_endLab su ch] at h8
    obtain ⟨hvX, hlo, hhi⟩ := mem_letterSeg_idx_bounds su.Xb_nodup
      (su.mem_Xb_of_inX (su.cX_inX su.bS_inner)) (su.mem_Xb_of_inX (su.wX_inX su.bS_inner)) h8
    rcases hX_out hvX with h | h <;>
      dsimp only [LetterCrossSetup.pwA, LetterCrossSetup.pcA, LetterCrossSetup.pwB,
        LetterCrossSetup.pcB] at ho h <;> wr_omega

/-- Every opening terminal lies among the corners, gaps, and long sides. -/
theorem ports_src (sph : BandSphere S.graph n) (hports : sph.ports = su.openPorts) :
    ∀ v ∈ sph.ports,
      v ∈ [su.x1', su.xR', su.y1', su.yR'] ++ su.prep.inG1 ++ su.prep.inG2 ++ su.Rs ++ su.Ls := by
  intro v hv
  rw [hports] at hv
  simp only [LetterCrossSetup.openPorts, List.mem_append, List.mem_cons, List.mem_nil_iff,
    or_false, List.mem_reverse] at hv ⊢
  tauto

private theorem mem_tail_of_ne_first {P : Path} {v : ℕ} (hv : v ∈ P.verts) (hne : v ≠ P.first) :
    v ∈ P.verts.tail := by
  cases hvs : P.verts with
  | nil => rw [hvs] at hv; simp at hv
  | cons a tl =>
    rw [hvs] at hv
    rcases List.mem_cons.mp hv with rfl | htl
    · exact (hne (by simp [Path.first, hvs])).elim
    · simpa using htl

/-- Every inner vertex of a path `k`, pushed to `S`, lies on the full path `P_paths (sel k)`. -/
private theorem rail_inner_mem_full (k : Fin (8 * n)) {u : ℕ}
    (hu : u ∈ (su.ext.st.rails k).inner) :
    su.ext.rc.emb.vEmb u ∈ (P_paths (su.ext.sel k)).verts := by
  have hP := su.ext.hst_paths k
  have huM := (Path.mem_inner_iff hP.2.1 hP.1 u).mp hu
  have hpush_tail : su.ext.rc.emb.vEmb u ∈ (su.ext.rc.emb.pushPath (su.ext.st.rails k)).verts.tail := by
    change su.ext.rc.emb.vEmb u ∈ ((su.ext.st.rails k).verts.map su.ext.rc.emb.vEmb).tail
    rw [← List.map_tail]
    exact List.mem_map_of_mem (mem_tail_of_ne_first huM.1 huM.2.1)
  exact (su.prep.hfull_verts k _).mp (by
    unfold Path.append; simp only [List.mem_append]; exact Or.inl (Or.inr hpush_tail))

/-- Every vertex on `su.Rs` lies on the full path of path `8n - 2`, and every vertex on `su.Ls`
lies on the full path of path `1`. -/
theorem side_mem_full {v : ℕ} :
    (v ∈ su.Rs → v ∈ (P_paths (su.ext.sel ⟨8 * n - 2, by wr_omega⟩)).verts) ∧
    (v ∈ su.Ls → v ∈ (P_paths (su.ext.sel ⟨1, by wr_omega⟩)).verts) := by
  constructor
  · intro hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact rail_inner_mem_full su ⟨8 * n - 2, by wr_omega⟩ (su.prep.rect.hR_sub u hu)
  · intro hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact rail_inner_mem_full su ⟨1, by wr_omega⟩ (su.prep.rect.hL_sub u hu)

/-- An opening terminal that lies on `Ω_g` is not in the interior of either boundary. -/
theorem openPort_not_inXY {v : ℕ} (hv : v ∈ su.openPorts) (hvΩ : v ∈ su.ext.rc.Ω_g) :
    v ∉ su.inX' ∧ v ∉ su.inY' := by
  have hnd := su.Ωc_nodup
  rw [su.Ωc_eq] at hnd
  have hnd' : ([su.x1'] ++ su.inX' ++ [su.xR'] ++ su.prep.inG1 ++
      [su.y1'] ++ su.inY'.reverse ++ [su.yR'] ++ su.prep.inG2).Nodup := by
    simpa only [LetterCrossSetup.Xb, LetterCrossSetup.Yb, List.map_reverse,
      List.append_assoc] using hnd
  have hnot_side : v ∉ su.Rs ∧ v ∉ su.Ls :=
    ⟨fun h => su.sides_not_Ω (Or.inl h) hvΩ, fun h => su.sides_not_Ω (Or.inr h) hvΩ⟩
  simp only [LetterCrossSetup.openPorts, List.mem_append, List.mem_singleton,
    List.mem_reverse] at hv
  have hcase : v = su.xR' ∨ v ∈ su.prep.inG1 ∨ v = su.y1' ∨ v = su.x1' ∨
      v ∈ su.prep.inG2 ∨ v = su.yR' := by
    tauto
  have hcnt := List.nodup_iff_count_le_one.mp hnd' v
  simp only [List.count_append, List.count_reverse, List.count_singleton] at hcnt
  constructor
  · intro hinX
    have hpos : 0 < su.inX'.count v := List.count_pos_iff.mpr hinX
    rcases hcase with rfl | h | rfl | rfl | h | rfl
    · simp at hcnt; wr_omega
    · have := List.count_pos_iff.mpr h; wr_omega
    · simp at hcnt; wr_omega
    · simp at hcnt; wr_omega
    · have := List.count_pos_iff.mpr h; wr_omega
    · simp at hcnt; wr_omega
  · intro hinY
    have hpos : 0 < su.inY'.count v := List.count_pos_iff.mpr hinY
    rcases hcase with rfl | h | rfl | rfl | h | rfl
    · simp at hcnt; wr_omega
    · have := List.count_pos_iff.mpr h; wr_omega
    · simp at hcnt; wr_omega
    · simp at hcnt; wr_omega
    · have := List.count_pos_iff.mpr h; wr_omega
    · simp at hcnt; wr_omega

/-- Every opening terminal misses the top cycle `D_{3n+1}`. -/
theorem ports_top (sph : BandSphere S.graph n)
    (hD : ∀ i : Fin (3 * n + 2), sph.D i = su.cyc.D ⟨i.1, by wr_omega⟩)
    (hports : sph.ports = su.openPorts) :
    ∀ v ∈ sph.ports, v ∉ (sph.D (BandSphere.top n)).verts := by
  intro v hv hvD
  rw [hports] at hv
  rw [hD (BandSphere.top n)] at hvD
  let top : Fin (3 * n + 3) := ⟨3 * n + 1, by wr_omega⟩
  change v ∈ (su.cyc.D top).verts at hvD
  let kA := letterRailA hn top
  let kB := letterRailB hn top
  have hkA_in : 2 ≤ kA.1 ∧ kA.1 ≤ 8 * n - 3 := by dsimp [kA, letterRailA, top]; wr_omega
  have hkB_in : 2 ≤ kB.1 ∧ kB.1 ≤ 8 * n - 3 := by dsimp [kB, letterRailB, top]; wr_omega
  by_cases hvΩ : v ∈ su.ext.rc.Ω_g
  · have hnotXY := openPort_not_inXY su hv hvΩ
    rcases top_Ω_on_rail su hvD hvΩ with (hX | hY) | (hX | hY)
    · exact hnotXY.1 (su.mem_inX hkA_in.1 hkA_in.2 hX hvΩ)
    · exact hnotXY.2 (su.mem_inY hkA_in.1 hkA_in.2 hY hvΩ)
    · exact hnotXY.1 (su.mem_inX hkB_in.1 hkB_in.2 hX hvΩ)
    · exact hnotXY.2 (su.mem_inY hkB_in.1 hkB_in.2 hY hvΩ)
  · -- `v ∈ su.openPorts` and `v ∉ Ω_g`, so `v ∈ su.Rs ∨ v ∈ su.Ls`.
    have hside : v ∈ su.Rs ∨ v ∈ su.Ls := by
      simp only [LetterCrossSetup.openPorts, List.mem_append, List.mem_singleton,
        List.mem_reverse] at hv
      have hΩ : ∀ u ∈ su.Ωc, u ∈ su.ext.rc.Ω_g := fun _ h => su.mem_Ωc.mp h
      rw [su.Ωc_eq] at hΩ
      have hx1 : su.x1' ∈ su.ext.rc.Ω_g := hΩ _ (by simp [LetterCrossSetup.Xb])
      have hxR : su.xR' ∈ su.ext.rc.Ω_g := hΩ _ (by simp [LetterCrossSetup.Xb])
      have hy1 : su.y1' ∈ su.ext.rc.Ω_g := hΩ _ (by simp [LetterCrossSetup.Yb])
      have hyR : su.yR' ∈ su.ext.rc.Ω_g := hΩ _ (by simp [LetterCrossSetup.Yb])
      have hG1 : ∀ u ∈ su.prep.inG1, u ∈ su.ext.rc.Ω_g := fun u hu => hΩ u (by simp [hu])
      have hG2 : ∀ u ∈ su.prep.inG2, u ∈ su.ext.rc.Ω_g := fun u hu => hΩ u (by simp [hu])
      rcases hv with ((((((rfl | h) | rfl) | h) | rfl) | h) | rfl) | h
      · exact (hvΩ hxR).elim
      · exact (hvΩ (hG1 v h)).elim
      · exact (hvΩ hy1).elim
      · exact Or.inr h
      · exact (hvΩ hx1).elim
      · exact (hvΩ (hG2 v h)).elim
      · exact (hvΩ hyR).elim
      · exact Or.inl h
    have hvI : v ∈ (T.innerSubgraph arcChoice su.ext.rc.Γ_g).verts := (su.side_in hside).inner
    -- Helper: vertices of an arc of `D top` lie in `outerSubgraph(Γ_g)`, hence cannot be `v`.
    have harc_out_v : ∀ {Q : Path},
        Q.IsPathIn S.graph {u | u < S.graph.n} {e | e < S.graph.m} → 2 ≤ Q.verts.length →
        (∀ e ∈ Q.edges, e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges) →
        v ∉ Q.verts := by
      intro Q hQ hlen hQ_out hvQ
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvQ
      have hO_sub := (part_g su).2.1
      have hlen_e : Q.edges.length + 1 = Q.verts.length := hQ.2.2.1
      have hvO : Q.verts[j]'hj ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts := by
        by_cases hj0 : j < Q.edges.length
        · have heO := hQ_out _ (List.getElem_mem hj0)
          obtain ⟨h, -, hjoin⟩ := hQ.2.2.2.2 ⟨j, hj0⟩
          have he_sub := hO_sub.2 _ heO
          rw [List.getD_eq_getElem _ _ hj] at hjoin
          rcases hjoin with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact h1 ▸ he_sub.2.1
          · exact h2 ▸ he_sub.2.2
        · have hpred : j - 1 < Q.edges.length := by wr_omega
          have heO := hQ_out _ (List.getElem_mem hpred)
          obtain ⟨h, -, hjoin⟩ := hQ.2.2.2.2 ⟨j - 1, hpred⟩
          have he_sub := hO_sub.2 _ heO
          have hjeq : j - 1 + 1 = j := by wr_omega
          rw [hjeq, List.getD_eq_getElem _ _ hj] at hjoin
          rcases hjoin with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2 ▸ he_sub.2.2
          · exact h1 ▸ he_sub.2.1
      exact hvΩ (su.inOut hvI hvO)
    -- Helper: `v` cannot lie on any full path `k` with `2 ≤ k ≤ 8n - 3`.
    have hmid_miss : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
        v ∉ (letterMid (su.radX k) (su.cyc.ax top k) (su.ext.bX0 (su.ext.sel k))
          (su.ext.rc.emb.pushPath (su.ext.st.rails k)) (su.radY k) (su.cyc.ay top k)
          (su.ext.bY0 (su.ext.sel k))).verts := by
      intro k hk1 hk2 hvm
      have hfull : v ∈ (P_paths (su.ext.sel k)).verts := by
        refine (su.prep.hfull_verts k v).mp ?_
        rcases (su.cyc.hmid_verts top k v).mp hvm with hX | hR' | hY
        · obtain ⟨q, -, hq2, hq_lt, rfl⟩ :=
            (Path.mem_subpath_verts_iff (le_of_lt (su.cyc.hax top k))
              (Nat.lt_of_succ_lt (su.ext.hbX0 _)) _).mp hX
          have hpre : (su.radX k).verts[q]'hq_lt ∈
              ((su.radX k).subpath 0 (su.ext.bX0 (su.ext.sel k))).verts :=
            (Path.mem_subpath_verts_iff (Nat.zero_le _)
              (Nat.lt_of_succ_lt (su.ext.hbX0 _)) _).mpr ⟨q, Nat.zero_le _, hq2, hq_lt, rfl⟩
          unfold Path.append; simp only [List.mem_append]; exact Or.inl (Or.inl hpre)
        · by_cases hx : v = su.cX k
          · unfold Path.append; simp only [List.mem_append]
            exact Or.inl (Or.inl (hx ▸ su.cX_mem_pre k))
          · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hR'
            have hu_ne : u ≠ (su.ext.st.rails k).first := fun he => hx (by rw [su.cX_rail, he])
            have hpush_tail : su.ext.rc.emb.vEmb u ∈
                (su.ext.rc.emb.pushPath (su.ext.st.rails k)).verts.tail := by
              change su.ext.rc.emb.vEmb u ∈ ((su.ext.st.rails k).verts.map su.ext.rc.emb.vEmb).tail
              rw [← List.map_tail]
              exact List.mem_map_of_mem (mem_tail_of_ne_first hu hu_ne)
            unfold Path.append; simp only [List.mem_append]; exact Or.inl (Or.inr hpush_tail)
        · obtain ⟨q, -, hq2, hq_lt, rfl⟩ :=
            (Path.mem_subpath_verts_iff (le_of_lt (su.cyc.hay top k))
              (Nat.lt_of_succ_lt (su.ext.hbY0 _)) _).mp hY
          have hpre : (su.radY k).verts[q]'hq_lt ∈
              ((su.radY k).subpath 0 (su.ext.bY0 (su.ext.sel k))).verts :=
            (Path.mem_subpath_verts_iff (Nat.zero_le _)
              (Nat.lt_of_succ_lt (su.ext.hbY0 _)) _).mpr ⟨q, Nat.zero_le _, hq2, hq_lt, rfl⟩
          by_cases hy : (su.radY k).verts[q]'hq_lt = su.cY k
          · by_cases hx : su.cY k = su.cX k
            · unfold Path.append; simp only [List.mem_append]
              exact Or.inl (Or.inl (hy ▸ hx ▸ su.cX_mem_pre k))
            · have hu_ne : (su.ext.st.rails k).last ≠ (su.ext.st.rails k).first :=
                fun he => hx (by rw [su.cY_rail, su.cX_rail, he])
              have hpush_tail : su.cY k ∈
                  (su.ext.rc.emb.pushPath (su.ext.st.rails k)).verts.tail := by
                rw [su.cY_rail]
                change su.ext.rc.emb.vEmb _ ∈ ((su.ext.st.rails k).verts.map su.ext.rc.emb.vEmb).tail
                rw [← List.map_tail]
                exact List.mem_map_of_mem
                  (mem_tail_of_ne_first (letterPath_last_mem (su.ext.hst_paths k).1) hu_ne)
              unfold Path.append; simp only [List.mem_append]
              exact Or.inl (Or.inr (hy ▸ hpush_tail))
          · have hmem_rev : (su.radY k).verts[q]'hq_lt ∈
                (((su.radY k).subpath 0 (su.ext.bY0 (su.ext.sel k))).reverse).verts := by
              simpa [Path.reverse] using hpre
            have hfirst_rev : (((su.radY k).subpath 0 (su.ext.bY0 (su.ext.sel k))).reverse).first =
                su.cY k := by
              have hne : ((su.radY k).subpath 0 (su.ext.bY0 (su.ext.sel k))).verts ≠ [] := by
                intro he; have := su.cY_mem_pre k; rw [he] at this; simp at this
              rw [Path.reverse_first hne]
              dsimp only [LetterCrossSetup.radY, LetterCrossSetup.cY]
              exact Path.subpath_last (Nat.zero_le _) (Nat.lt_of_succ_lt (su.ext.hbY0 (su.ext.sel k)))
            unfold Path.append; simp only [List.mem_append]
            exact Or.inr (mem_tail_of_ne_first hmem_rev (hfirst_rev ▸ hy))
      rcases hside with hR' | hL'
      · have hne : su.ext.sel k ≠ su.ext.sel ⟨8 * n - 2, by wr_omega⟩ := fun h => by
          have h1 := congrArg Fin.val (su.ext.hsel_mono.injective h); dsimp only at h1; wr_omega
        exact Set.disjoint_left.mp (su.hP_disj _ _ hne) hfull ((side_mem_full su).1 hR')
      · have hne : su.ext.sel k ≠ su.ext.sel ⟨1, by wr_omega⟩ := fun h => by
          have h1 := congrArg Fin.val (su.ext.hsel_mono.injective h); dsimp only at h1; wr_omega
        exact Set.disjoint_left.mp (su.hP_disj _ _ hne) hfull ((side_mem_full su).2 hL')
    rcases (su.cyc.hD_verts top v).mp hvD with hA | hG | hB | hW
    · exact hmid_miss kA hkA_in.1 hkA_in.2 hA
    · exact harc_out_v (su.cyc.harcG top).1 (su.cyc.harcG top).2.1 (su.cyc.harc_out top).1 hG
    · exact hmid_miss kB hkB_in.1 hkB_in.2 hB
    · exact harc_out_v (su.cyc.harcW top).1 (su.cyc.harcW top).2.1 (su.cyc.harc_out top).2 hW

end

end Ft

end CrossInput

end MinorDecomp
