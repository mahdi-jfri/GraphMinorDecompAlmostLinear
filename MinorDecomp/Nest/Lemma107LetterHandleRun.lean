module

public import MinorDecomp.Nest.Lemma107LetterHandleOrd
import all MinorDecomp.Nest.Lemma107PlanarCrop
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# The restriction of a handle and its two strips

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) restricts the cylinder at the
cycle `C_g` and runs Lemma 10.6 on the two families of a handle at once. Around the society the
radial paths read the `X` radial paths of `A`, those of `B`, the `Y` radial paths of `A` backwards,
those of `B` backwards, and the gap radial paths (`letterHandleAll`). So each family is planar once
the radial paths of the other family are read as part of its gaps.

* Family `A` reads its `X` radial paths, the first gap (the `X` radial paths of `B`), its `Y` radial
  paths backwards, and the second gap (`letterHG2A`: the `Y` radial paths of `B` backwards and the
  gap radial paths). This is `letterHandleAll` itself (`letterHandle_allA_eq`).
* Family `B` reads its `X` radial paths, the first gap (`letterHG1B`: the `Y` radial paths of `A`
  backwards), its `Y` radial paths backwards, and the second gap (`letterHG2B`: the gap radial paths
  and the `X` radial paths of `A`). This is `letterHandleAll` turned (`letterHandle_allB_eq`).

The boundaries of the two families are disjoint (`letter_four_banks_disj`), so
`wall_lemma_10_6_two_strip` gives one set of deletions and two disjoint strips. The result
(`runLetterHandle`) is the restriction of the handle, with the order of each family kept for the
next step (`LetterHandleRun`).

The program of Lemma 10.7 makes the cycle restriction, the restriction points and the two strips
itself. So the restricted graph is also stated for a given cycle restriction and given restriction
points (`letterHandleCrop_of_rc`, with the facts `LetterHandleCrop`), and the result is built from
given strips with the facts of Lemma 10.6 (`LetterHandleStripPost`, `LetterHandleRun.ofStrips`).
-/

namespace MinorDecomp

@[expose] public section

section Fam

/-- Lengths of appended lists of radial paths. -/
local macro "letter_len" : tactic =>
  `(tactic| (simp only [List.length_append, List.length_ofFn, List.length_reverse]; wr_omega))

variable {mP gG : ℕ} (radX₀ radY₀ : Fin 2 → Fin mP → Path) (radG : Fin gG → Path)

/-- The second gap of family `A`: the `Y` radial paths of `B` backwards, then the gap radial paths.
-/
def letterHG2A : Fin (mP + gG) → Path := Fin.append (fun i => radY₀ 1 (Fin.rev i)) radG

/-- The first gap of family `B`: the `Y` radial paths of `A` backwards. -/
def letterHG1B : Fin mP → Path := fun i => radY₀ 0 (Fin.rev i)

/-- The second gap of family `B`: the gap radial paths, then the `X` radial paths of `A`. -/
def letterHG2B : Fin (gG + mP) → Path := Fin.append radG (radX₀ 0)

/-- Family `A` reads the radial paths in the order of `letterHandleAll`. -/
theorem letterHandle_allA_eq :
    List.ofFn (radX₀ 0) ++ List.ofFn (radX₀ 1) ++ (List.ofFn (radY₀ 0)).reverse ++
      List.ofFn (letterHG2A radY₀ radG) = letterHandleAll radX₀ radY₀ radG := by
  have h := letter_ofFn_rev_reverse (radY₀ 1)
  unfold letterHG2A letterHandleAll
  rw [List.ofFn_fin_append, ← h, List.reverse_reverse]
  simp only [List.append_assoc]

/-- Family `B` reads the radial paths in the order of `letterHandleAll` turned by `mP`. -/
theorem letterHandle_allB_eq :
    List.ofFn (radX₀ 1) ++ List.ofFn (letterHG1B radY₀) ++ (List.ofFn (radY₀ 1)).reverse ++
      List.ofFn (letterHG2B radX₀ radG) = (letterHandleAll radX₀ radY₀ radG).rotate mP := by
  have h := letter_ofFn_rev_reverse (radY₀ 0)
  have hrot := List.rotate_append_length_eq (List.ofFn (radX₀ 0))
    (List.ofFn (radX₀ 1) ++ ((List.ofFn (radY₀ 0)).reverse ++
      ((List.ofFn (radY₀ 1)).reverse ++ List.ofFn radG)))
  rw [List.length_ofFn] at hrot
  unfold letterHG1B letterHG2B letterHandleAll
  rw [List.ofFn_fin_append]
  simp only [List.append_assoc]
  rw [hrot, ← h, List.reverse_reverse]
  simp only [List.append_assoc]

variable {radX₀ radY₀ radG}

/-- The radial path of position `i` of `letterHandleAll` for the `X` radial path `i` of `A`. -/
theorem letterHandleAll_getX0 (i : Fin mP) :
    (letterHandleAll radX₀ radY₀ radG)[i.1]'(by
      rw [letterHandleAll_length]; have := i.2; wr_omega) = radX₀ 0 i := by
  have := i.2
  unfold letterHandleAll
  rw [List.getElem_append_left (by letter_len), List.getElem_append_left (by letter_len),
    List.getElem_append_left (by letter_len), List.getElem_append_left (by letter_len)]
  simp

/-- The radial path of position `mP + i` of `letterHandleAll` is the `X` radial path `i` of `B`. -/
theorem letterHandleAll_getX1 (i : Fin mP) :
    (letterHandleAll radX₀ radY₀ radG)[mP + i.1]'(by
      rw [letterHandleAll_length]; have := i.2; wr_omega) = radX₀ 1 i := by
  have := i.2
  unfold letterHandleAll
  rw [List.getElem_append_left (by letter_len), List.getElem_append_left (by letter_len),
    List.getElem_append_left (by letter_len), List.getElem_append_right (by simp)]
  simp

/-- The radial path of position `2 mP + (mP - 1 - i)` of `letterHandleAll` is the `Y` radial path
`i` of `A`. -/
theorem letterHandleAll_getY0 (i : Fin mP) :
    (letterHandleAll radX₀ radY₀ radG)[2 * mP + (mP - 1 - i.1)]'(by
      rw [letterHandleAll_length]; have := i.2; wr_omega) = radY₀ 0 i := by
  have := i.2
  unfold letterHandleAll
  rw [List.getElem_append_left (by letter_len), List.getElem_append_left (by letter_len),
    List.getElem_append_right (by letter_len)]
  simp only [List.length_append, List.length_ofFn, List.getElem_reverse, List.getElem_ofFn]
  congr 1
  ext
  simp only
  wr_omega

/-- The radial path of position `3 mP + (mP - 1 - i)` of `letterHandleAll` is the `Y` radial path
`i` of `B`. -/
theorem letterHandleAll_getY1 (i : Fin mP) :
    (letterHandleAll radX₀ radY₀ radG)[3 * mP + (mP - 1 - i.1)]'(by
      rw [letterHandleAll_length]; have := i.2; wr_omega) = radY₀ 1 i := by
  have := i.2
  unfold letterHandleAll
  rw [List.getElem_append_left (by letter_len), List.getElem_append_right (by letter_len)]
  simp only [List.length_append, List.length_ofFn, List.length_reverse, List.getElem_reverse,
    List.getElem_ofFn]
  congr 1
  ext
  simp only
  wr_omega

/-- The radial path of position `4 mP + j` of `letterHandleAll` is the gap radial path `j`. -/
theorem letterHandleAll_getG (j : Fin gG) :
    (letterHandleAll radX₀ radY₀ radG)[4 * mP + j.1]'(by
      rw [letterHandleAll_length]; have := j.2; wr_omega) = radG j := by
  have := j.2
  unfold letterHandleAll
  rw [List.getElem_append_right (by letter_len)]
  simp only [List.length_append, List.length_ofFn, List.length_reverse, List.getElem_ofFn]
  congr 1
  ext
  simp only
  wr_omega

end Fam

section Disj

/-- Paths in a list are disjoint by place exactly when they are pairwise disjoint. -/
theorem letter_disj_iff_pairwise (L : List Path) :
    (∀ a b : Fin L.length, a ≠ b → Disjoint {v | v ∈ L[a].verts} {v | v ∈ L[b].verts}) ↔
      L.Pairwise fun P Q => Disjoint {v | v ∈ P.verts} {v | v ∈ Q.verts} := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj hij
    exact h ⟨i, hi⟩ ⟨j, hj⟩ fun e => by
      have := congrArg Fin.val e
      simp only at this
      wr_omega
  · intro h a b hab
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hlt
    · exact h a.1 b.1 a.2 b.2 hlt
    · exact (h b.1 a.1 b.2 a.2 hlt).symm

/-- Disjointness by place passes to an equal list. -/
theorem letter_disj_of_eq {L L' : List Path} (h : L' = L)
    (hd : ∀ a b : Fin L.length, a ≠ b → Disjoint {v | v ∈ L[a].verts} {v | v ∈ L[b].verts}) :
    ∀ a b : Fin L'.length, a ≠ b → Disjoint {v | v ∈ L'[a].verts} {v | v ∈ L'[b].verts} := by
  subst h
  exact hd

/-- Disjoint paths stay disjoint when the list is turned. -/
theorem letter_disj_rotate {L : List Path}
    (h : ∀ a b : Fin L.length, a ≠ b → Disjoint {v | v ∈ L[a].verts} {v | v ∈ L[b].verts})
    (k : ℕ) :
    ∀ a b : Fin (L.rotate k).length, a ≠ b →
      Disjoint {v | v ∈ (L.rotate k)[a].verts} {v | v ∈ (L.rotate k)[b].verts} := by
  rw [letter_disj_iff_pairwise] at h ⊢
  exact ((List.rotate_perm L k).pairwise_iff fun h => h.symm).mpr h

end Disj

section Banks

/-- **The boundaries of the two families of a handle are disjoint.** On `L`, turned to start at the
first `X` restriction point of `A`, the last `X` restriction point of `A`, the first and last `X`
restriction points of `B`, the last and first `Y` restriction points of `A`, and the last and first
`Y` restriction points of `B` come in this order. The boundaries of `A` are slices of `L`, and those
of `B` are slices of `L` turned to start at the first `X` restriction point of `B`. So the four
boundaries lie in four disjoint ranges of places on `L`. -/
theorem letter_four_banks_disj {L : List ℕ} (hL : L.Nodup) {xMA x0B xMB yMA y0A yMB y0B : ℕ}
    (hx0B : x0B ∈ L) (hxMB : xMB ∈ L) (hyMB : yMB ∈ L) (hy0B : y0B ∈ L)
    (h1 : L.idxOf xMA < L.idxOf x0B) (h2 : L.idxOf x0B ≤ L.idxOf xMB)
    (h3 : L.idxOf xMB < L.idxOf yMA) (h4 : L.idxOf yMA ≤ L.idxOf y0A)
    (h5 : L.idxOf y0A < L.idxOf yMB) (h6 : L.idxOf yMB ≤ L.idxOf y0B) {LB : List ℕ}
    (hLB : LB = L.rotate (L.idxOf x0B)) {v : ℕ}
    (hA : v ∈ L.take (L.idxOf xMA + 1) ∨
      v ∈ (L.drop (L.idxOf yMA)).take (L.idxOf y0A - L.idxOf yMA + 1))
    (hB : v ∈ LB.take (LB.idxOf xMB + 1) ∨
      v ∈ (LB.drop (LB.idxOf yMB)).take (LB.idxOf y0B - LB.idxOf yMB + 1)) :
    False := by
  subst hLB
  have hLB : (L.rotate (L.idxOf x0B)).Nodup := List.nodup_rotate.mpr hL
  have hidx := fun (w : ℕ) (hw : w ∈ L) => letter_idxOf_rotate_idxOf hL hw hx0B
  have hvL : v ∈ L := by
    rcases hA with h | h
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop (List.mem_of_mem_take h)
  have hv := List.idxOf_lt_length_iff.mpr hvL
  have hy0 := List.idxOf_lt_length_iff.mpr hy0B
  have hA' : L.idxOf v ≤ L.idxOf xMA ∨ (L.idxOf yMA ≤ L.idxOf v ∧ L.idxOf v ≤ L.idxOf y0A) := by
    rcases hA with h | h
    · have := (letter_mem_slice hL 0 _ v).mp (by rwa [List.drop_zero])
      wr_omega
    · have := (letter_mem_slice hL _ _ v).mp h
      wr_omega
  have hB' := hB
  rcases hB' with h | h
  · have := (letter_mem_slice hLB 0 _ v).mp (by rwa [List.drop_zero])
    rw [hidx v hvL, hidx xMB hxMB] at this
    split_ifs at this <;> wr_omega
  · have := (letter_mem_slice hLB _ _ v).mp h
    rw [hidx v hvL, hidx yMB hyMB, hidx y0B hy0B] at this
    split_ifs at this <;> wr_omega

end Banks

section Run

/-- Two points of `Ω_g` with the same image in the inner society are equal. -/
theorem letter_vInv_inj_Ω {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {C : Fin s → Cycle}
    {hN : T.IsNest hR C} {g : Fin s} (rc : RingCropData T hR arcChoice hN g) {a b : ℕ}
    (ha : a ∈ rc.Ω_g) (hb : b ∈ rc.Ω_g) (h : rc.vInv a = rc.vInv b) : a = b := by
  have key : ∀ x ∈ rc.Ω_g, rc.emb.vEmb (rc.vInv x) = x := by
    intro x hx
    rw [← rc.emb.hsites] at hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    rw [rc.hv_left u (rc.hS_g.2.2 u hu)]
  rw [← key a ha, ← key b hb, h]

/-- **The restriction of a handle and its two strips, with the order of each family**. The fields of
`LetterHandleExtract`, and:

* `hordA`, `hordB`: the order of family `A` and of family `B` on `Ω_g` (`LetterPlanarOrd`), with
  the radial paths of the other family read as part of the gaps;
* `rotA`, `loA`, `hiA` and `rotB`, `loB`, `hiB`: the intervals of the turned cycle `C_g` that hold
  the contacts of the radial paths, in the order of family `A` and of family `B`;
* `hX'_sub`, `hY'_sub`: the boundaries of the strip of family `φ` lie on the boundaries of that
  family;
* `hbanks`: the boundaries of the two families are disjoint. -/
structure LetterHandleRun {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g : ℕ} (P_paths : Fin 2 → Fin mP → Path) (radX₀ radY₀ : Fin 2 → Fin mP → Path)
    (radG : Fin g → Path) extends
    LetterHandleExtract T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG where
  hmP2 : 2 ≤ mP
  hordA : LetterPlanarOrd rc hmP2 (radX₀ 0) (radY₀ 0) (radX₀ 1) (letterHG2A radY₀ radG)
    (bX0 0) (bY0 0) (hbX0 0) (hbY0 0)
  hordB : LetterPlanarOrd rc hmP2 (radX₀ 1) (radY₀ 1) (letterHG1B radY₀) (letterHG2B radX₀ radG)
    (bX0 1) (bY0 1) (hbX0 1) (hbY0 1)
  rotA : ℕ
  loA : Fin (mP + mP + mP + (mP + g)) → ℕ
  hiA : Fin (mP + mP + mP + (mP + g)) → ℕ
  hhiA : ∀ t₁ t₂ : Fin (mP + mP + mP + (mP + g)), t₁ < t₂ → hiA t₁ < loA t₂
  hcontA : ∀ (t : Fin (mP + mP + mP + (mP + g))) (v : ℕ),
    (v ∈ ((List.ofFn (radX₀ 0) ++ List.ofFn (radX₀ 1) ++ (List.ofFn (radY₀ 0)).reverse ++
        List.ofFn (letterHG2A radY₀ radG))[t.1]'(by
          simp only [List.length_append, List.length_ofFn, List.length_reverse]; wr_omega)).verts ∧
      v ∈ (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts) ↔
    ∃ q, loA t ≤ q ∧ q ≤ hiA t ∧
      ∃ hq : q < ((T.orientedVerts hR (hN.grounded ⟨c + Wall.lemma106L p + 1,
          bandStep_g_lt hn hc_room⟩) (hN.avoids_center ⟨c + Wall.lemma106L p + 1,
          bandStep_g_lt hn hc_room⟩)).rotate rotA).length,
        ((T.orientedVerts hR (hN.grounded ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩)
          (hN.avoids_center ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩)).rotate
            rotA)[q]'hq = v
  rotB : ℕ
  loB : Fin (mP + mP + mP + (g + mP)) → ℕ
  hiB : Fin (mP + mP + mP + (g + mP)) → ℕ
  hhiB : ∀ t₁ t₂ : Fin (mP + mP + mP + (g + mP)), t₁ < t₂ → hiB t₁ < loB t₂
  hcontB : ∀ (t : Fin (mP + mP + mP + (g + mP))) (v : ℕ),
    (v ∈ ((List.ofFn (radX₀ 1) ++ List.ofFn (letterHG1B radY₀) ++ (List.ofFn (radY₀ 1)).reverse ++
        List.ofFn (letterHG2B radX₀ radG))[t.1]'(by
          simp only [List.length_append, List.length_ofFn, List.length_reverse]; wr_omega)).verts ∧
      v ∈ (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts) ↔
    ∃ q, loB t ≤ q ∧ q ≤ hiB t ∧
      ∃ hq : q < ((T.orientedVerts hR (hN.grounded ⟨c + Wall.lemma106L p + 1,
          bandStep_g_lt hn hc_room⟩) (hN.avoids_center ⟨c + Wall.lemma106L p + 1,
          bandStep_g_lt hn hc_room⟩)).rotate rotB).length,
        ((T.orientedVerts hR (hN.grounded ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩)
          (hN.avoids_center ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩)).rotate
            rotB)[q]'hq = v
  hX'_sub : ∀ φ, (st φ).X'.Sublist
    ((letterPlanarX rc hmP2 (radX₀ φ) (bX0 φ) (hbX0 φ)).map rc.vInv)
  hY'_sub : ∀ φ, (st φ).Y'.Sublist
    ((letterPlanarY rc hmP2 (radX₀ φ) (radY₀ φ) (bX0 φ) (bY0 φ) (hbX0 φ) (hbY0 φ)).map rc.vInv)
  hbanks : Disjoint
    {v | v ∈ (letterPlanarX rc hmP2 (radX₀ 0) (bX0 0) (hbX0 0)).map rc.vInv ∨
      v ∈ (letterPlanarY rc hmP2 (radX₀ 0) (radY₀ 0) (bX0 0) (bY0 0) (hbX0 0) (hbY0 0)).map
        rc.vInv}
    {v | v ∈ (letterPlanarX rc hmP2 (radX₀ 1) (bX0 1) (hbX0 1)).map rc.vInv ∨
      v ∈ (letterPlanarY rc hmP2 (radX₀ 1) (radY₀ 1) (bX0 1) (bY0 1) (hbX0 1) (hbY0 1)).map
        rc.vInv}


/-- **The restriction of a handle at a given cycle restriction**. The restriction `rc` and the
restriction points `bX0`, `bY0` of the radial paths are given. The fields are those of
`LetterHandleRun` that do not involve the strips, and the hypotheses of `wall_lemma_10_6_two_strip`
on the two transactions `letterCropTx rc (P_paths φ) (bX0 φ) (bY0 φ)` of the cut paths:
* `hOT`: the cut paths of family `φ` form an orthogonal planar transaction of the restricted graph,
  with the boundaries of family `φ` (`letterPlanarX`, `letterPlanarY`);
* `hP_first`, `hP_last`, `hP_Xsub`: they start on the `X` boundary in order, and end on the `Y`
  boundary;
* `hP_disj`: the cut paths of family `A` are disjoint from those of family `B`. -/
structure LetterHandleCrop {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g : ℕ} (P_paths : Fin 2 → Fin mP → Path) (radX₀ radY₀ : Fin 2 → Fin mP → Path)
    (radG : Fin g → Path)
    (rc : RingCropData T hR arcChoice hN ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩)
    (bX0 bY0 : Fin 2 → Fin mP → ℕ) where
  hbX0 : ∀ φ i, bX0 φ i + 1 < (radX₀ φ i).verts.length
  hbY0 : ∀ φ i, bY0 φ i + 1 < (radY₀ φ i).verts.length
  hbX0_Ω : ∀ φ i, (radX₀ φ i).verts[bX0 φ i]'(Nat.lt_of_succ_lt (hbX0 φ i)) ∈ rc.Ω_g
  hbY0_Ω : ∀ φ i, (radY₀ φ i).verts[bY0 φ i]'(Nat.lt_of_succ_lt (hbY0 φ i)) ∈ rc.Ω_g
  hbX0_Cg : ∀ φ i, (radX₀ φ i).verts[bX0 φ i]'(Nat.lt_of_succ_lt (hbX0 φ i)) ∈
    (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts
  hbY0_Cg : ∀ φ i, (radY₀ φ i).verts[bY0 φ i]'(Nat.lt_of_succ_lt (hbY0 φ i)) ∈
    (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts
  hcrop_P : ∀ φ (i : Fin mP),
    bX0 φ i + bY0 φ i + 1 < (P_paths φ i).verts.length ∧
    (∀ m (hm : m ≤ bX0 φ i), ∃ hqm : m < (P_paths φ i).verts.length,
      (P_paths φ i).verts[m]'hqm = (radX₀ φ i).verts[m]'(by have := hbX0 φ i; wr_omega)) ∧
    (∀ m (hm : m ≤ bY0 φ i), ∃ hqm : m < (P_paths φ i).verts.length,
      (P_paths φ i).verts[(P_paths φ i).verts.length - 1 - m]'(by wr_omega) =
        (radY₀ φ i).verts[m]'(by have := hbY0 φ i; wr_omega)) ∧
    (let Q_mid := (P_paths φ i).subpath (bX0 φ i) ((P_paths φ i).verts.length - 1 - bY0 φ i)
     let Q_sub := pullPath rc.vInv rc.eInv Q_mid
     Q_sub.IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n} {e | e < rc.S_g.graph.m} ∧
     (∀ v ∈ Q_sub.inner, v ∉ rc.S_g.sites) ∧
     rc.emb.vEmb Q_sub.first = (radX₀ φ i).verts[bX0 φ i]'(Nat.lt_of_succ_lt (hbX0 φ i)) ∧
     rc.emb.vEmb Q_sub.last = (radY₀ φ i).verts[bY0 φ i]'(Nat.lt_of_succ_lt (hbY0 φ i)) ∧
     rc.emb.pushPath Q_sub = Q_mid)
  rot_g : ℕ
  lo_g : Fin (4 * mP + g) → ℕ
  hi_g : Fin (4 * mP + g) → ℕ
  hhi_g : ∀ t₁ t₂ : Fin (4 * mP + g), t₁ < t₂ → hi_g t₁ < lo_g t₂
  hcont_g :
    let Cori_g := T.orientedVerts hR (hN.grounded ⟨c + Wall.lemma106L p + 1,
        bandStep_g_lt hn hc_room⟩)
      (hN.avoids_center ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩)
    ∀ (t : Fin (4 * mP + g)) (v : ℕ),
      (v ∈ ((letterHandleAll radX₀ radY₀ radG)[t.1]'(by
          rw [letterHandleAll_length]; exact t.2)).verts ∧
        v ∈ (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts) ↔
      ∃ q, lo_g t ≤ q ∧ q ≤ hi_g t ∧ ∃ hq : q < (Cori_g.rotate rot_g).length,
        (Cori_g.rotate rot_g)[q]'hq = v
  hmP_pos : 0 < mP
  hmP2 : 2 ≤ mP
  hordA : LetterPlanarOrd rc hmP2 (radX₀ 0) (radY₀ 0) (radX₀ 1) (letterHG2A radY₀ radG)
    (bX0 0) (bY0 0) (hbX0 0) (hbY0 0)
  hordB : LetterPlanarOrd rc hmP2 (radX₀ 1) (radY₀ 1) (letterHG1B radY₀) (letterHG2B radX₀ radG)
    (bX0 1) (bY0 1) (hbX0 1) (hbY0 1)
  rotA : ℕ
  loA : Fin (mP + mP + mP + (mP + g)) → ℕ
  hiA : Fin (mP + mP + mP + (mP + g)) → ℕ
  hhiA : ∀ t₁ t₂ : Fin (mP + mP + mP + (mP + g)), t₁ < t₂ → hiA t₁ < loA t₂
  hcontA : ∀ (t : Fin (mP + mP + mP + (mP + g))) (v : ℕ),
    (v ∈ ((List.ofFn (radX₀ 0) ++ List.ofFn (radX₀ 1) ++ (List.ofFn (radY₀ 0)).reverse ++
        List.ofFn (letterHG2A radY₀ radG))[t.1]'(by
          simp only [List.length_append, List.length_ofFn, List.length_reverse]; wr_omega)).verts ∧
      v ∈ (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts) ↔
    ∃ q, loA t ≤ q ∧ q ≤ hiA t ∧
      ∃ hq : q < ((T.orientedVerts hR (hN.grounded ⟨c + Wall.lemma106L p + 1,
          bandStep_g_lt hn hc_room⟩) (hN.avoids_center ⟨c + Wall.lemma106L p + 1,
          bandStep_g_lt hn hc_room⟩)).rotate rotA).length,
        ((T.orientedVerts hR (hN.grounded ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩)
          (hN.avoids_center ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩)).rotate
            rotA)[q]'hq = v
  rotB : ℕ
  loB : Fin (mP + mP + mP + (g + mP)) → ℕ
  hiB : Fin (mP + mP + mP + (g + mP)) → ℕ
  hhiB : ∀ t₁ t₂ : Fin (mP + mP + mP + (g + mP)), t₁ < t₂ → hiB t₁ < loB t₂
  hcontB : ∀ (t : Fin (mP + mP + mP + (g + mP))) (v : ℕ),
    (v ∈ ((List.ofFn (radX₀ 1) ++ List.ofFn (letterHG1B radY₀) ++ (List.ofFn (radY₀ 1)).reverse ++
        List.ofFn (letterHG2B radX₀ radG))[t.1]'(by
          simp only [List.length_append, List.length_ofFn, List.length_reverse]; wr_omega)).verts ∧
      v ∈ (C ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩).verts) ↔
    ∃ q, loB t ≤ q ∧ q ≤ hiB t ∧
      ∃ hq : q < ((T.orientedVerts hR (hN.grounded ⟨c + Wall.lemma106L p + 1,
          bandStep_g_lt hn hc_room⟩) (hN.avoids_center ⟨c + Wall.lemma106L p + 1,
          bandStep_g_lt hn hc_room⟩)).rotate rotB).length,
        ((T.orientedVerts hR (hN.grounded ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩)
          (hN.avoids_center ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩)).rotate
            rotB)[q]'hq = v
  hbanks : Disjoint
    {v | v ∈ (letterPlanarX rc hmP2 (radX₀ 0) (bX0 0) (hbX0 0)).map rc.vInv ∨
      v ∈ (letterPlanarY rc hmP2 (radX₀ 0) (radY₀ 0) (bX0 0) (bY0 0) (hbX0 0) (hbY0 0)).map
        rc.vInv}
    {v | v ∈ (letterPlanarX rc hmP2 (radX₀ 1) (bX0 1) (hbX0 1)).map rc.vInv ∨
      v ∈ (letterPlanarY rc hmP2 (radX₀ 1) (radY₀ 1) (bX0 1) (bY0 1) (hbX0 1) (hbY0 1)).map
        rc.vInv}
  hOT : ∀ φ, Wall.IsOrthogonalPlanarTransaction rc.T_g rc.hR_g rc.arcChoice_g
    (by simp [Wall.lemma106L]) (letterBandRings_isNest hn hc_room rc)
    (letterCropTx rc (P_paths φ) (bX0 φ) (bY0 φ))
    ((letterPlanarX rc hmP2 (radX₀ φ) (bX0 φ) (hbX0 φ)).map rc.vInv)
    ((letterPlanarY rc hmP2 (radX₀ φ) (radY₀ φ) (bX0 φ) (bY0 φ) (hbX0 φ) (hbY0 φ)).map rc.vInv)
  hP_first : ∀ φ (i : Fin (letterCropTx rc (P_paths φ) (bX0 φ) (bY0 φ)).paths.length),
    (letterCropTx rc (P_paths φ) (bX0 φ) (bY0 φ)).paths[i].first ∈
      (letterPlanarX rc hmP2 (radX₀ φ) (bX0 φ) (hbX0 φ)).map rc.vInv
  hP_last : ∀ φ (i : Fin (letterCropTx rc (P_paths φ) (bX0 φ) (bY0 φ)).paths.length),
    (letterCropTx rc (P_paths φ) (bX0 φ) (bY0 φ)).paths[i].last ∈
      (letterPlanarY rc hmP2 (radX₀ φ) (radY₀ φ) (bX0 φ) (bY0 φ) (hbX0 φ) (hbY0 φ)).map rc.vInv
  hP_Xsub : ∀ φ,
    (List.ofFn fun i : Fin (letterCropTx rc (P_paths φ) (bX0 φ) (bY0 φ)).paths.length =>
      (letterCropTx rc (P_paths φ) (bX0 φ) (bY0 φ)).paths[i].first).Sublist
      ((letterPlanarX rc hmP2 (radX₀ φ) (bX0 φ) (hbX0 φ)).map rc.vInv)
  hP_disj : ∀ q₁ ∈ (letterCropTx rc (P_paths 0) (bX0 0) (bY0 0)).paths,
    ∀ q₂ ∈ (letterCropTx rc (P_paths 1) (bX0 1) (bY0 1)).paths,
      Disjoint {v | v ∈ q₁.verts} {v | v ∈ q₂.verts}

/-- **The two strips of a handle, as given** (Lemma 10.6, `lem:strip-cuts`). For
deletions `Z`, choices `sel₁`, `sel₂` of `n` paths of `P₁` and of `P₂`, and drawn strips `st₁`,
`st₂`, these are the facts of `wall_lemma_10_6_two_strip`: at most `a` deletions, none on a
society vertex, on `C_{p+17}` or outside it; the choices are increasing; the paths of each strip are
the chosen paths in order; the boundaries of each strip lie on the boundaries of its family; the two
strips are disjoint. The program of Lemma 10.7 makes these objects itself. -/
structure LetterHandleStripPost {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool) {p n : ℕ} (hn : 2 ≤ n)
    {C : Fin (Wall.lemma106L p) → Cycle} (hN : T.IsNest hR C) (P₁ P₂ : Transaction)
    (X₁ Y₁ X₂ Y₂ : List ℕ) (Z : Finset ℕ) (sel₁ : Fin n → Fin P₁.paths.length)
    (sel₂ : Fin n → Fin P₂.paths.length) (st₁ st₂ : DrawnIsolatedStrip S Z n hn) : Prop where
  card : Z.card ≤ Wall.lemma106A p
  miss : ∀ z ∈ Z, z < S.graph.n ∧ z ∉ S.sites ∧
    z ∉ (C ⟨p + 17, by simp [Wall.lemma106L]⟩).verts ∧
    z ∉ (T.outerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded ⟨p + 17, by simp [Wall.lemma106L]⟩)
        (hN.avoids_center ⟨p + 17, by simp [Wall.lemma106L]⟩))).verts
  mono₁ : StrictMono sel₁
  mono₂ : StrictMono sel₂
  paths₁ : ∀ i : Fin n, (st₁.rails i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m}
  paths₂ : ∀ i : Fin n, (st₂.rails i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m}
  orig₁ : ∀ i : Fin n, (st₁.rails i).verts = P₁.paths[sel₁ i].verts ∧
    (st₁.rails i).first = P₁.paths[sel₁ i].first ∧ (st₁.rails i).last = P₁.paths[sel₁ i].last
  orig₂ : ∀ i : Fin n, (st₂.rails i).verts = P₂.paths[sel₂ i].verts ∧
    (st₂.rails i).first = P₂.paths[sel₂ i].first ∧ (st₂.rails i).last = P₂.paths[sel₂ i].last
  X'₁_sub : st₁.X'.Sublist X₁
  Y'₁_sub : st₁.Y'.Sublist Y₁
  X'₂_sub : st₂.X'.Sublist X₂
  Y'₂_sub : st₂.Y'.Sublist Y₂
  V_disj : Disjoint st₁.V_st st₂.V_st
  E_disj : Disjoint st₁.E_st st₂.E_st

/-- **Lemma 10.6 for the two families of a handle gives two strips** with the facts of
`LetterHandleStripPost`. This is `wall_lemma_10_6_two_strip`. -/
theorem letter_handle_strip_post {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {p n : ℕ} (hp : 5 ≤ p) (hn : 2 ≤ n)
    {C : Fin (Wall.lemma106L p) → Cycle} (hN : T.IsNest hR C)
    {P₁ P₂ : Transaction} {X₁ Y₁ X₂ Y₂ : List ℕ}
    (hOT₁ : Wall.IsOrthogonalPlanarTransaction T hR arcChoice (by simp [Wall.lemma106L]) hN P₁ X₁ Y₁)
    (hOT₂ : Wall.IsOrthogonalPlanarTransaction T hR arcChoice (by simp [Wall.lemma106L]) hN P₂ X₂ Y₂)
    (horder₁ : Wall.lemma106A p * n ≤ P₁.paths.length)
    (horder₂ : Wall.lemma106A p * n ≤ P₂.paths.length)
    (hP₁_first : ∀ i : Fin P₁.paths.length, P₁.paths[i].first ∈ X₁)
    (hP₁_last : ∀ i : Fin P₁.paths.length, P₁.paths[i].last ∈ Y₁)
    (hP₁_Xsub : (List.ofFn fun i : Fin P₁.paths.length => P₁.paths[i].first).Sublist X₁)
    (hP₂_first : ∀ i : Fin P₂.paths.length, P₂.paths[i].first ∈ X₂)
    (hP₂_last : ∀ i : Fin P₂.paths.length, P₂.paths[i].last ∈ Y₂)
    (hP₂_Xsub : (List.ofFn fun i : Fin P₂.paths.length => P₂.paths[i].first).Sublist X₂)
    (hP_disj : ∀ q₁ ∈ P₁.paths, ∀ q₂ ∈ P₂.paths, Disjoint {v | v ∈ q₁.verts} {v | v ∈ q₂.verts})
    (hbanks_disj : Disjoint {v | v ∈ X₁ ∨ v ∈ Y₁} {v | v ∈ X₂ ∨ v ∈ Y₂})
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph) :
    ∃ (Z : Finset ℕ) (sel₁ : Fin n → Fin P₁.paths.length) (sel₂ : Fin n → Fin P₂.paths.length)
      (st₁ st₂ : DrawnIsolatedStrip S Z n hn),
      LetterHandleStripPost T hR arcChoice hn hN P₁ P₂ X₁ Y₁ X₂ Y₂ Z sel₁ sel₂ st₁ st₂ := by
  obtain ⟨Z, sel₁, sel₂, st₁, st₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
    wall_lemma_10_6_two_strip T hS hR hCyl arcChoice hp hn hN hOT₁ hOT₂ horder₁ horder₂ hP₁_first
      hP₁_last hP₁_Xsub hP₂_first hP₂_last hP₂_Xsub hP_disj hbanks_disj hnoKp
  exact ⟨Z, sel₁, sel₂, st₁, st₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- Two paths of a strip are disjoint, when the paths are distinct paths of a transaction in
order. -/
theorem letter_rails_disj {S' : Society} {P : Transaction} (hP : P.IsTransaction S')
    {Z : Finset ℕ} {m : ℕ} {hm : 2 ≤ m} {st : DrawnIsolatedStrip S' Z m hm}
    {sel : Fin m → Fin P.paths.length} (hmono : StrictMono sel)
    (horig : ∀ k, (st.rails k).verts = P.paths[sel k].verts) (a b : Fin m) (hab : a ≠ b) :
    Disjoint {u | u ∈ (st.rails a).verts} {u | u ∈ (st.rails b).verts} :=
  Set.disjoint_left.mpr fun u ha hb => by
    have ha' : u ∈ P.paths[sel a].verts := horig a ▸ ha
    have hb' : u ∈ P.paths[sel b].verts := horig b ▸ hb
    exact hP.2.1 (sel a) (sel b) (fun e => hab (hmono.injective e)) u ha' hb'

section OfStrips

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g : ℕ} {P_paths : Fin 2 → Fin mP → Path} {radX₀ radY₀ : Fin 2 → Fin mP → Path}
  {radG : Fin g → Path}
  {rc : RingCropData T hR arcChoice hN ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩}
  {bX0 bY0 : Fin 2 → Fin mP → ℕ}
  (cr : LetterHandleCrop T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG rc bX0 bY0)

include cr in
/-- A path of a strip on the cut paths of family `φ` has no inner society vertex, since the cut path
it follows has none (`hcrop_P`). -/
theorem LetterHandleCrop.rail_proper (φ : Fin 2) (i : Fin mP) {Z : Finset ℕ} {m : ℕ}
    {hm : 2 ≤ m} {st : DrawnIsolatedStrip rc.S_g Z m hm} {k : Fin m}
    (hp : (st.rails k).IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n} {e | e < rc.S_g.graph.m})
    (ho : (st.rails k).verts = (letterCropPath rc (P_paths φ i) (bX0 φ i) (bY0 φ i)).verts ∧
      (st.rails k).first = (letterCropPath rc (P_paths φ i) (bX0 φ i) (bY0 φ i)).first ∧
      (st.rails k).last = (letterCropPath rc (P_paths φ i) (bX0 φ i) (bY0 φ i)).last) :
    ∀ v ∈ (st.rails k).inner, v ∉ rc.S_g.sites := by
  intro v hv
  have hc := cr.hcrop_P φ i
  rw [Path.mem_inner_iff hp.2.1 hp.1] at hv
  exact hc.2.2.2.2.1 v ((Path.mem_inner_iff hc.2.2.2.1.2.1 hc.2.2.2.1.1 v).mpr
    ⟨ho.1 ▸ hv.1, ho.2.1 ▸ hv.2.1, ho.2.2 ▸ hv.2.2⟩)

/-- **The restriction of a handle with two given strips**: the `LetterHandleRun` made
of the given restriction `rc` (with the fields of `cropAtRing_exists_full`), the restriction points
and facts `cr`, and the two strips `(Z_g, sel₁, st₁)` and `(Z_g, sel₂, st₂)` of Lemma 10.6 on the
cut paths of the two families. Each of these objects is the one of the result, by definition. Two
paths of a strip are disjoint, since the cut paths of a transaction are (`letter_rails_disj`). A
path has no inner society vertex, since its cut path has none (`LetterHandleCrop.rail_proper`). -/
def LetterHandleRun.ofStrips
    (hM_out_node : ∀ v ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts,
      rc.M_out.IsNode v ↔ R.map.IsNode v)
    (hrings : RingCropOuterRings T hR arcChoice hN
      ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩ rc)
    {Z_g : Finset ℕ}
    {sel₁ : Fin (8 * n) → Fin (letterCropTx rc (P_paths 0) (bX0 0) (bY0 0)).paths.length}
    {sel₂ : Fin (8 * n) → Fin (letterCropTx rc (P_paths 1) (bX0 1) (bY0 1)).paths.length}
    {st₁ st₂ : DrawnIsolatedStrip rc.S_g Z_g (8 * n) (bandStep_8n_ge2 hn)}
    (h : LetterHandleStripPost rc.T_g rc.hR_g rc.arcChoice_g (bandStep_8n_ge2 hn)
      (letterBandRings_isNest hn hc_room rc) (letterCropTx rc (P_paths 0) (bX0 0) (bY0 0))
      (letterCropTx rc (P_paths 1) (bX0 1) (bY0 1))
      ((letterPlanarX rc cr.hmP2 (radX₀ 0) (bX0 0) (cr.hbX0 0)).map rc.vInv)
      ((letterPlanarY rc cr.hmP2 (radX₀ 0) (radY₀ 0) (bX0 0) (bY0 0) (cr.hbX0 0)
        (cr.hbY0 0)).map rc.vInv)
      ((letterPlanarX rc cr.hmP2 (radX₀ 1) (bX0 1) (cr.hbX0 1)).map rc.vInv)
      ((letterPlanarY rc cr.hmP2 (radX₀ 1) (radY₀ 1) (bX0 1) (bY0 1) (cr.hbX0 1)
        (cr.hbY0 1)).map rc.vInv)
      Z_g sel₁ sel₂ st₁ st₂) :
    LetterHandleRun T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG where
  rc := rc
  hM_out_node := hM_out_node
  hrings := hrings
  bX0 := bX0
  bY0 := bY0
  hbX0 := cr.hbX0
  hbY0 := cr.hbY0
  hbX0_Ω := cr.hbX0_Ω
  hbY0_Ω := cr.hbY0_Ω
  hbX0_Cg := cr.hbX0_Cg
  hbY0_Cg := cr.hbY0_Cg
  hcrop_P := cr.hcrop_P
  rot_g := cr.rot_g
  lo_g := cr.lo_g
  hi_g := cr.hi_g
  hhi_g := cr.hhi_g
  hcont_g := cr.hcont_g
  hmP_pos := cr.hmP_pos
  Z_g := Z_g
  sel := ![fun k => Fin.cast (letterCropTx_length rc (P_paths 0) (bX0 0) (bY0 0)) (sel₁ k),
    fun k => Fin.cast (letterCropTx_length rc (P_paths 1) (bX0 1) (bY0 1)) (sel₂ k)]
  hsel_mono := Fin.forall_fin_two.mpr ⟨fun _ _ hab => h.mono₁ hab, fun _ _ hab => h.mono₂ hab⟩
  st := ![st₁, st₂]
  hZg_card := h.card
  hZg_props := h.miss
  hst_paths := Fin.forall_fin_two.mpr ⟨h.paths₁, h.paths₂⟩
  hst_orig := Fin.forall_fin_two.mpr ⟨fun k => by
      have h1 := h.orig₁ k
      rw [letterCropTx_get] at h1
      exact h1, fun k => by
      have h1 := h.orig₂ k
      rw [letterCropTx_get] at h1
      exact h1⟩
  hst_disj := Fin.forall_fin_two.mpr
    ⟨letter_rails_disj (cr.hOT 0).1.1 h.mono₁ fun k => (h.orig₁ k).1,
      letter_rails_disj (cr.hOT 1).1.1 h.mono₂ fun k => (h.orig₂ k).1⟩
  hst_proper := Fin.forall_fin_two.mpr ⟨fun k => cr.rail_proper 0
      (Fin.cast (letterCropTx_length rc (P_paths 0) (bX0 0) (bY0 0)) (sel₁ k)) (h.paths₁ k) (by
      have h1 := h.orig₁ k
      rw [letterCropTx_get] at h1
      exact h1), fun k => cr.rail_proper 1
      (Fin.cast (letterCropTx_length rc (P_paths 1) (bX0 1) (bY0 1)) (sel₂ k)) (h.paths₂ k) (by
      have h1 := h.orig₂ k
      rw [letterCropTx_get] at h1
      exact h1)⟩
  hst_V := h.V_disj
  hst_E := h.E_disj
  hmP2 := cr.hmP2
  hordA := cr.hordA
  hordB := cr.hordB
  rotA := cr.rotA
  loA := cr.loA
  hiA := cr.hiA
  hhiA := cr.hhiA
  hcontA := cr.hcontA
  rotB := cr.rotB
  loB := cr.loB
  hiB := cr.hiB
  hhiB := cr.hhiB
  hcontB := cr.hcontB
  hX'_sub := Fin.forall_fin_two.mpr ⟨h.X'₁_sub, h.X'₂_sub⟩
  hY'_sub := Fin.forall_fin_two.mpr ⟨h.Y'₁_sub, h.Y'₂_sub⟩
  hbanks := cr.hbanks

end OfStrips

set_option maxHeartbeats 2000000 in
/-- **The restriction of a handle at a given cycle restriction**. The restriction `rc` and the
restriction points of the radial paths, their last places on `Ω_g`, are given. This is the body of
`runLetterHandle` up to Lemma 10.6.

1. The restriction points lie on `C_g`, before the ends of the radial paths (`letterCropPoint`).
2. Cut every path of the two families at the restriction points of its radial paths
   (`letterCropPath_facts`).
3. Order each family on `Ω_g` (`letterPlanarOrd_exists`), reading the radial paths of the other
   family as part of its gaps, and build its orthogonal planar transaction (`letterPlanar_tx`).
4. The boundaries of the two families are disjoint (`letter_four_banks_disj`), since the restriction
   points of the eight end radial paths come around `Ω_g` in the order of `letterHandleAll`
   (`letter_LΩ_lt`).
5. The cut paths of the two families are disjoint, since the paths are. -/
theorem letterHandleCrop_of_rc {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hn : 10 ≤ n) (hs : 0 < s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    {mP g : ℕ} (hmP : wallBandStepD p * n ≤ mP)
    (P_paths : Fin 2 → Fin mP → Path) (radX₀ radY₀ : Fin 2 → Fin mP → Path)
    (radG : Fin g → Path)
    (hX_orth : ∀ φ (i : Fin mP), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radX₀ φ i))
    (hY_orth : ∀ φ (i : Fin mP), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radY₀ φ i))
    (hG_orth : ∀ j : Fin g, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG j))
    (hAll_disj : ∀ a b : Fin (letterHandleAll radX₀ radY₀ radG).length, a ≠ b →
      Disjoint {v | v ∈ (letterHandleAll radX₀ radY₀ radG)[a].verts}
        {v | v ∈ (letterHandleAll radX₀ radY₀ radG)[b].verts})
    (hAll_cyc : CyclicSublist ((letterHandleAll radX₀ radY₀ radG).map Path.first) S.sites)
    {kR : ℕ} (L_crop : List Path) (R_crop : Fin kR → Path)
    (hL_path : ∀ q ∈ L_crop, q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hL_disj : ∀ i j : Fin L_crop.length, i ≠ j →
      Disjoint {v | v ∈ L_crop[i].verts} {v | v ∈ L_crop[j].verts})
    (hR_orth : ∀ r : Fin kR, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (R_crop r))
    (hR_disj : ∀ r₁ r₂ : Fin kR, r₁ ≠ r₂ →
      Disjoint {v | v ∈ (R_crop r₁).verts} {v | v ∈ (R_crop r₂).verts})
    (hcot : IsCoterminal L_crop (List.ofFn R_crop)
      (T.outerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨c, bandStep_c_lt hn hc_room⟩)
          (hN.avoids_center ⟨c, bandStep_c_lt hn hc_room⟩))))
    (hP_in_crop : ∀ φ (i : Fin mP), P_paths φ i ∈ L_crop ∧
      ∃ a b : Fin kR, a ≠ b ∧ R_crop a = radX₀ φ i ∧ R_crop b = radY₀ φ i ∧
        (P_paths φ i).first = (radX₀ φ i).first ∧ (P_paths φ i).last = (radY₀ φ i).first)
    (hP_disj : ∀ φ ψ (i j : Fin mP), (φ ≠ ψ ∨ i ≠ j) →
      Disjoint {v | v ∈ (P_paths φ i).verts} {v | v ∈ (P_paths ψ j).verts})
    (rc : RingCropData T hR arcChoice hN ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩)
    (bX0 bY0 : Fin 2 → Fin mP → ℕ) (hbX0_lt : ∀ φ i, bX0 φ i < (radX₀ φ i).verts.length)
    (hbY0_lt : ∀ φ i, bY0 φ i < (radY₀ φ i).verts.length)
    (hbX0_Ω : ∀ φ i, (radX₀ φ i).verts[bX0 φ i]'(hbX0_lt φ i) ∈ rc.Ω_g)
    (hbY0_Ω : ∀ φ i, (radY₀ φ i).verts[bY0 φ i]'(hbY0_lt φ i) ∈ rc.Ω_g)
    (hbX0_last : ∀ φ i k (hk : k < (radX₀ φ i).verts.length), bX0 φ i < k →
      (radX₀ φ i).verts[k]'hk ∉ rc.Ω_g)
    (hbY0_last : ∀ φ i k (hk : k < (radY₀ φ i).verts.length), bY0 φ i < k →
      (radY₀ φ i).verts[k]'hk ∉ rc.Ω_g) :
    Nonempty (LetterHandleCrop T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG rc
      bX0 bY0) := by
  classical
  let g' : Fin s := ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩
  have hg_pos : 0 < g'.1 := by dsimp only [g']; wr_omega
  have hmP_ge : 8 * Wall.lemma106A p * n ≤ mP := by
    have h1 := bandStepD_ge_8a Wall.lemma106A Wall.lemma106L p
    have h2 : (8 * Wall.lemma106A p) * n ≤ wallBandStepD p * n := Nat.mul_le_mul_right n h1
    wr_omega
  have hmP_ge80 : 80 ≤ mP := by
    have h80 : 8 * 1 * 10 ≤ 8 * Wall.lemma106A p * n :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 8 (wall_lemma106A_pos p)) hn
    wr_omega
  have hmP_pos : 0 < mP := by wr_omega
  have hmP2 : 2 ≤ mP := by wr_omega
  -- 1. The restriction points lie on `C_g`, before the ends of the radial paths.
  have hX_pt := fun φ i => letterCropPoint hCyl hs g' hg_pos rc (hX_orth φ i) (hbX0_lt φ i)
    (hbX0_Ω φ i) (hbX0_last φ i)
  have hY_pt := fun φ i => letterCropPoint hCyl hs g' hg_pos rc (hY_orth φ i) (hbY0_lt φ i)
    (hbY0_Ω φ i) (hbY0_last φ i)
  have hbX0 : ∀ φ i, bX0 φ i + 1 < (radX₀ φ i).verts.length := fun φ i => (hX_pt φ i).1
  have hbY0 : ∀ φ i, bY0 φ i + 1 < (radY₀ φ i).verts.length := fun φ i => (hY_pt φ i).1
  have hbX0_Cg : ∀ φ i, (radX₀ φ i).verts[bX0 φ i]'(Nat.lt_of_succ_lt (hbX0 φ i)) ∈
      (C g').verts := fun φ i => (hX_pt φ i).2.1
  have hbY0_Cg : ∀ φ i, (radY₀ φ i).verts[bY0 φ i]'(Nat.lt_of_succ_lt (hbY0 φ i)) ∈
      (C g').verts := fun φ i => (hY_pt φ i).2.1
  -- 2. Cut every path `P_paths φ i` at the restriction points of its radial paths.
  have hL_pos : 0 < Wall.lemma106L p := by simp [Wall.lemma106L]
  have hN_off := letterBandRings_isNest hn hc_room rc
  have hcrop_P : ∀ φ (i : Fin mP),
      bX0 φ i + bY0 φ i + 1 < (P_paths φ i).verts.length ∧
      (∀ m (hm : m ≤ bX0 φ i), ∃ hqm : m < (P_paths φ i).verts.length,
        (P_paths φ i).verts[m]'hqm = (radX₀ φ i).verts[m]'(by have := hbX0 φ i; wr_omega)) ∧
      (∀ m (hm : m ≤ bY0 φ i), ∃ hqm : m < (P_paths φ i).verts.length,
        (P_paths φ i).verts[(P_paths φ i).verts.length - 1 - m]'(by wr_omega) =
          (radY₀ φ i).verts[m]'(by have := hbY0 φ i; wr_omega)) ∧
      (let Q_mid := (P_paths φ i).subpath (bX0 φ i) ((P_paths φ i).verts.length - 1 - bY0 φ i)
       let Q_sub := pullPath rc.vInv rc.eInv Q_mid
       Q_sub.IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n} {e | e < rc.S_g.graph.m} ∧
       (∀ v ∈ Q_sub.inner, v ∉ rc.S_g.sites) ∧
       rc.emb.vEmb Q_sub.first = (radX₀ φ i).verts[bX0 φ i]'(Nat.lt_of_succ_lt (hbX0 φ i)) ∧
       rc.emb.vEmb Q_sub.last = (radY₀ φ i).verts[bY0 φ i]'(Nat.lt_of_succ_lt (hbY0 φ i)) ∧
       rc.emb.pushPath Q_sub = Q_mid ∧
       Wall.IsOrthogonalTransactionPath rc.T_g rc.hR_g rc.arcChoice_g hL_pos hN_off Q_sub) := by
    intro φ i
    obtain ⟨hPinL, a, b, hab, hRa, hRb, hPf, hPl⟩ := hP_in_crop φ i
    exact letterCropPath_facts hCyl hs hn hc_room rc hL_path hL_disj hR_orth hR_disj hcot hPinL
      hab hRa hRb hPf hPl (hbX0_lt φ i) (hbY0_lt φ i) (hbX0_Ω φ i) (hbY0_Ω φ i) (hbX0_last φ i)
      (hbY0_last φ i)
  let P_sub (φ : Fin 2) (i : Fin mP) : Path := pullPath rc.vInv rc.eInv
    ((P_paths φ i).subpath (bX0 φ i) ((P_paths φ i).verts.length - 1 - bY0 φ i))
  have hmem_P : ∀ φ (i : Fin mP) (u : ℕ), u ∈ (P_sub φ i).verts →
      rc.emb.vEmb u ∈ (P_paths φ i).verts := by
    intro φ i u hu
    have h1 : rc.emb.vEmb u ∈ (rc.emb.pushPath (P_sub φ i)).verts := List.mem_map_of_mem hu
    rw [(hcrop_P φ i).2.2.2.2.2.2.2.1] at h1
    have hlen1 := (hcrop_P φ i).1
    obtain ⟨q, _, _, hq, heq⟩ := (Path.mem_subpath_verts_iff (by wr_omega) (by wr_omega) _).mp h1
    exact heq ▸ List.getElem_mem hq
  -- 3. The order of each family, and its transaction.
  have hAll_disjA :
      let all : List Path := List.ofFn (radX₀ 0) ++ List.ofFn (radX₀ 1) ++
        (List.ofFn (radY₀ 0)).reverse ++ List.ofFn (letterHG2A radY₀ radG)
      ∀ a b : Fin all.length, a ≠ b → Disjoint {v | v ∈ all[a].verts} {v | v ∈ all[b].verts} :=
    letter_disj_of_eq (letterHandle_allA_eq radX₀ radY₀ radG) hAll_disj
  have hAll_cycA :
      let all : List Path := List.ofFn (radX₀ 0) ++ List.ofFn (radX₀ 1) ++
        (List.ofFn (radY₀ 0)).reverse ++ List.ofFn (letterHG2A radY₀ radG)
      CyclicSublist (all.map Path.first) S.sites := by
    intro all
    rw [show all = letterHandleAll radX₀ radY₀ radG from letterHandle_allA_eq radX₀ radY₀ radG]
    exact hAll_cyc
  have hAll_disjB :
      let all : List Path := List.ofFn (radX₀ 1) ++ List.ofFn (letterHG1B radY₀) ++
        (List.ofFn (radY₀ 1)).reverse ++ List.ofFn (letterHG2B radX₀ radG)
      ∀ a b : Fin all.length, a ≠ b → Disjoint {v | v ∈ all[a].verts} {v | v ∈ all[b].verts} :=
    letter_disj_of_eq (letterHandle_allB_eq radX₀ radY₀ radG) (letter_disj_rotate hAll_disj mP)
  have hAll_cycB :
      let all : List Path := List.ofFn (radX₀ 1) ++ List.ofFn (letterHG1B radY₀) ++
        (List.ofFn (radY₀ 1)).reverse ++ List.ofFn (letterHG2B radX₀ radG)
      CyclicSublist (all.map Path.first) S.sites := by
    intro all
    rw [show all = (letterHandleAll radX₀ radY₀ radG).rotate mP from
      letterHandle_allB_eq radX₀ radY₀ radG, List.map_rotate]
    exact hAll_cyc.rotate mP
  have hG2A_orth : ∀ j : Fin (mP + g), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C
      (letterHG2A radY₀ radG j) := by
    intro j
    unfold letterHG2A
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]
      exact hY_orth 1 _
    · rw [Fin.append_right]
      exact hG_orth i
  have hG2B_orth : ∀ j : Fin (g + mP), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C
      (letterHG2B radX₀ radG j) := by
    intro j
    unfold letterHG2B
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]
      exact hG_orth i
    · rw [Fin.append_right]
      exact hX_orth 0 _
  have hordA := letterPlanarOrd_exists T hS hR hCyl arcChoice hs hN g' rc hmP2 (radX₀ 0)
    (radY₀ 0) (radX₀ 1) (letterHG2A radY₀ radG) (hX_orth 0) (hY_orth 0) (hX_orth 1) hG2A_orth
    hAll_disjA hAll_cycA (bX0 0) (bY0 0) (hbX0 0) (hbY0 0) (hbX0_Ω 0) (hbY0_Ω 0)
  have hordB := letterPlanarOrd_exists T hS hR hCyl arcChoice hs hN g' rc hmP2 (radX₀ 1)
    (radY₀ 1) (letterHG1B radY₀) (letterHG2B radX₀ radG) (hX_orth 1) (hY_orth 1)
    (fun j => hY_orth 0 _) hG2B_orth hAll_disjB hAll_cycB (bX0 1) (bY0 1) (hbX0 1) (hbY0 1)
    (hbX0_Ω 1) (hbY0_Ω 1)
  obtain ⟨⟨rotA, loA, hiA, hhiA, hcontA⟩, hidxA, hXsegA, hYsegA, hdisjA, hsubA, hcycA, hxsA,
    hysA⟩ := id hordA
  obtain ⟨⟨rotB, loB, hiB, hhiB, hcontB⟩, hidxB, hXsegB, hYsegB, hdisjB, hsubB, hcycB, hxsB,
    hysB⟩ := id hordB
  have htxA := letterPlanar_tx rc hL_pos hN_off hmP_pos (P_paths 0) (radX₀ 0) (radY₀ 0) (bX0 0)
    (bY0 0) (hbX0 0) (hbY0 0) (P_sub 0) (fun i => (hcrop_P 0 i).1)
    (fun i => (hcrop_P 0 i).2.2.2.1) (fun i => (hcrop_P 0 i).2.2.2.2.1)
    (fun i => (hcrop_P 0 i).2.2.2.2.2.1) (fun i => (hcrop_P 0 i).2.2.2.2.2.2.1)
    (fun i => (hcrop_P 0 i).2.2.2.2.2.2.2.1) (fun i => (hcrop_P 0 i).2.2.2.2.2.2.2.2)
    (fun i j hij => hP_disj 0 0 i j (Or.inr hij)) hXsegA hYsegA hdisjA hcycA hxsA hysA
  have htxB := letterPlanar_tx rc hL_pos hN_off hmP_pos (P_paths 1) (radX₀ 1) (radY₀ 1) (bX0 1)
    (bY0 1) (hbX0 1) (hbY0 1) (P_sub 1) (fun i => (hcrop_P 1 i).1)
    (fun i => (hcrop_P 1 i).2.2.2.1) (fun i => (hcrop_P 1 i).2.2.2.2.1)
    (fun i => (hcrop_P 1 i).2.2.2.2.2.1) (fun i => (hcrop_P 1 i).2.2.2.2.2.2.1)
    (fun i => (hcrop_P 1 i).2.2.2.2.2.2.2.1) (fun i => (hcrop_P 1 i).2.2.2.2.2.2.2.2)
    (fun i j hij => hP_disj 1 1 i j (Or.inr hij)) hXsegB hYsegB hdisjB hcycB hxsB hysB
  -- 4. The boundaries of the two families are disjoint.
  let x0A := (radX₀ 0 ⟨0, hmP_pos⟩).verts[bX0 0 ⟨0, hmP_pos⟩]'(Nat.lt_of_succ_lt (hbX0 0 _))
  let x0B := (radX₀ 1 ⟨0, hmP_pos⟩).verts[bX0 1 ⟨0, hmP_pos⟩]'(Nat.lt_of_succ_lt (hbX0 1 _))
  let LA := rc.Ω_g.rotate (rc.Ω_g.idxOf x0A)
  have hallA := letterHandle_allA_eq radX₀ radY₀ radG
  have hK : mP + mP + mP + (mP + g) = 4 * mP + g := by wr_omega
  have hlt : ∀ {t₁ t₂ : ℕ} {R₁ R₂ : Path} (h1 : 0 < t₁) (h12 : t₁ < t₂) (h2 : t₂ < 4 * mP + g)
      (_e₁ : (letterHandleAll radX₀ radY₀ radG)[t₁]'(by rw [letterHandleAll_length]; wr_omega) = R₁)
      (_e₂ : (letterHandleAll radX₀ radY₀ radG)[t₂]'(by rw [letterHandleAll_length]; wr_omega) = R₂)
      {v₁ v₂ : ℕ}, v₁ ∈ R₁.verts → v₁ ∈ rc.Ω_g → v₂ ∈ R₂.verts → v₂ ∈ rc.Ω_g →
      LA.idxOf v₁ < LA.idxOf v₂ := by
    intro t₁ t₂ R₁ R₂ h1 h12 h2 e₁ e₂ v₁ v₂ hv₁ hv₁Ω hv₂ hv₂Ω
    subst e₁ e₂
    refine letter_LΩ_lt rc (fun t : Fin (mP + mP + mP + (mP + g)) =>
        (letterHandleAll radX₀ radY₀ radG)[t.1]'(by rw [letterHandleAll_length]; wr_omega))
      (rot := rotA) hhiA ?_ (t₀ := ⟨0, by wr_omega⟩) (t₁ := ⟨t₁, by wr_omega⟩) (t₂ := ⟨t₂, by wr_omega⟩)
      (Fin.mk_lt_mk.mpr h1) (Fin.mk_lt_mk.mpr h12) ?_ (hbX0_Ω 0 ⟨0, hmP_pos⟩) hv₁ hv₁Ω hv₂ hv₂Ω
    · intro t v
      have := hcontA t v
      rwa [List.getElem_of_eq hallA] at this
    · have e := letterHandleAll_getX0 (radX₀ := radX₀) (radY₀ := radY₀) (radG := radG)
        ⟨0, hmP_pos⟩
      simp only at e ⊢
      rw [e]
      exact List.getElem_mem _
  have c1 := hlt (by dsimp only; wr_omega) (by dsimp only; wr_omega) (by dsimp only; wr_omega)
    (letterHandleAll_getX0 ⟨mP - 1, by wr_omega⟩) (letterHandleAll_getX1 ⟨0, hmP_pos⟩)
    (List.getElem_mem _) (hbX0_Ω 0 _) (List.getElem_mem _) (hbX0_Ω 1 _)
  have c2 := hlt (by dsimp only; wr_omega) (by dsimp only; wr_omega) (by dsimp only; wr_omega)
    (letterHandleAll_getX1 ⟨0, hmP_pos⟩) (letterHandleAll_getX1 ⟨mP - 1, by wr_omega⟩)
    (List.getElem_mem _) (hbX0_Ω 1 _) (List.getElem_mem _) (hbX0_Ω 1 _)
  have c3 := hlt (by dsimp only; wr_omega) (by dsimp only; wr_omega) (by dsimp only; wr_omega)
    (letterHandleAll_getX1 ⟨mP - 1, by wr_omega⟩) (letterHandleAll_getY0 ⟨mP - 1, by wr_omega⟩)
    (List.getElem_mem _) (hbX0_Ω 1 _) (List.getElem_mem _) (hbY0_Ω 0 _)
  have c4 := hlt (by dsimp only; wr_omega) (by dsimp only; wr_omega) (by dsimp only; wr_omega)
    (letterHandleAll_getY0 ⟨mP - 1, by wr_omega⟩) (letterHandleAll_getY0 ⟨0, hmP_pos⟩)
    (List.getElem_mem _) (hbY0_Ω 0 _) (List.getElem_mem _) (hbY0_Ω 0 _)
  have c5 := hlt (by dsimp only; wr_omega) (by dsimp only; wr_omega) (by dsimp only; wr_omega)
    (letterHandleAll_getY0 ⟨0, hmP_pos⟩) (letterHandleAll_getY1 ⟨mP - 1, by wr_omega⟩)
    (List.getElem_mem _) (hbY0_Ω 0 _) (List.getElem_mem _) (hbY0_Ω 1 _)
  have c6 := hlt (by dsimp only; wr_omega) (by dsimp only; wr_omega) (by dsimp only; wr_omega)
    (letterHandleAll_getY1 ⟨mP - 1, by wr_omega⟩) (letterHandleAll_getY1 ⟨0, hmP_pos⟩)
    (List.getElem_mem _) (hbY0_Ω 1 _) (List.getElem_mem _) (hbY0_Ω 1 _)
  have hx0A_Ω : x0A ∈ rc.Ω_g := hbX0_Ω 0 _
  have hx0B_Ω : x0B ∈ rc.Ω_g := hbX0_Ω 1 _
  have hLB : rc.Ω_g.rotate (rc.Ω_g.idxOf x0B) = LA.rotate (LA.idxOf x0B) :=
    letter_rotate_idxOf_trans rc.hΩ_nd hx0A_Ω hx0B_Ω
  have hLA_nd : LA.Nodup := List.nodup_rotate.mpr rc.hΩ_nd
  have hmemLA : ∀ {v}, v ∈ rc.Ω_g → v ∈ LA := fun h => List.mem_rotate.mpr h
  have hΩX : ∀ φ v, v ∈ letterPlanarX rc hmP2 (radX₀ φ) (bX0 φ) (hbX0 φ) → v ∈ rc.Ω_g :=
    fun φ v hv => List.mem_rotate.mp (List.mem_of_mem_take hv)
  have hΩY : ∀ φ v, v ∈ letterPlanarY rc hmP2 (radX₀ φ) (radY₀ φ) (bX0 φ) (bY0 φ) (hbX0 φ)
      (hbY0 φ) → v ∈ rc.Ω_g :=
    fun φ v hv => List.mem_rotate.mp (List.mem_of_mem_drop (List.mem_of_mem_take hv))
  have hbanks : Disjoint
      {v | v ∈ (letterPlanarX rc hmP2 (radX₀ 0) (bX0 0) (hbX0 0)).map rc.vInv ∨
        v ∈ (letterPlanarY rc hmP2 (radX₀ 0) (radY₀ 0) (bX0 0) (bY0 0) (hbX0 0) (hbY0 0)).map
          rc.vInv}
      {v | v ∈ (letterPlanarX rc hmP2 (radX₀ 1) (bX0 1) (hbX0 1)).map rc.vInv ∨
        v ∈ (letterPlanarY rc hmP2 (radX₀ 1) (radY₀ 1) (bX0 1) (bY0 1) (hbX0 1) (hbY0 1)).map
          rc.vInv} := by
    rw [Set.disjoint_left]
    intro w hwA hwB
    simp only [Set.mem_ofPred_eq, List.mem_map] at hwA hwB
    obtain ⟨a, ha, haw⟩ : ∃ a, (a ∈ letterPlanarX rc hmP2 (radX₀ 0) (bX0 0) (hbX0 0) ∨
        a ∈ letterPlanarY rc hmP2 (radX₀ 0) (radY₀ 0) (bX0 0) (bY0 0) (hbX0 0) (hbY0 0)) ∧
        rc.vInv a = w := by
      rcases hwA with ⟨a, ha, h⟩ | ⟨a, ha, h⟩
      exacts [⟨a, Or.inl ha, h⟩, ⟨a, Or.inr ha, h⟩]
    obtain ⟨b, hb, hbw⟩ : ∃ b, (b ∈ letterPlanarX rc hmP2 (radX₀ 1) (bX0 1) (hbX0 1) ∨
        b ∈ letterPlanarY rc hmP2 (radX₀ 1) (radY₀ 1) (bX0 1) (bY0 1) (hbX0 1) (hbY0 1)) ∧
        rc.vInv b = w := by
      rcases hwB with ⟨b, hb, h⟩ | ⟨b, hb, h⟩
      exacts [⟨b, Or.inl hb, h⟩, ⟨b, Or.inr hb, h⟩]
    have haΩ : a ∈ rc.Ω_g := ha.elim (hΩX 0 a) (hΩY 0 a)
    have hbΩ : b ∈ rc.Ω_g := hb.elim (hΩX 1 b) (hΩY 1 b)
    have hab := letter_vInv_inj_Ω rc haΩ hbΩ (haw.trans hbw.symm)
    subst hab
    exact letter_four_banks_disj hLA_nd (hmemLA hx0B_Ω) (hmemLA (hbX0_Ω 1 _))
      (hmemLA (hbY0_Ω 1 _)) (hmemLA (hbY0_Ω 1 _)) c1 c2.le c3 c4.le c5 c6.le hLB ha hb
  -- 5. The cut paths of the two families are disjoint.
  have hPdisj : ∀ q₁ ∈ List.ofFn (P_sub 0), ∀ q₂ ∈ List.ofFn (P_sub 1),
      Disjoint {v | v ∈ q₁.verts} {v | v ∈ q₂.verts} := by
    intro q₁ hq₁ q₂ hq₂
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq₁
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq₂
    exact Set.disjoint_left.mpr fun u h1 h2 =>
      Set.disjoint_left.mp (hP_disj 0 1 i j (Or.inl (by decide))) (hmem_P 0 i u h1)
        (hmem_P 1 j u h2)
  exact ⟨{
    hbX0 := hbX0, hbY0 := hbY0, hbX0_Ω := hbX0_Ω, hbY0_Ω := hbY0_Ω
    hbX0_Cg := hbX0_Cg, hbY0_Cg := hbY0_Cg
    hcrop_P := fun φ i => ⟨(hcrop_P φ i).1, (hcrop_P φ i).2.1, (hcrop_P φ i).2.2.1,
      (hcrop_P φ i).2.2.2.1, (hcrop_P φ i).2.2.2.2.1, (hcrop_P φ i).2.2.2.2.2.1,
      (hcrop_P φ i).2.2.2.2.2.2.1, (hcrop_P φ i).2.2.2.2.2.2.2.1⟩
    rot_g := rotA
    lo_g := fun t => loA (Fin.cast hK.symm t)
    hi_g := fun t => hiA (Fin.cast hK.symm t)
    hhi_g := fun t₁ t₂ h => hhiA _ _ h
    hcont_g := fun t v => by
      have := hcontA (Fin.cast hK.symm t) v
      rwa [List.getElem_of_eq hallA] at this
    hmP_pos := hmP_pos
    hmP2 := hmP2
    hordA := hordA
    hordB := hordB
    rotA := rotA, loA := loA, hiA := hiA, hhiA := hhiA, hcontA := hcontA
    rotB := rotB, loB := loB, hiB := hiB, hhiB := hhiB, hcontB := hcontB
    hbanks := hbanks
    hOT := Fin.forall_fin_two.mpr ⟨htxA.1, htxB.1⟩
    hP_first := Fin.forall_fin_two.mpr ⟨htxA.2.1, htxB.2.1⟩
    hP_last := Fin.forall_fin_two.mpr ⟨htxA.2.2.1, htxB.2.2.1⟩
    hP_Xsub := Fin.forall_fin_two.mpr ⟨htxA.2.2.2, htxB.2.2.2⟩
    hP_disj := hPdisj }⟩

/-- **The restriction of a handle and its two strips exist**. This is `runPlanarStripExtract_full`
(`Lemma107PlanarCrop`) for the two families at once. The cycle restriction comes from
`cropAtRing_exists_full`, the restriction point of a radial path is its last place on `Ω_g`
(`cropOrthogonalRadialAtRing`), the rest of the restriction from `letterHandleCrop_of_rc`, and the
two strips from `wall_lemma_10_6_two_strip` (`letter_handle_strip_post`). `LetterHandleRun.ofStrips`
puts them together. -/
theorem runLetterHandle {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s p n c : ℕ} (hp : 5 ≤ p) (hn : 10 ≤ n) (hs : 0 < s)
    {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (hc_room : c + wallBandStepD p * n < s)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph)
    {mP g : ℕ} (hmP : wallBandStepD p * n ≤ mP)
    (P_paths : Fin 2 → Fin mP → Path) (radX₀ radY₀ : Fin 2 → Fin mP → Path)
    (radG : Fin g → Path)
    (hX_orth : ∀ φ (i : Fin mP), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radX₀ φ i))
    (hY_orth : ∀ φ (i : Fin mP), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radY₀ φ i))
    (hG_orth : ∀ j : Fin g, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG j))
    (hAll_disj : ∀ a b : Fin (letterHandleAll radX₀ radY₀ radG).length, a ≠ b →
      Disjoint {v | v ∈ (letterHandleAll radX₀ radY₀ radG)[a].verts}
        {v | v ∈ (letterHandleAll radX₀ radY₀ radG)[b].verts})
    (hAll_cyc : CyclicSublist ((letterHandleAll radX₀ radY₀ radG).map Path.first) S.sites)
    {kR : ℕ} (L_crop : List Path) (R_crop : Fin kR → Path)
    (hL_path : ∀ q ∈ L_crop, q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hL_disj : ∀ i j : Fin L_crop.length, i ≠ j →
      Disjoint {v | v ∈ L_crop[i].verts} {v | v ∈ L_crop[j].verts})
    (hR_orth : ∀ r : Fin kR, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (R_crop r))
    (hR_disj : ∀ r₁ r₂ : Fin kR, r₁ ≠ r₂ →
      Disjoint {v | v ∈ (R_crop r₁).verts} {v | v ∈ (R_crop r₂).verts})
    (hcot : IsCoterminal L_crop (List.ofFn R_crop)
      (T.outerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨c, bandStep_c_lt hn hc_room⟩)
          (hN.avoids_center ⟨c, bandStep_c_lt hn hc_room⟩))))
    (hP_in_crop : ∀ φ (i : Fin mP), P_paths φ i ∈ L_crop ∧
      ∃ a b : Fin kR, a ≠ b ∧ R_crop a = radX₀ φ i ∧ R_crop b = radY₀ φ i ∧
        (P_paths φ i).first = (radX₀ φ i).first ∧ (P_paths φ i).last = (radY₀ φ i).first)
    (hP_disj : ∀ φ ψ (i j : Fin mP), (φ ≠ ψ ∨ i ≠ j) →
      Disjoint {v | v ∈ (P_paths φ i).verts} {v | v ∈ (P_paths ψ j).verts}) :
    Nonempty (LetterHandleRun T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG) := by
  classical
  let g' : Fin s := ⟨c + Wall.lemma106L p + 1, bandStep_g_lt hn hc_room⟩
  have hg_pos : 0 < g'.1 := by dsimp only [g']; wr_omega
  obtain ⟨rc, hrc_node, hrc_rings⟩ := cropAtRing_exists_full T hR hCyl arcChoice hN g'
  have hlast : ∀ {P : Path}, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C P →
      ∃ (b : ℕ) (hb : b < P.verts.length), P.verts[b]'hb ∈ rc.Ω_g ∧
        ∀ k (hk : k < P.verts.length), b < k → P.verts[k]'hk ∉ rc.Ω_g := fun hP =>
    let ⟨b, hb, h1, _, h3, _⟩ :=
      cropOrthogonalRadialAtRing T hR hCyl arcChoice hs hN g' hg_pos rc hP
    ⟨b, hb, h1, fun k hk hlt => (h3 k hk hlt).2⟩
  choose bX0 hbX0 hbX0_Ω hbX0_last using fun φ i => hlast (hX_orth φ i)
  choose bY0 hbY0 hbY0_Ω hbY0_last using fun φ i => hlast (hY_orth φ i)
  obtain ⟨cr⟩ := letterHandleCrop_of_rc T hS hR hCyl arcChoice hn hs hN hc_room hmP P_paths radX₀
    radY₀ radG hX_orth hY_orth hG_orth hAll_disj hAll_cyc L_crop R_crop hL_path hL_disj hR_orth
    hR_disj hcot hP_in_crop hP_disj rc bX0 bY0 hbX0 hbY0 hbX0_Ω hbY0_Ω hbX0_last hbY0_last
  have hmP_ge : 8 * Wall.lemma106A p * n ≤ mP := by
    have h1 := bandStepD_ge_8a Wall.lemma106A Wall.lemma106L p
    have h2 : (8 * Wall.lemma106A p) * n ≤ wallBandStepD p * n := Nat.mul_le_mul_right n h1
    wr_omega
  have horder : ∀ φ, Wall.lemma106A p * (8 * n) ≤
      (letterCropTx rc (P_paths φ) (bX0 φ) (bY0 φ)).paths.length := fun φ => by
    rw [letterCropTx_length, Nat.mul_left_comm, ← Nat.mul_assoc]
    exact hmP_ge
  obtain ⟨Z_g, sel₁, sel₂, st₁, st₂, hpost⟩ := letter_handle_strip_post rc.T_g rc.hS_g rc.hR_g
    rc.hCyl_g rc.arcChoice_g hp (bandStep_8n_ge2 hn) (letterBandRings_isNest hn hc_room rc)
    (cr.hOT 0) (cr.hOT 1) (horder 0) (horder 1) (cr.hP_first 0) (cr.hP_last 0) (cr.hP_Xsub 0)
    (cr.hP_first 1) (cr.hP_last 1) (cr.hP_Xsub 1) cr.hP_disj cr.hbanks
    (fun hm => hnoKp (societyEmbed_hasMinor rc.emb hm))
  exact ⟨LetterHandleRun.ofStrips cr hrc_node hrc_rings hpost⟩

end Run

end

end MinorDecomp
