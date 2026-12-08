module

public import MinorDecomp.Nest.LetterHandleHostSkel
public import MinorDecomp.Nest.Lemma107BandSides
import MinorDecomp.Nest.LetterCrossHostNodes
import all MinorDecomp.Nest.Lemma107LetterOfChords
import all MinorDecomp.Nest.Lemma107LetterRingCells
import MinorDecomp.Wram.FastArithHook

/-!
# Node unpacking and face-label memberships for the handle host (Lemma 10.7)

Given `I : LetterHandleHostInput S Z Vout Eout sph`, this file unpacks `I.X : LetterChordRing 8`
and `sph` (`sph_fOut_simple`, `sph_cell_ne_fOut`, `sph_isNode_imp`, `sph_isNode_of_piece`,
`sph_cell_src`, `keptA_mem_sph`, `keptRA_mem_sph`, `keptRB_mem_sph`) and proves the basic
membership lemmas for the four skeleton faces (`fOuterLabs`, `fRect1Labs`, `fRect2Labs`, `fOpenLabs`),
`skelLabs`, `Ωa`, `ΩA`, `ΩB`, and `ft`.
-/

namespace MinorDecomp.HandleHost

@[expose] public section

variable {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n}
  (I : LetterHandleHostInput S Z Vout Eout sph)

/-! ## Kept-cell predicates and unpacking of `I.X : LetterChordRing 8` and `sph` -/

/-- A cell of `I.Ma` is kept if both of its faces lie on the kept side of one of `W1, W2, W3, W4`. -/
def IsKeptA (k : Fin I.Ma.cells.length) : Prop :=
  (onChosenSide I.Ma.M.toMap I.W1.C I.W1.side (I.Ma.refs k).faceA ∧
    onChosenSide I.Ma.M.toMap I.W1.C I.W1.side (I.Ma.refs k).faceB) ∨
  (onChosenSide I.Ma.M.toMap I.W2.C I.W2.side (I.Ma.refs k).faceA ∧
    onChosenSide I.Ma.M.toMap I.W2.C I.W2.side (I.Ma.refs k).faceB) ∨
  (onChosenSide I.Ma.M.toMap I.W3.C I.W3.side (I.Ma.refs k).faceA ∧
    onChosenSide I.Ma.M.toMap I.W3.C I.W3.side (I.Ma.refs k).faceB) ∨
  (onChosenSide I.Ma.M.toMap I.W4.C I.W4.side (I.Ma.refs k).faceA ∧
    onChosenSide I.Ma.M.toMap I.W4.C I.W4.side (I.Ma.refs k).faceB)

/-- A cell of `I.MA` is kept if both of its faces lie on the kept side of `SA1` or `SA2`. -/
def IsKeptRA (k : Fin I.MA.cells.length) : Prop :=
  (onChosenSide I.MA.M.toMap I.SA1.C I.SA1.side (I.MA.refs k).faceA ∧
    onChosenSide I.MA.M.toMap I.SA1.C I.SA1.side (I.MA.refs k).faceB) ∨
  (onChosenSide I.MA.M.toMap I.SA2.C I.SA2.side (I.MA.refs k).faceA ∧
    onChosenSide I.MA.M.toMap I.SA2.C I.SA2.side (I.MA.refs k).faceB)

/-- A cell of `I.MB` is kept if both of its faces lie on the kept side of `SB1` or `SB2`. -/
def IsKeptRB (k : Fin I.MB.cells.length) : Prop :=
  (onChosenSide I.MB.M.toMap I.SB1.C I.SB1.side (I.MB.refs k).faceA ∧
    onChosenSide I.MB.M.toMap I.SB1.C I.SB1.side (I.MB.refs k).faceB) ∨
  (onChosenSide I.MB.M.toMap I.SB2.C I.SB2.side (I.MB.refs k).faceA ∧
    onChosenSide I.MB.M.toMap I.SB2.C I.SB2.side (I.MB.refs k).faceB)

private theorem ring_B_node_in_piece {k : ℕ} (X : LetterChordRing k) {v : ℕ}
    (hv : X.B.IsNode v) : ∃ i : Fin k, (X.ch i).piece.IsNode v := by
  obtain ⟨z, hlz⟩ := hv
  obtain ⟨j, hj⟩ := X.hfs_cover z
  have hfrom_q : ∀ (l : Fin (k + 2)) (w : Fin X.B.F), 2 ≤ l.1 → X.B.SameFace (X.fs l) w →
      X.B.lab w = some v → ∃ i : Fin k, (X.ch i).piece.IsNode v := fun l w hl2 hlw hlab => by
    let i : Fin k := ⟨l.1 - 2, by wr_omega⟩
    have hl_eq : l = ⟨i.1 + 2, by wr_omega⟩ := Fin.ext (by simp [i]; wr_omega)
    have hmem : some v ∈ X.B.faceLabs (X.fs ⟨i.1 + 2, by wr_omega⟩) :=
      mem_faceLabs_of_sameFace X.hB (hl_eq ▸ hlw) hlab
    rw [← X.hg_labs i] at hmem
    obtain ⟨u, _, hlu⟩ := exists_flag_of_mem_faceLabs hmem
    exact ⟨i, u, hlu⟩
  by_cases hj2 : 2 ≤ j.1
  · exact hfrom_q j z hj2 hj hlz
  · have hlt2 : X.B.lab (X.B.t2 z) = some v := (X.hB.2.1 z).2.trans hlz
    obtain ⟨l, hl⟩ := X.hfs_cover (X.B.t2 z)
    have hl_ge2 : 2 ≤ l.1 := by
      have hj01 : j = 0 ∨ j = 1 := by
        rcases Nat.eq_zero_or_pos j.1 with h0 | hpos
        · exact Or.inl (Fin.ext (by simp [h0]))
        · exact Or.inr (Fin.ext (by change j.1 = 1 % (k + 2); rw [Nat.mod_eq_of_lt (by wr_omega)]; wr_omega))
      by_contra hnot
      have hl01 : l = 0 ∨ l = 1 := by
        rcases Nat.eq_zero_or_pos l.1 with h0 | hpos
        · exact Or.inl (Fin.ext (by simp [h0]))
        · exact Or.inr (Fin.ext (by change l.1 = 1 % (k + 2); rw [Nat.mod_eq_of_lt (by wr_omega)]; wr_omega))
      rcases hj01 with rfl | rfl <;> rcases hl01 with rfl | rfl
      · exact (X.hfs_simple 0).1 z hj hl
      · exact X.hOT z hj hl
      · exact X.hOT (X.B.t2 z) hl (by rw [X.hB.1.t2_t2]; exact hj)
      · exact (X.hfs_simple 1).1 z hj hl
    exact hfrom_q l (X.B.t2 z) hl_ge2 hl hlt2

private theorem unpack_X_sph_core
    {MaM MAM MBM : NodeMap} {fa : Fin MaM.F} {fA : Fin MAM.F} {fB : Fin MBM.F}
    {Ωa ΩA ΩB : List ℕ}
    {W1 W2 W3 W4 : LetterChord MaM fa Ωa}
    {SA1 SA2 : LetterChord MAM fA ΩA}
    {SB1 SB2 : LetterChord MBM fB ΩB}
    {ca cA cB : List Cell}
    {ra : ∀ t : Fin ca.length, CellRefinement MaM ca[t]}
    {rA : ∀ t : Fin cA.length, CellRefinement MAM cA[t]}
    {rB : ∀ t : Fin cB.length, CellRefinement MBM cB[t]}
    (X : LetterChordRing 8)
    (hMs : X.Ms = letterHandle8 MaM MAM MBM)
    (hΩ : X.Ω = letterHandle8 Ωa ΩA ΩB)
    (hf : HEq X.f (letterHandleF fa fA fB))
    (hch : HEq X.ch (letterHandleCh W1 SB1 W4 SA1 W3 SB2 W2 SA2))
    (hcs : X.cs = letterHandle8 ca cA cB)
    (hrefs : HEq X.refs (letterHandleRefs ra rA rB))
    {G : Graph} {n : ℕ} (sph : BandSphere G n)
    (hsM : sph.M = X.toRing.fin.A)
    (hsfo : HEq sph.fOpen X.toRing.fo)
    (hsft : HEq sph.fOut X.toRing.ft)
    (hscs : sph.cells = X.cells)
    (hsrefs : HEq sph.refs X.cellRefs) :
    sph.M.IsSimpleFace sph.fOut ∧
    (∀ t : Fin sph.cells.length,
      ¬ sph.M.SameFace sph.fOut (sph.refs t).faceA ∧
      ¬ sph.M.SameFace sph.fOut (sph.refs t).faceB) ∧
    (∀ v, sph.M.IsNode v ↔
      W1.piece.IsNode v ∨ SB1.piece.IsNode v ∨ W4.piece.IsNode v ∨ SA1.piece.IsNode v ∨
      W3.piece.IsNode v ∨ SB2.piece.IsNode v ∨ W2.piece.IsNode v ∨ SA2.piece.IsNode v) ∧
    (∀ t : Fin sph.cells.length,
      (∃ k : Fin ca.length,
        ((onChosenSide MaM.toMap W1.C W1.side (ra k).faceA ∧ onChosenSide MaM.toMap W1.C W1.side (ra k).faceB) ∨
         (onChosenSide MaM.toMap W2.C W2.side (ra k).faceA ∧ onChosenSide MaM.toMap W2.C W2.side (ra k).faceB) ∨
         (onChosenSide MaM.toMap W3.C W3.side (ra k).faceA ∧ onChosenSide MaM.toMap W3.C W3.side (ra k).faceB) ∨
         (onChosenSide MaM.toMap W4.C W4.side (ra k).faceA ∧ onChosenSide MaM.toMap W4.C W4.side (ra k).faceB)) ∧
        sph.cells[t] = ca[k]) ∨
      (∃ k : Fin cA.length,
        ((onChosenSide MAM.toMap SA1.C SA1.side (rA k).faceA ∧ onChosenSide MAM.toMap SA1.C SA1.side (rA k).faceB) ∨
         (onChosenSide MAM.toMap SA2.C SA2.side (rA k).faceA ∧ onChosenSide MAM.toMap SA2.C SA2.side (rA k).faceB)) ∧
        sph.cells[t] = cA[k]) ∨
      (∃ k : Fin cB.length,
        ((onChosenSide MBM.toMap SB1.C SB1.side (rB k).faceA ∧ onChosenSide MBM.toMap SB1.C SB1.side (rB k).faceB) ∨
         (onChosenSide MBM.toMap SB2.C SB2.side (rB k).faceA ∧ onChosenSide MBM.toMap SB2.C SB2.side (rB k).faceB)) ∧
        sph.cells[t] = cB[k])) ∧
    (∀ k : Fin ca.length,
      ((onChosenSide MaM.toMap W1.C W1.side (ra k).faceA ∧ onChosenSide MaM.toMap W1.C W1.side (ra k).faceB) ∨
       (onChosenSide MaM.toMap W2.C W2.side (ra k).faceA ∧ onChosenSide MaM.toMap W2.C W2.side (ra k).faceB) ∨
       (onChosenSide MaM.toMap W3.C W3.side (ra k).faceA ∧ onChosenSide MaM.toMap W3.C W3.side (ra k).faceB) ∨
       (onChosenSide MaM.toMap W4.C W4.side (ra k).faceA ∧ onChosenSide MaM.toMap W4.C W4.side (ra k).faceB)) →
      ∃ t : Fin sph.cells.length, sph.cells[t] = ca[k]) ∧
    (∀ k : Fin cA.length,
      ((onChosenSide MAM.toMap SA1.C SA1.side (rA k).faceA ∧ onChosenSide MAM.toMap SA1.C SA1.side (rA k).faceB) ∨
       (onChosenSide MAM.toMap SA2.C SA2.side (rA k).faceA ∧ onChosenSide MAM.toMap SA2.C SA2.side (rA k).faceB)) →
      ∃ t : Fin sph.cells.length, sph.cells[t] = cA[k]) ∧
    (∀ k : Fin cB.length,
      ((onChosenSide MBM.toMap SB1.C SB1.side (rB k).faceA ∧ onChosenSide MBM.toMap SB1.C SB1.side (rB k).faceB) ∨
       (onChosenSide MBM.toMap SB2.C SB2.side (rB k).faceA ∧ onChosenSide MBM.toMap SB2.C SB2.side (rB k).faceB)) →
      ∃ t : Fin sph.cells.length, sph.cells[t] = cB[k]) := by
  cases X
  dsimp only at hMs hΩ hf hch hcs hrefs
  subst hMs; subst hΩ; subst hf; subst hch; subst hcs; subst hrefs
  cases sph
  dsimp only at hsM hsfo hsft hscs hsrefs
  subst hsM; subst hsfo; subst hsft; subst hscs; subst hsrefs
  wr_set X0 : LetterChordRing 8 := ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only
  have hkept_to_X0 : ∀ (i : Fin 8) (k : Fin (X0.cs i).length),
      onChosenSide (X0.Ms i).toMap (X0.ch i).C (X0.ch i).side (X0.refs i k).faceA ∧
      onChosenSide (X0.Ms i).toMap (X0.ch i).C (X0.ch i).side (X0.refs i k).faceB →
      ∃ t : Fin X0.cells.length, X0.cells[t] = (X0.cs i)[k] := fun i k hk => by
    obtain ⟨j, hj⟩ := letterKeptAt_surj (X0.ch i) (X0.cs i) (X0.refs i) k hk
    have hget : (letterKeptCells (X0.ch i) (X0.cs i) (X0.refs i))[j] = (X0.cs i)[k] :=
      (letterKeptCells_getElem (X0.ch i) (X0.cs i) (X0.refs i) j).trans (by subst hj; rfl)
    have hmem : (X0.cs i)[k] ∈ X0.cells := (mem_letterCells X0.keptCells).mpr
      ⟨i, by change (X0.cs i)[k] ∈ letterKeptCells (X0.ch i) (X0.cs i) (X0.refs i); rw [← hget]; exact List.getElem_mem _⟩
    obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨t, ht⟩, hteq⟩
  refine ⟨X0.toRing.ft_simple, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨i, j, hj, _, _, hA, hB, _⟩ := letterCellRefs_spec X0.lift
      (fun i => (X0.ch i).hM) X0.toRing.fin.valid
      (fun i => letterKeptRefs (X0.ch i) (X0.cs i) (X0.refs i))
      (fun i j => X0.kept_ok i (letterKeptRefs_side (X0.ch i) (X0.cs i) (X0.refs i) j).1)
      (fun i j => X0.kept_ok i (letterKeptRefs_side (X0.ch i) (X0.cs i) (X0.refs i) j).2)
      (fun i x hx => X0.lift_farSide i x hx) t
    have hsA := (letterKeptRefs_side (X0.ch i) (X0.cs i) (X0.refs i) ⟨j, hj⟩).1
    have hsB := (letterKeptRefs_side (X0.ch i) (X0.cs i) (X0.refs i) ⟨j, hj⟩).2
    refine ⟨?_, ?_⟩
    · unfold LetterChordRing.cellRefs; rw [hA]
      exact X0.toRing.lp_ne_ft i (fun h => (X0.ch i).lift_not_bdry hsA (((X0.hg_bdry i).symm).trans h))
    · unfold LetterChordRing.cellRefs; rw [hB]
      exact X0.toRing.lp_ne_ft i (fun h => (X0.ch i).lift_not_bdry hsB (((X0.hg_bdry i).symm).trans h))
  · intro v; constructor
    · intro hv
      have hi : ∃ i : Fin 8, (X0.ch i).piece.IsNode v := by
        rcases (X0.toRing.fin.nodes v).mp hv with hB | ⟨i, _, hp⟩
        · exact ring_B_node_in_piece X0 hB
        · exact ⟨i, hp⟩
      obtain ⟨i, hi⟩ := hi
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr (Or.inl hi))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hi)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi))))))
    · rintro (h | h | h | h | h | h | h | h)
      · exact (X0.toRing.fin.nodes v).mpr (Or.inr ⟨⟨0, by decide⟩, by decide, h⟩)
      · exact (X0.toRing.fin.nodes v).mpr (Or.inr ⟨⟨1, by decide⟩, by decide, h⟩)
      · exact (X0.toRing.fin.nodes v).mpr (Or.inr ⟨⟨2, by decide⟩, by decide, h⟩)
      · exact (X0.toRing.fin.nodes v).mpr (Or.inr ⟨⟨3, by decide⟩, by decide, h⟩)
      · exact (X0.toRing.fin.nodes v).mpr (Or.inr ⟨⟨4, by decide⟩, by decide, h⟩)
      · exact (X0.toRing.fin.nodes v).mpr (Or.inr ⟨⟨5, by decide⟩, by decide, h⟩)
      · exact (X0.toRing.fin.nodes v).mpr (Or.inr ⟨⟨6, by decide⟩, by decide, h⟩)
      · exact (X0.toRing.fin.nodes v).mpr (Or.inr ⟨⟨7, by decide⟩, by decide, h⟩)
  · intro t
    obtain ⟨i, j, hj, _, hcell⟩ := letterCells_pair_spec X0.keptCells t
    have hget := letterKeptCells_getElem (X0.ch i) (X0.cs i) (X0.refs i) ⟨j, hj⟩
    have hside := letterKeptAt_side (X0.ch i) (X0.cs i) (X0.refs i) ⟨j, hj⟩
    fin_cases i
    · exact Or.inl ⟨letterKeptAt W1 ca ra ⟨j, hj⟩, Or.inl hside, hcell.trans hget⟩
    · exact Or.inr (Or.inr ⟨letterKeptAt SB1 cB rB ⟨j, hj⟩, Or.inl hside, hcell.trans hget⟩)
    · exact Or.inl ⟨letterKeptAt W4 ca ra ⟨j, hj⟩, Or.inr (Or.inr (Or.inr hside)), hcell.trans hget⟩
    · exact Or.inr (Or.inl ⟨letterKeptAt SA1 cA rA ⟨j, hj⟩, Or.inl hside, hcell.trans hget⟩)
    · exact Or.inl ⟨letterKeptAt W3 ca ra ⟨j, hj⟩, Or.inr (Or.inr (Or.inl hside)), hcell.trans hget⟩
    · exact Or.inr (Or.inr ⟨letterKeptAt SB2 cB rB ⟨j, hj⟩, Or.inr hside, hcell.trans hget⟩)
    · exact Or.inl ⟨letterKeptAt W2 ca ra ⟨j, hj⟩, Or.inr (Or.inl hside), hcell.trans hget⟩
    · exact Or.inr (Or.inl ⟨letterKeptAt SA2 cA rA ⟨j, hj⟩, Or.inr hside, hcell.trans hget⟩)
  · intro k hk; rcases hk with h | h | h | h
    · exact hkept_to_X0 ⟨0, by decide⟩ k h
    · exact hkept_to_X0 ⟨6, by decide⟩ k h
    · exact hkept_to_X0 ⟨4, by decide⟩ k h
    · exact hkept_to_X0 ⟨2, by decide⟩ k h
  · intro k hk; rcases hk with h | h
    · exact hkept_to_X0 ⟨3, by decide⟩ k h
    · exact hkept_to_X0 ⟨7, by decide⟩ k h
  · intro k hk; rcases hk with h | h
    · exact hkept_to_X0 ⟨1, by decide⟩ k h
    · exact hkept_to_X0 ⟨5, by decide⟩ k h

theorem sph_fOut_simple (I : LetterHandleHostInput S Z Vout Eout sph) :
    sph.M.IsSimpleFace sph.fOut :=
  (unpack_X_sph_core I.X I.X_Ms I.X_Ω I.X_f I.X_ch I.X_cs I.X_refs sph I.sph_M I.sph_fo
    I.sph_ft I.sph_cells I.sph_refs).1

theorem sph_cell_ne_fOut (I : LetterHandleHostInput S Z Vout Eout sph) (t : Fin sph.cells.length) :
    ¬ sph.M.SameFace sph.fOut (sph.refs t).faceA ∧
    ¬ sph.M.SameFace sph.fOut (sph.refs t).faceB :=
  (unpack_X_sph_core I.X I.X_Ms I.X_Ω I.X_f I.X_ch I.X_cs I.X_refs sph I.sph_M I.sph_fo
    I.sph_ft I.sph_cells I.sph_refs).2.1 t

theorem sph_isNode_imp {v : ℕ} (hv : sph.M.IsNode v) :
    I.W1.piece.IsNode v ∨ I.SB1.piece.IsNode v ∨ I.W4.piece.IsNode v ∨ I.SA1.piece.IsNode v ∨
    I.W3.piece.IsNode v ∨ I.SB2.piece.IsNode v ∨ I.W2.piece.IsNode v ∨ I.SA2.piece.IsNode v :=
  ((unpack_X_sph_core I.X I.X_Ms I.X_Ω I.X_f I.X_ch I.X_cs I.X_refs sph I.sph_M I.sph_fo
    I.sph_ft I.sph_cells I.sph_refs).2.2.1 v).mp hv

theorem sph_isNode_of_piece {v : ℕ}
    (hv : I.W1.piece.IsNode v ∨ I.SB1.piece.IsNode v ∨ I.W4.piece.IsNode v ∨ I.SA1.piece.IsNode v ∨
      I.W3.piece.IsNode v ∨ I.SB2.piece.IsNode v ∨ I.W2.piece.IsNode v ∨ I.SA2.piece.IsNode v) :
    sph.M.IsNode v :=
  ((unpack_X_sph_core I.X I.X_Ms I.X_Ω I.X_f I.X_ch I.X_cs I.X_refs sph I.sph_M I.sph_fo
    I.sph_ft I.sph_cells I.sph_refs).2.2.1 v).mpr hv

theorem sph_cell_src (t : Fin sph.cells.length) :
    (∃ k : Fin I.Ma.cells.length, IsKeptA I k ∧ sph.cells[t] = I.Ma.cells[k]) ∨
    (∃ k : Fin I.MA.cells.length, IsKeptRA I k ∧ sph.cells[t] = I.MA.cells[k]) ∨
    (∃ k : Fin I.MB.cells.length, IsKeptRB I k ∧ sph.cells[t] = I.MB.cells[k]) :=
  (unpack_X_sph_core I.X I.X_Ms I.X_Ω I.X_f I.X_ch I.X_cs I.X_refs sph I.sph_M I.sph_fo
    I.sph_ft I.sph_cells I.sph_refs).2.2.2.1 t

theorem keptA_mem_sph {k : Fin I.Ma.cells.length} (hk : IsKeptA I k) :
    ∃ t : Fin sph.cells.length, sph.cells[t] = I.Ma.cells[k] :=
  (unpack_X_sph_core I.X I.X_Ms I.X_Ω I.X_f I.X_ch I.X_cs I.X_refs sph I.sph_M I.sph_fo
    I.sph_ft I.sph_cells I.sph_refs).2.2.2.2.1 k hk

theorem keptRA_mem_sph {k : Fin I.MA.cells.length} (hk : IsKeptRA I k) :
    ∃ t : Fin sph.cells.length, sph.cells[t] = I.MA.cells[k] :=
  (unpack_X_sph_core I.X I.X_Ms I.X_Ω I.X_f I.X_ch I.X_cs I.X_refs sph I.sph_M I.sph_fo
    I.sph_ft I.sph_cells I.sph_refs).2.2.2.2.2.1 k hk

theorem keptRB_mem_sph {k : Fin I.MB.cells.length} (hk : IsKeptRB I k) :
    ∃ t : Fin sph.cells.length, sph.cells[t] = I.MB.cells[k] :=
  (unpack_X_sph_core I.X I.X_Ms I.X_Ω I.X_f I.X_ch I.X_cs I.X_refs sph I.sph_M I.sph_fo
    I.sph_ft I.sph_cells I.sph_refs).2.2.2.2.2.2 k hk

/-! ## Basic membership helpers for skeleton faces, boundaries, and `ft` -/

def skelLabs : List ℕ :=
  [c0 I, c1 I, c2 I, c3 I, c4 I, c5 I, c6 I, c7 I] ++
    sX1 I ++ sG1 I ++ sX2 I ++ sG2 I ++ sY1 I ++ sG3 I ++ sY2 I ++ sG4 I ++
    sR1 I ++ sL1 I ++ sR2 I ++ sL2 I

def fOuterLabs : List ℕ :=
  [c0 I] ++ sX1 I ++ [c1 I] ++ sG1 I ++ [c2 I] ++ sX2 I ++ [c3 I] ++ sG2 I ++
    [c4 I] ++ sY1 I ++ [c5 I] ++ sG3 I ++ [c6 I] ++ sY2 I ++ [c7 I] ++ sG4 I

def fRect1Labs : List ℕ :=
  [c0 I] ++ sX1 I ++ [c1 I] ++ sR1 I ++ [c4 I] ++ sY1 I ++ [c5 I] ++ sL1 I

def fRect2Labs : List ℕ :=
  [c2 I] ++ sX2 I ++ [c3 I] ++ sR2 I ++ [c6 I] ++ sY2 I ++ [c7 I] ++ sL2 I

def fOpenLabs : List ℕ :=
  [c1 I] ++ sR1 I ++ [c4 I] ++ (sG2 I).reverse ++ [c3 I] ++ sR2 I ++ [c6 I] ++ (sG3 I).reverse ++
    [c5 I] ++ sL1 I ++ [c0 I] ++ (sG4 I).reverse ++ [c7 I] ++ sL2 I ++ [c2 I] ++ (sG1 I).reverse

theorem mem_fOuterLabs_iff {v : ℕ} : v ∈ fOuterLabs I ↔ v ∈ (farA I).ν := by
  unfold fOuterLabs; rw [← farA_ν_rotate I, List.mem_rotate]

theorem mem_fRect1Labs_iff {v : ℕ} : v ∈ fRect1Labs I ↔ v ∈ (farRA I).ν := by
  unfold fRect1Labs; rw [← farRA_ν_rotate I, List.mem_rotate]

theorem mem_fRect2Labs_iff {v : ℕ} : v ∈ fRect2Labs I ↔ v ∈ (farRB I).ν := by
  unfold fRect2Labs; rw [← farRB_ν_rotate I, List.mem_rotate]

theorem mem_fOpenLabs_iff {v : ℕ} : v ∈ fOpenLabs I ↔ v ∈ ft I := by
  obtain ⟨r, hr⟩ := open_face_eq_ft_reverse I
  unfold fOpenLabs; rw [hr, List.mem_rotate, List.mem_reverse]

theorem mem_skelLabs_imp_far {v : ℕ} (hv : v ∈ skelLabs I) :
    v ∈ fOuterLabs I ∨ v ∈ fRect1Labs I ∨ v ∈ fRect2Labs I := by
  unfold skelLabs at hv
  unfold fOuterLabs fRect1Labs fRect2Labs
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  all_goals simp [h]

theorem mem_Ωa_of_banksA {v : ℕ} (h : v ∈ XbA I ++ YbA I) : v ∈ I.Ωa := by
  rw [← List.mem_rotate (n := I.shift), I.Ωa_eq]
  simp only [XbA, YbA, List.mem_append, List.mem_singleton] at h ⊢; tauto

theorem mem_Ωa_of_banksB {v : ℕ} (h : v ∈ XbB I ++ YbB I) : v ∈ I.Ωa := by
  rw [← List.mem_rotate (n := I.shift), I.Ωa_eq]
  simp only [XbB, YbB, List.mem_append, List.mem_singleton] at h ⊢; tauto

theorem mem_ΩA_of_banksA {v : ℕ} (h : v ∈ XbA I ++ YbA I) : v ∈ I.ΩA := by
  rw [I.ΩA_eq]; simp only [XbA, YbA, List.mem_append, List.mem_singleton] at h ⊢; tauto

theorem mem_ΩB_of_banksB {v : ℕ} (h : v ∈ XbB I ++ YbB I) : v ∈ I.ΩB := by
  rw [I.ΩB_eq]; simp only [XbB, YbB, List.mem_append, List.mem_singleton] at h ⊢; tauto

theorem isNode_Ma_of_mem_Ωa {v : ℕ} (hv : v ∈ I.Ωa) : I.Ma.M.IsNode v := by
  have hmem : some v ∈ I.Ma.M.faceLabs I.fa := by rw [I.fa_labs]; exact List.mem_map.mpr ⟨v, hv, rfl⟩
  obtain ⟨z, _, hl⟩ := exists_flag_of_mem_faceLabs hmem; exact ⟨z, hl⟩

theorem isNode_MA_of_mem_ΩA {v : ℕ} (hv : v ∈ I.ΩA) : I.MA.M.IsNode v := by
  have hmem : some v ∈ I.MA.M.faceLabs I.fA := by rw [I.fA_labs]; exact List.mem_map.mpr ⟨v, hv, rfl⟩
  obtain ⟨z, _, hl⟩ := exists_flag_of_mem_faceLabs hmem; exact ⟨z, hl⟩

theorem isNode_MB_of_mem_ΩB {v : ℕ} (hv : v ∈ I.ΩB) : I.MB.M.IsNode v := by
  have hmem : some v ∈ I.MB.M.faceLabs I.fB := by rw [I.fB_labs]; exact List.mem_map.mpr ⟨v, hv, rfl⟩
  obtain ⟨z, _, hl⟩ := exists_flag_of_mem_faceLabs hmem; exact ⟨z, hl⟩

theorem farA_isNode_of_mem_ν {v : ℕ} (hv : v ∈ (farA I).ν) : (farA I).farMap.IsNode v := by
  have hmem : some v ∈ (farA I).farMap.faceLabs ((farA I).farMap.faceStep^[0] (farA I).bdry) := by
    rw [((farA I).farMap_bdry_rotate 0).2]; simpa using hv
  obtain ⟨z, _, hl⟩ := exists_flag_of_mem_faceLabs hmem; exact ⟨z, hl⟩

theorem farRA_isNode_of_mem_ν {v : ℕ} (hv : v ∈ (farRA I).ν) : (farRA I).farMap.IsNode v := by
  have hmem : some v ∈ (farRA I).farMap.faceLabs ((farRA I).farMap.faceStep^[0] (farRA I).bdry) := by
    rw [((farRA I).farMap_bdry_rotate 0).2]; simpa using hv
  obtain ⟨z, _, hl⟩ := exists_flag_of_mem_faceLabs hmem; exact ⟨z, hl⟩

theorem farRB_isNode_of_mem_ν {v : ℕ} (hv : v ∈ (farRB I).ν) : (farRB I).farMap.IsNode v := by
  have hmem : some v ∈ (farRB I).farMap.faceLabs ((farRB I).farMap.faceStep^[0] (farRB I).bdry) := by
    rw [((farRB I).farMap_bdry_rotate 0).2]; simpa using hv
  obtain ⟨z, _, hl⟩ := exists_flag_of_mem_faceLabs hmem; exact ⟨z, hl⟩

private theorem mem_chord_dl {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (ch : LetterChord M f Ω)
    {v : ℕ} (hv : v ∈ ch.nds) :
    (v ∈ ch.nds.dropLast ∨ v = ch.endLab) ∧ (v ∈ ch.nds.reverse.dropLast ∨ v = ch.startLab) := by
  obtain ⟨k, _, rfl⟩ := List.mem_iff_getElem.mp hv
  have hlen := ch.hlen
  constructor
  · by_cases hkl : k = ch.Φ.length
    · subst hkl; exact Or.inr ch.hlast
    · left; exact List.mem_iff_getElem.mpr ⟨k, by simp [hlen]; wr_omega, by rw [List.getElem_dropLast]⟩
  · by_cases hk0 : k = 0
    · subst hk0; exact Or.inr ch.hfirst
    · left
      refine List.mem_iff_getElem.mpr ⟨ch.Φ.length - k, by simp [hlen]; wr_omega, ?_⟩
      rw [List.getElem_dropLast, List.getElem_reverse]; congr 1; wr_omega

private theorem mem_seg_left {bank : List ℕ} (hnd : bank.Nodup) {p q : ℕ}
    (hp : p ∈ bank) (hq : q ∈ bank) : p = q ∨ p ∈ letterSeg bank p q := by
  by_cases hpq : p = q
  · exact Or.inl hpq
  · right; rw [mem_letterSeg_iff hnd hp hq]; refine ⟨hp, ?_⟩
    have hne : bank.idxOf p ≠ bank.idxOf q := fun h => hpq (by
      rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hp),
        ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hq)]; congr 1)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨le_of_lt hlt, le_rfl, hlt⟩
    · exact Or.inr ⟨hgt, hgt, le_rfl⟩

private theorem mem_rev_dl_end {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (ch : LetterChord M f Ω) :
    ch.endLab ∈ ch.nds.reverse.dropLast := by
  have hpos : 0 < ch.nds.reverse.dropLast.length := by simp [ch.hlen]; exact ch.hΦ
  have h0 : ch.nds.reverse.dropLast[0]'hpos = ch.endLab := by
    rw [List.getElem_dropLast, List.getElem_reverse]
    refine (?_ : _ = ch.nds[ch.Φ.length]'(by have := ch.hlen; wr_omega)).trans ch.hlast
    congr 1; have := ch.hlen; wr_omega
  exact h0 ▸ List.getElem_mem hpos

private theorem mem_dl_start {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (ch : LetterChord M f Ω) :
    ch.startLab ∈ ch.nds.dropLast := by
  have hpos : 0 < ch.nds.dropLast.length := by simp [ch.hlen]; exact ch.hΦ
  have h0 : ch.nds.dropLast[0]'hpos = ch.startLab := by rw [List.getElem_dropLast]; exact ch.hfirst
  exact h0 ▸ List.getElem_mem hpos

/-- All vertices of all eight chords lie in `ft I`. -/
theorem mem_ft_of_nds :
    (∀ v ∈ I.W1.nds, v ∈ ft I) ∧ (∀ v ∈ I.SB1.nds, v ∈ ft I) ∧
    (∀ v ∈ I.W4.nds, v ∈ ft I) ∧ (∀ v ∈ I.SA1.nds, v ∈ ft I) ∧
    (∀ v ∈ I.W3.nds, v ∈ ft I) ∧ (∀ v ∈ I.SB2.nds, v ∈ ft I) ∧
    (∀ v ∈ I.W2.nds, v ∈ ft I) ∧ (∀ v ∈ I.SA2.nds, v ∈ ft I) := by
  have hW1e : I.W1.endLab ∈ ft I := by
    unfold ft letterHandleFt; simp only [List.mem_append, mem_rev_dl_end I.W1, true_or]
  have hSB1s : I.SB1.startLab ∈ ft I := by
    unfold ft letterHandleFt; simp only [List.mem_append, mem_dl_start I.SB1, true_or, or_true]
  have hW4e : I.W4.endLab ∈ ft I := by
    unfold ft letterHandleFt; simp only [List.mem_append, mem_rev_dl_end I.W4, true_or, or_true]
  have hSA1s : I.SA1.startLab ∈ ft I := by
    unfold ft letterHandleFt; simp only [List.mem_append, mem_dl_start I.SA1, true_or, or_true]
  have hW3e : I.W3.endLab ∈ ft I := by
    unfold ft letterHandleFt; simp only [List.mem_append, mem_rev_dl_end I.W3, true_or, or_true]
  have hSB2s : I.SB2.startLab ∈ ft I := by
    unfold ft letterHandleFt; simp only [List.mem_append, mem_dl_start I.SB2, true_or, or_true]
  have hW2e : I.W2.endLab ∈ ft I := by
    unfold ft letterHandleFt; simp only [List.mem_append, mem_rev_dl_end I.W2, true_or, or_true]
  have hSA2s : I.SA2.startLab ∈ ft I := by
    unfold ft letterHandleFt; simp only [List.mem_append, mem_dl_start I.SA2, true_or, or_true]
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_,
          fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rcases (mem_chord_dl I.W1 hv).2 with h | rfl
    · unfold ft letterHandleFt; simp only [List.mem_append, h, true_or]
    · rcases mem_seg_left (XbB_nd I) (List.mem_append_left _ (List.mem_append_right _ I.W1_ends.1))
        (List.mem_append_left _ (List.mem_append_right _ I.SB1_ends.1)) with h | h
      · exact h.symm ▸ hSB1s
      · unfold ft letterHandleFt; simp only [List.mem_append, h, true_or, or_true]
  · rcases (mem_chord_dl I.SB1 hv).1 with h | rfl
    · unfold ft letterHandleFt; simp only [List.mem_append, h, true_or, or_true]
    · rcases mem_seg_left (YbB_nd I) (List.mem_append_left _ (List.mem_append_right _ I.SB1_ends.2))
        (List.mem_append_left _ (List.mem_append_right _ I.W4_ends.2)) with h | h
      · exact h.symm ▸ hW4e
      · unfold ft letterHandleFt; simp only [List.mem_append, h, true_or, or_true]
  · rcases (mem_chord_dl I.W4 hv).2 with h | rfl
    · unfold ft letterHandleFt; simp only [List.mem_append, h, true_or, or_true]
    · rcases mem_seg_left (XbA_nd I) (List.mem_append_left _ (List.mem_append_right _ I.W4_ends.1))
        (List.mem_append_left _ (List.mem_append_right _ I.SA1_ends.1)) with h | h
      · exact h.symm ▸ hSA1s
      · unfold ft letterHandleFt; simp only [List.mem_append, h, true_or, or_true]
  · rcases (mem_chord_dl I.SA1 hv).1 with h | rfl
    · unfold ft letterHandleFt; simp only [List.mem_append, h, true_or, or_true]
    · rcases mem_seg_left (YbA_nd I) (List.mem_append_left _ (List.mem_append_right _ I.SA1_ends.2))
        (List.mem_append_left _ (List.mem_append_right _ I.W3_ends.2)) with h | h
      · exact h.symm ▸ hW3e
      · unfold ft letterHandleFt; simp only [List.mem_append, h, true_or, or_true]
  · rcases (mem_chord_dl I.W3 hv).2 with h | rfl
    · unfold ft letterHandleFt; simp only [List.mem_append, h, true_or, or_true]
    · rcases mem_seg_left (YbB_nd I) (List.mem_append_left _ (List.mem_append_right _ I.W3_ends.1))
        (List.mem_append_left _ (List.mem_append_right _ I.SB2_ends.1)) with h | h
      · exact h.symm ▸ hSB2s
      · unfold ft letterHandleFt; simp only [List.mem_append, h, true_or, or_true]
  · rcases (mem_chord_dl I.SB2 hv).1 with h | rfl
    · unfold ft letterHandleFt; simp only [List.mem_append, h, true_or, or_true]
    · rcases mem_seg_left (XbB_nd I) (List.mem_append_left _ (List.mem_append_right _ I.SB2_ends.2))
        (List.mem_append_left _ (List.mem_append_right _ I.W2_ends.2)) with h | h
      · exact h.symm ▸ hW2e
      · unfold ft letterHandleFt; simp only [List.mem_append, h, true_or, or_true]
  · rcases (mem_chord_dl I.W2 hv).2 with h | rfl
    · unfold ft letterHandleFt; simp only [List.mem_append, h, true_or, or_true]
    · rcases mem_seg_left (YbA_nd I) (List.mem_append_left _ (List.mem_append_right _ I.W2_ends.1))
        (List.mem_append_left _ (List.mem_append_right _ I.SA2_ends.1)) with h | h
      · exact h.symm ▸ hSA2s
      · unfold ft letterHandleFt; simp only [List.mem_append, h, true_or, or_true]
  · rcases (mem_chord_dl I.SA2 hv).1 with h | rfl
    · unfold ft letterHandleFt; simp only [List.mem_append, h, true_or, or_true]
    · rcases mem_seg_left (XbA_nd I) (List.mem_append_left _ (List.mem_append_right _ I.SA2_ends.2))
        (List.mem_append_left _ (List.mem_append_right _ I.W1_ends.2)) with h | h
      · exact h.symm ▸ hW1e
      · unfold ft letterHandleFt; simp only [List.mem_append, h, or_true]

end

end MinorDecomp.HandleHost
