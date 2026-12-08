module

public import MinorDecomp.Nest.LetterCrossHostSkel
public import MinorDecomp.Nest.Lemma107BandSides
import all MinorDecomp.Nest.Lemma107LetterOfChords
import MinorDecomp.Wram.FastArithHook

/-!
# Node disjointness, source-cell tracking, and exclusions for the crosscap host (Lemma 10.7)

Given `I : LetterCrossHostInput S Z Vout Eout sph`, this file proves:
* unpacking of `I.X : LetterChordRing 4` and `sph` (`sph_fOut_simple`, `sph_cell_ne_fOut`,
  `sph_isNode_imp`, `sph_cell_src`, `keptA_mem_sph`, `keptR_mem_sph`);
* node-disjointness for the three face pastes (`paste1_disj`, `paste2_disj`, `paste3_disj`);
* exclusions from `sph.ports` (`Vout`) and `sph.coreV` for the far maps, the far cells, and the
  near cells.
-/

namespace MinorDecomp

@[expose] public section

/-! ## Small face-label helpers -/

theorem mem_faceLabs_of_sameFace {M : NodeMap} (hM : M.IsValid) {x z : Fin M.F} {v : ℕ}
    (h : M.SameFace x z) (hl : M.lab z = some v) : some v ∈ M.faceLabs x := by
  obtain ⟨m, hm, bb, rfl⟩ := exists_letterFaceFlag hM.1 h
  cases bb
  · refine List.mem_map.mpr ⟨M.faceStep^[m] x, ?_, hl⟩
    unfold Map.faceFlags
    exact List.mem_ofFn.mpr ⟨⟨m, hm⟩, rfl⟩
  · have hpos : 0 < M.faceLength x := hM.1.faceLength_pos x
    have hstep : M.t1 (M.t0 (M.faceStep^[m] x)) = M.faceStep^[(m + 1) % M.faceLength x] x := by
      change M.faceStep (M.faceStep^[m] x) = _
      rw [← Function.iterate_succ_apply' M.faceStep m x, M.toMap.faceStep_iterate_mod_faceLength]
    have hlt1 : M.lab (M.faceStep^[(m + 1) % M.faceLength x] x) = some v := by
      rw [← hstep, (hM.2.1 _).1]; exact hl
    refine List.mem_map.mpr ⟨M.faceStep^[(m + 1) % M.faceLength x] x, ?_, hlt1⟩
    unfold Map.faceFlags
    exact List.mem_ofFn.mpr ⟨⟨(m + 1) % M.faceLength x, Nat.mod_lt _ hpos⟩, rfl⟩

theorem exists_flag_of_mem_faceLabs {M : NodeMap} {x : Fin M.F} {v : ℕ}
    (h : some v ∈ M.faceLabs x) : ∃ z, M.SameFace x z ∧ M.lab z = some v := by
  obtain ⟨z, hz, hl⟩ := List.mem_map.mp h
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
  exact ⟨_, M.toMap.sameFace_faceStep_iterate x i.1, hl⟩

namespace LetterCrossHostInput

variable {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n}
  (I : LetterCrossHostInput S Z Vout Eout sph)

/-! ## Kept-cell predicates and unpacking of `I.X` and `sph` -/

/-- A cell of `I.Ma` is kept if both of its faces lie on the kept side of `W1` or both on `W2`. -/
def IsKeptA (k : Fin I.Ma.cells.length) : Prop :=
  (onChosenSide I.Ma.M.toMap I.W1.C I.W1.side (I.Ma.refs k).faceA ∧
    onChosenSide I.Ma.M.toMap I.W1.C I.W1.side (I.Ma.refs k).faceB) ∨
  (onChosenSide I.Ma.M.toMap I.W2.C I.W2.side (I.Ma.refs k).faceA ∧
    onChosenSide I.Ma.M.toMap I.W2.C I.W2.side (I.Ma.refs k).faceB)

/-- A cell of `I.Mr` is kept if both of its faces lie on the kept side of `S1` or both on `S2`. -/
def IsKeptR (k : Fin I.Mr.cells.length) : Prop :=
  (onChosenSide I.Mr.M.toMap I.S1.C I.S1.side (I.Mr.refs k).faceA ∧
    onChosenSide I.Mr.M.toMap I.S1.C I.S1.side (I.Mr.refs k).faceB) ∨
  (onChosenSide I.Mr.M.toMap I.S2.C I.S2.side (I.Mr.refs k).faceA ∧
    onChosenSide I.Mr.M.toMap I.S2.C I.S2.side (I.Mr.refs k).faceB)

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
    {MaM MrM : NodeMap} {fa : Fin MaM.F} {fr : Fin MrM.F} {Ωa Ωr : List ℕ}
    {W1 W2 : LetterChord MaM fa Ωa} {S1 S2 : LetterChord MrM fr Ωr}
    {ca cr : List Cell}
    {ra : ∀ t : Fin ca.length, CellRefinement MaM ca[t]}
    {rr : ∀ t : Fin cr.length, CellRefinement MrM cr[t]}
    (X : LetterChordRing 4)
    (hMs : X.Ms = letterCross4 MaM MrM)
    (hΩ : X.Ω = letterCross4 Ωa Ωr)
    (hf : HEq X.f (letterCrossF fa fr))
    (hch : HEq X.ch (letterCrossCh W1 S1 W2 S2))
    (hcs : X.cs = letterCross4 ca cr)
    (hrefs : HEq X.refs (letterCrossRefs ra rr))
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
      W1.piece.IsNode v ∨ S1.piece.IsNode v ∨ W2.piece.IsNode v ∨ S2.piece.IsNode v) ∧
    (∀ t : Fin sph.cells.length,
      (∃ k : Fin ca.length,
        ((onChosenSide MaM.toMap W1.C W1.side (ra k).faceA ∧
          onChosenSide MaM.toMap W1.C W1.side (ra k).faceB) ∨
         (onChosenSide MaM.toMap W2.C W2.side (ra k).faceA ∧
          onChosenSide MaM.toMap W2.C W2.side (ra k).faceB)) ∧
        sph.cells[t] = ca[k]) ∨
      (∃ k : Fin cr.length,
        ((onChosenSide MrM.toMap S1.C S1.side (rr k).faceA ∧
          onChosenSide MrM.toMap S1.C S1.side (rr k).faceB) ∨
         (onChosenSide MrM.toMap S2.C S2.side (rr k).faceA ∧
          onChosenSide MrM.toMap S2.C S2.side (rr k).faceB)) ∧
        sph.cells[t] = cr[k])) ∧
    (∀ k : Fin ca.length,
      ((onChosenSide MaM.toMap W1.C W1.side (ra k).faceA ∧
        onChosenSide MaM.toMap W1.C W1.side (ra k).faceB) ∨
       (onChosenSide MaM.toMap W2.C W2.side (ra k).faceA ∧
        onChosenSide MaM.toMap W2.C W2.side (ra k).faceB)) →
      ∃ t : Fin sph.cells.length, sph.cells[t] = ca[k]) ∧
    (∀ k : Fin cr.length,
      ((onChosenSide MrM.toMap S1.C S1.side (rr k).faceA ∧
        onChosenSide MrM.toMap S1.C S1.side (rr k).faceB) ∨
       (onChosenSide MrM.toMap S2.C S2.side (rr k).faceA ∧
        onChosenSide MrM.toMap S2.C S2.side (rr k).faceB)) →
      ∃ t : Fin sph.cells.length, sph.cells[t] = cr[k]) := by
  cases X
  dsimp only at hMs hΩ hf hch hcs hrefs
  subst hMs; subst hΩ; subst hf; subst hch; subst hcs; subst hrefs
  cases sph
  dsimp only at hsM hsfo hsft hscs hsrefs
  subst hsM; subst hsfo; subst hsft; subst hscs; subst hsrefs
  wr_set X0 : LetterChordRing 4 := ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only
  refine ⟨X0.toRing.ft_simple, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨i, j, hj, _, _, hA, hB, _⟩ := letterCellRefs_spec X0.lift
      (fun i => (X0.ch i).hM) X0.toRing.fin.valid
      (fun i => letterKeptRefs (X0.ch i) (X0.cs i) (X0.refs i))
      (fun i j => X0.kept_ok i (letterKeptRefs_side (X0.ch i) (X0.cs i) (X0.refs i) j).1)
      (fun i j => X0.kept_ok i (letterKeptRefs_side (X0.ch i) (X0.cs i) (X0.refs i) j).2)
      (fun i x hx => X0.lift_farSide i x hx) t
    have hsA := (letterKeptRefs_side (X0.ch i) (X0.cs i) (X0.refs i) ⟨j, hj⟩).1
    have hsB := (letterKeptRefs_side (X0.ch i) (X0.cs i) (X0.refs i) ⟨j, hj⟩).2
    have hneA : ¬ X0.toRing.fin.A.SameFace X0.toRing.ft (X0.cellRefs t).faceA := by
      unfold LetterChordRing.cellRefs; rw [hA]
      exact X0.toRing.lp_ne_ft i (fun h => (X0.ch i).lift_not_bdry hsA (((X0.hg_bdry i).symm).trans h))
    have hneB : ¬ X0.toRing.fin.A.SameFace X0.toRing.ft (X0.cellRefs t).faceB := by
      unfold LetterChordRing.cellRefs; rw [hB]
      exact X0.toRing.lp_ne_ft i (fun h => (X0.ch i).lift_not_bdry hsB (((X0.hg_bdry i).symm).trans h))
    exact ⟨hneA, hneB⟩
  · intro v
    constructor
    · intro hv
      have hi : ∃ i : Fin 4, (X0.ch i).piece.IsNode v := by
        rcases (X0.toRing.fin.nodes v).mp hv with hB | ⟨i, _, hp⟩
        · exact ring_B_node_in_piece X0 hB
        · exact ⟨i, hp⟩
      obtain ⟨i, hi⟩ := hi
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr (Or.inl hi))
      · exact Or.inr (Or.inr (Or.inr hi))
    · rintro (h | h | h | h)
      · exact (X0.toRing.fin.nodes v).mpr (Or.inr ⟨⟨0, by decide⟩, by decide, h⟩)
      · exact (X0.toRing.fin.nodes v).mpr (Or.inr ⟨⟨1, by decide⟩, by decide, h⟩)
      · exact (X0.toRing.fin.nodes v).mpr (Or.inr ⟨⟨2, by decide⟩, by decide, h⟩)
      · exact (X0.toRing.fin.nodes v).mpr (Or.inr ⟨⟨3, by decide⟩, by decide, h⟩)
  · intro t
    obtain ⟨i, j, hj, _, hcell⟩ := letterCells_pair_spec X0.keptCells t
    have hget := letterKeptCells_getElem (X0.ch i) (X0.cs i) (X0.refs i) ⟨j, hj⟩
    have hside := letterKeptAt_side (X0.ch i) (X0.cs i) (X0.refs i) ⟨j, hj⟩
    fin_cases i
    · exact Or.inl ⟨letterKeptAt W1 ca ra ⟨j, hj⟩, Or.inl hside, hcell.trans hget⟩
    · exact Or.inr ⟨letterKeptAt S1 cr rr ⟨j, hj⟩, Or.inl hside, hcell.trans hget⟩
    · exact Or.inl ⟨letterKeptAt W2 ca ra ⟨j, hj⟩, Or.inr hside, hcell.trans hget⟩
    · exact Or.inr ⟨letterKeptAt S2 cr rr ⟨j, hj⟩, Or.inr hside, hcell.trans hget⟩
  · intro k hk
    rcases hk with h1 | h2
    · obtain ⟨j, hj⟩ := letterKeptAt_surj W1 ca ra k h1
      have hget : (letterKeptCells W1 ca ra)[j] = ca[k] :=
        (letterKeptCells_getElem W1 ca ra j).trans (by subst hj; rfl)
      have hmem : ca[k] ∈ X0.cells := (mem_letterCells X0.keptCells).mpr
        ⟨⟨0, by decide⟩, by change ca[k] ∈ letterKeptCells W1 ca ra; rw [← hget]; exact List.getElem_mem _⟩
      obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨⟨t, ht⟩, hteq⟩
    · obtain ⟨j, hj⟩ := letterKeptAt_surj W2 ca ra k h2
      have hget : (letterKeptCells W2 ca ra)[j] = ca[k] :=
        (letterKeptCells_getElem W2 ca ra j).trans (by subst hj; rfl)
      have hmem : ca[k] ∈ X0.cells := (mem_letterCells X0.keptCells).mpr
        ⟨⟨2, by decide⟩, by change ca[k] ∈ letterKeptCells W2 ca ra; rw [← hget]; exact List.getElem_mem _⟩
      obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨⟨t, ht⟩, hteq⟩
  · intro k hk
    rcases hk with h1 | h2
    · obtain ⟨j, hj⟩ := letterKeptAt_surj S1 cr rr k h1
      have hget : (letterKeptCells S1 cr rr)[j] = cr[k] :=
        (letterKeptCells_getElem S1 cr rr j).trans (by subst hj; rfl)
      have hmem : cr[k] ∈ X0.cells := (mem_letterCells X0.keptCells).mpr
        ⟨⟨1, by decide⟩, by change cr[k] ∈ letterKeptCells S1 cr rr; rw [← hget]; exact List.getElem_mem _⟩
      obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨⟨t, ht⟩, hteq⟩
    · obtain ⟨j, hj⟩ := letterKeptAt_surj S2 cr rr k h2
      have hget : (letterKeptCells S2 cr rr)[j] = cr[k] :=
        (letterKeptCells_getElem S2 cr rr j).trans (by subst hj; rfl)
      have hmem : cr[k] ∈ X0.cells := (mem_letterCells X0.keptCells).mpr
        ⟨⟨3, by decide⟩, by change cr[k] ∈ letterKeptCells S2 cr rr; rw [← hget]; exact List.getElem_mem _⟩
      obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨⟨t, ht⟩, hteq⟩

theorem sph_fOut_simple (I : LetterCrossHostInput S Z Vout Eout sph) :
    sph.M.IsSimpleFace sph.fOut :=
  (unpack_X_sph_core I.X I.X_Ms I.X_Ω I.X_f I.X_ch I.X_cs I.X_refs sph I.sph_M I.sph_fo
    I.sph_ft I.sph_cells I.sph_refs).1

theorem sph_cell_ne_fOut (I : LetterCrossHostInput S Z Vout Eout sph) (t : Fin sph.cells.length) :
    ¬ sph.M.SameFace sph.fOut (sph.refs t).faceA ∧
    ¬ sph.M.SameFace sph.fOut (sph.refs t).faceB :=
  (unpack_X_sph_core I.X I.X_Ms I.X_Ω I.X_f I.X_ch I.X_cs I.X_refs sph I.sph_M I.sph_fo
    I.sph_ft I.sph_cells I.sph_refs).2.1 t

theorem sph_isNode_imp {v : ℕ} (hv : sph.M.IsNode v) :
    I.W1.piece.IsNode v ∨ I.S1.piece.IsNode v ∨ I.W2.piece.IsNode v ∨ I.S2.piece.IsNode v :=
  ((unpack_X_sph_core I.X I.X_Ms I.X_Ω I.X_f I.X_ch I.X_cs I.X_refs sph I.sph_M I.sph_fo
    I.sph_ft I.sph_cells I.sph_refs).2.2.1 v).mp hv

theorem sph_isNode_of_piece {v : ℕ}
    (hv : I.W1.piece.IsNode v ∨ I.S1.piece.IsNode v ∨ I.W2.piece.IsNode v ∨ I.S2.piece.IsNode v) :
    sph.M.IsNode v :=
  ((unpack_X_sph_core I.X I.X_Ms I.X_Ω I.X_f I.X_ch I.X_cs I.X_refs sph I.sph_M I.sph_fo
    I.sph_ft I.sph_cells I.sph_refs).2.2.1 v).mpr hv

theorem sph_cell_src (t : Fin sph.cells.length) :
    (∃ k : Fin I.Ma.cells.length, I.IsKeptA k ∧ sph.cells[t] = I.Ma.cells[k]) ∨
    (∃ k : Fin I.Mr.cells.length, I.IsKeptR k ∧ sph.cells[t] = I.Mr.cells[k]) :=
  (unpack_X_sph_core I.X I.X_Ms I.X_Ω I.X_f I.X_ch I.X_cs I.X_refs sph I.sph_M I.sph_fo
    I.sph_ft I.sph_cells I.sph_refs).2.2.2.1 t

theorem keptA_mem_sph {k : Fin I.Ma.cells.length} (hk : I.IsKeptA k) :
    ∃ t : Fin sph.cells.length, sph.cells[t] = I.Ma.cells[k] :=
  (unpack_X_sph_core I.X I.X_Ms I.X_Ω I.X_f I.X_ch I.X_cs I.X_refs sph I.sph_M I.sph_fo
    I.sph_ft I.sph_cells I.sph_refs).2.2.2.2.1 k hk

theorem keptR_mem_sph {k : Fin I.Mr.cells.length} (hk : I.IsKeptR k) :
    ∃ t : Fin sph.cells.length, sph.cells[t] = I.Mr.cells[k] :=
  (unpack_X_sph_core I.X I.X_Ms I.X_Ω I.X_f I.X_ch I.X_cs I.X_refs sph I.sph_M I.sph_fo
    I.sph_ft I.sph_cells I.sph_refs).2.2.2.2.2 k hk

/-! ## Basic membership helpers for `Ωa`, `Ωr`, `Xb`, `Yb`, `ft`, and skeleton faces -/

def skelLabs : List ℕ := [I.c0, I.c1, I.c2, I.c3] ++ I.sX ++ I.sG1 ++ I.sY ++ I.sG2 ++ I.sR ++ I.sL
def fOuterLabs : List ℕ := [I.c0] ++ I.sX ++ [I.c1] ++ I.sG1 ++ [I.c2] ++ I.sY ++ [I.c3] ++ I.sG2
def fRectLabs : List ℕ := [I.c0] ++ I.sX ++ [I.c1] ++ I.sR ++ [I.c3] ++ I.sY.reverse ++ [I.c2] ++ I.sL
def fOpenLabs : List ℕ := [I.c1] ++ I.sR ++ [I.c3] ++ I.sG2 ++ [I.c0] ++ I.sL.reverse ++ [I.c2] ++ I.sG1.reverse

theorem mem_fOuterLabs_iff {v : ℕ} : v ∈ I.fOuterLabs ↔ v ∈ I.farA.ν := by
  unfold fOuterLabs
  rw [← I.farA_ν_rotate, List.mem_rotate]

theorem mem_fRectLabs_iff {v : ℕ} : v ∈ I.fRectLabs ↔ v ∈ I.farR.ν := by
  unfold fRectLabs
  rw [← I.farR_ν_rotate, List.mem_rotate]

theorem mem_fOpenLabs_iff {v : ℕ} : v ∈ I.fOpenLabs ↔ v ∈ I.ft := by
  obtain ⟨r, hr⟩ := I.open_face_eq_ft_reverse
  unfold fOpenLabs
  rw [hr, List.mem_rotate, List.mem_reverse]

theorem mem_Ωa_of_banks {v : ℕ} (h : v ∈ I.Xb ++ I.Yb) : v ∈ I.Ωa := by
  rw [← List.mem_rotate (n := I.shift), I.Ωa_eq]
  simp only [Xb, Yb, List.mem_append, List.mem_singleton, List.mem_reverse] at h ⊢
  tauto

theorem mem_Ωr_of_banks {v : ℕ} (h : v ∈ I.Xb ++ I.Yb) : v ∈ I.Ωr := by
  rw [I.Ωr_eq]
  simp only [Xb, Yb, List.mem_append, List.mem_singleton] at h ⊢
  tauto

theorem isNode_Ma_of_mem_Ωa {v : ℕ} (hv : v ∈ I.Ωa) : I.Ma.M.IsNode v := by
  have hmem : some v ∈ I.Ma.M.faceLabs I.fa := by rw [I.fa_labs]; exact List.mem_map.mpr ⟨v, hv, rfl⟩
  obtain ⟨z, _, hl⟩ := exists_flag_of_mem_faceLabs hmem
  exact ⟨z, hl⟩

theorem isNode_Mr_of_mem_Ωr {v : ℕ} (hv : v ∈ I.Ωr) : I.Mr.M.IsNode v := by
  have hmem : some v ∈ I.Mr.M.faceLabs I.fr := by rw [I.fr_labs]; exact List.mem_map.mpr ⟨v, hv, rfl⟩
  obtain ⟨z, _, hl⟩ := exists_flag_of_mem_faceLabs hmem
  exact ⟨z, hl⟩

theorem farA_isNode_of_mem_ν {v : ℕ} (hv : v ∈ I.farA.ν) : I.farA.farMap.IsNode v := by
  have hmem : some v ∈ I.farA.farMap.faceLabs (I.farA.farMap.faceStep^[0] I.farA.bdry) := by
    rw [(I.farA.farMap_bdry_rotate 0).2]; simpa using hv
  obtain ⟨z, _, hl⟩ := exists_flag_of_mem_faceLabs hmem
  exact ⟨z, hl⟩

theorem farR_isNode_of_mem_ν {v : ℕ} (hv : v ∈ I.farR.ν) : I.farR.farMap.IsNode v := by
  have hmem : some v ∈ I.farR.farMap.faceLabs (I.farR.farMap.faceStep^[0] I.farR.bdry) := by
    rw [(I.farR.farMap_bdry_rotate 0).2]; simpa using hv
  obtain ⟨z, _, hl⟩ := exists_flag_of_mem_faceLabs hmem
  exact ⟨z, hl⟩

theorem mem_skelLabs_imp_far {v : ℕ} (hv : v ∈ I.skelLabs) :
    v ∈ I.fOuterLabs ∨ v ∈ I.fRectLabs := by
  unfold skelLabs at hv
  unfold fOuterLabs fRectLabs
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
  tauto

theorem mem_ft_of_nds :
    (∀ v ∈ I.W1.nds, v ∈ I.ft) ∧ (∀ v ∈ I.S1.nds, v ∈ I.ft) ∧
    (∀ v ∈ I.W2.nds, v ∈ I.ft) ∧ (∀ v ∈ I.S2.nds, v ∈ I.ft) := by
  have hmem_dl : ∀ {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (ch : LetterChord M f Ω) {v : ℕ},
      v ∈ ch.nds →
      (v ∈ ch.nds.dropLast ∨ v = ch.endLab) ∧ (v ∈ ch.nds.reverse.dropLast ∨ v = ch.startLab) := by
    intro M f Ω ch v hv
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
    have hlen := ch.hlen
    constructor
    · by_cases hkl : k = ch.Φ.length
      · subst hkl; exact Or.inr ch.hlast
      · left; exact List.mem_iff_getElem.mpr ⟨k, by simp [hlen]; wr_omega, by rw [List.getElem_dropLast]⟩
    · by_cases hk0 : k = 0
      · subst hk0; exact Or.inr ch.hfirst
      · left
        refine List.mem_iff_getElem.mpr ⟨ch.Φ.length - k, by simp [hlen]; wr_omega, ?_⟩
        rw [List.getElem_dropLast, List.getElem_reverse]
        congr 1; wr_omega
  have hW1_e : I.W1.endLab ∈ I.ft := by
    unfold ft letterCrossFt
    have hpos : 0 < I.W1.nds.reverse.dropLast.length := by simp [I.W1.hlen]; exact I.W1.hΦ
    have h0 : I.W1.nds.reverse.dropLast[0]'hpos = I.W1.endLab := by
      rw [List.getElem_dropLast, List.getElem_reverse]
      refine (?_ : _ = I.W1.nds[I.W1.Φ.length]'(by have := I.W1.hlen; wr_omega)).trans I.W1.hlast
      congr 1; have := I.W1.hlen; wr_omega
    have hmem : I.W1.endLab ∈ I.W1.nds.reverse.dropLast := h0 ▸ List.getElem_mem hpos
    simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hmem))))))
  have hS1_e : I.S1.endLab ∈ I.ft := by
    unfold ft letterCrossFt
    have hpos : 0 < I.S1.nds.reverse.dropLast.length := by simp [I.S1.hlen]; exact I.S1.hΦ
    have h0 : I.S1.nds.reverse.dropLast[0]'hpos = I.S1.endLab := by
      rw [List.getElem_dropLast, List.getElem_reverse]
      refine (?_ : _ = I.S1.nds[I.S1.Φ.length]'(by have := I.S1.hlen; wr_omega)).trans I.S1.hlast
      congr 1; have := I.S1.hlen; wr_omega
    have hmem : I.S1.endLab ∈ I.S1.nds.reverse.dropLast := h0 ▸ List.getElem_mem hpos
    simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hmem)))))
  have hW2_s : I.W2.startLab ∈ I.ft := by
    unfold ft letterCrossFt
    have hpos : 0 < I.W2.nds.dropLast.length := by simp [I.W2.hlen]; exact I.W2.hΦ
    have h0 : I.W2.nds.dropLast[0]'hpos = I.W2.startLab := by
      rw [List.getElem_dropLast]; exact I.W2.hfirst
    have hmem : I.W2.startLab ∈ I.W2.nds.dropLast := h0 ▸ List.getElem_mem hpos
    simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr hmem)))
  have hS2_s : I.S2.startLab ∈ I.ft := by
    unfold ft letterCrossFt
    have hpos : 0 < I.S2.nds.dropLast.length := by simp [I.S2.hlen]; exact I.S2.hΦ
    have h0 : I.S2.nds.dropLast[0]'hpos = I.S2.startLab := by
      rw [List.getElem_dropLast]; exact I.S2.hfirst
    have hmem : I.S2.startLab ∈ I.S2.nds.dropLast := h0 ▸ List.getElem_mem hpos
    simp only [List.mem_append]; exact Or.inl (Or.inr hmem)
  have hseg_left : ∀ {bank : List ℕ} (_hnd : bank.Nodup) (p q : ℕ) (_hp : p ∈ bank) (_hq : q ∈ bank),
      p = q ∨ p ∈ letterSeg bank p q := fun {bank} hnd p q hp hq => by
    by_cases hpq : p = q
    · exact Or.inl hpq
    · right
      rw [mem_letterSeg_iff hnd hp hq]
      refine ⟨hp, ?_⟩
      have hne : bank.idxOf p ≠ bank.idxOf q := fun h => hpq (by
        have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hp)
        have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hq)
        rw [← h1, ← h2]; congr 1)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨le_of_lt hlt, le_rfl, hlt⟩
      · exact Or.inr ⟨hgt, hgt, le_rfl⟩
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rcases (hmem_dl I.W1 hv).2 with h | rfl
    · unfold ft letterCrossFt; simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
    · rcases hseg_left I.Yb_nd I.W1.startLab I.S1.endLab (by simp [Yb, I.W1_ends.1])
        (by simp [Yb, I.S1_ends.2]) with heq | hmem
      · rw [heq]; exact hS1_e
      · unfold ft letterCrossFt; simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hmem))))))
  · rcases (hmem_dl I.S1 hv).2 with h | rfl
    · unfold ft letterCrossFt; simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
    · rcases hseg_left I.Xb_nd I.S1.startLab I.W2.startLab (by simp [Xb, I.S1_ends.1])
        (by simp [Xb, I.W2_ends.1]) with heq | hmem
      · rw [heq]; exact hW2_s
      · unfold ft letterCrossFt; simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hmem))))
  · rcases (hmem_dl I.W2 hv).1 with h | rfl
    · unfold ft letterCrossFt; simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · rcases hseg_left I.Yb_nd I.W2.endLab I.S2.startLab (by simp [Yb, I.W2_ends.2])
        (by simp [Yb, I.S2_ends.1]) with heq | hmem
      · rw [heq]; exact hS2_s
      · unfold ft letterCrossFt; simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hmem))
  · rcases (hmem_dl I.S2 hv).1 with h | rfl
    · unfold ft letterCrossFt; simp only [List.mem_append]
      exact Or.inl (Or.inr h)
    · rcases hseg_left I.Xb_nd I.S2.endLab I.W1.endLab (by simp [Xb, I.S2_ends.2])
        (by simp [Xb, I.W1_ends.2]) with heq | hmem
      · rw [heq]; exact hW1_e
      · unfold ft letterCrossFt; simp only [List.mem_append]; exact Or.inr hmem


end LetterCrossHostInput

end

end MinorDecomp
