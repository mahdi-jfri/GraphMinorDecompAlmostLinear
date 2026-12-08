module

public import MinorDecomp.Nest.Lemma107LetterGivenIso
public import MinorDecomp.Nest.SphereSplitHost
import MinorDecomp.Wram.FastArithHook

/-!
# Kind-Independent `BandSphere` Combinators (`BandAlgoPlanarKind`)

Lightweight `BandSphere` and `CellRefinement` combinators adjusting diagonal chord flags
(`chord a a`), cell face numbers (`cells[k].face`), and representative flags `fOpen` / `fOut`
within their `SameFace` classes while preserving `insideV`, `insideE`, `coreV`, `coreE`, and
`topList`.
-/

namespace MinorDecomp

@[expose] public section

/-! ## 1. Lightweight `BandSphere` Combinators -/

namespace CellRefinement

/-- Replace the diagonal values `chord a a` of a `CellRefinement` while keeping `faceA`, `faceB`,
and all off-diagonal chords `chord a b` (`a ≠ b`) unchanged. -/
def withDiag {M : NodeMap} {c : Cell} (r : CellRefinement M c) (diag : ℕ → Fin M.F) :
    CellRefinement M c where
  faceA := r.faceA
  faceB := r.faceB
  chord a b := if a = b then diag a else r.chord a b
  faceB_eq_of_ne_two := r.faceB_eq_of_ne_two
  faceA_ne_faceB_of_two := r.faceA_ne_faceB_of_two
  port_in_faceA := r.port_in_faceA
  port_in_faceB := r.port_in_faceB
  chord_lab a ha b hb hab := by simp [hab]; exact r.chord_lab a ha b hb hab
  chord_t0 a ha b hb hab := by
    have hba : b ≠ a := hab.symm
    simp [hab, hba]; exact r.chord_t0 a ha b hb hab
  chord_sameFace_faceA a ha b hb hab := by simp [hab]; exact r.chord_sameFace_faceA a ha b hb hab
  chord_t2_faceB_of_two h2 a ha b hb hab := by
    simp [hab]; exact r.chord_t2_faceB_of_two h2 a ha b hb hab
  chord_sameEdge_iff a ha b hb hab a' ha' b' hb' hab' := by
    simp [hab, hab']; exact r.chord_sameEdge_iff a ha b hb hab a' ha' b' hb' hab'
  tri_boundary h3 z hz := by
    obtain ⟨a, ha, b, hb, hab, hse⟩ := r.tri_boundary h3 z hz
    exact ⟨a, ha, b, hb, hab, by simp [hab]; exact hse⟩
  tri_t2_ne h3 a ha b hb hab := by simp [hab]; exact r.tri_t2_ne h3 a ha b hb hab

end CellRefinement

namespace BandSphere

variable {G : Graph} {n : ℕ} (B : BandSphere G n)

/-- Replace only the diagonal chord flags `(refs k).chord a a` of a `BandSphere`, leaving every
other field, `insideV`, `insideE`, `coreV`, `coreE`, and `topList` unchanged. -/
def withDiagChords (diag : Fin B.cells.length → ℕ → Fin B.M.F) : BandSphere G n where
  M := B.M
  valid := B.valid
  sphere := B.sphere
  fOpen := B.fOpen
  fOut := B.fOut
  nodes_lt := B.nodes_lt
  cells := B.cells
  refs k := (B.refs k).withDiag (diag k)
  cell_ord := B.cell_ord
  cell_nd := B.cell_nd
  cell_faces := B.cell_faces
  cell_open := B.cell_open
  cell_chords k₁ k₂ hne a ha b hb hab a' ha' b' hb' hab' := by
    simp only [CellRefinement.withDiag, hab, hab', ↓reduceIte]
    exact B.cell_chords k₁ k₂ hne a ha b hb hab a' ha' b' hb' hab'
  cell_edges := B.cell_edges
  cell_edisj := B.cell_edisj
  cell_np := B.cell_np
  cell_sh := B.cell_sh
  ports := B.ports
  ports_nodup := B.ports_nodup
  ports_app := B.ports_app
  D := B.D
  Γ := B.Γ
  D_cyc := B.D_cyc
  D_disj := B.D_disj
  D_cov := B.D_cov
  ports_off := B.ports_off
  Γ_cyc := B.Γ_cyc
  Γ_len := B.Γ_len
  Γ_lab := B.Γ_lab
  Γ_nodes := B.Γ_nodes
  Γ_match i ed hed := by
    obtain ⟨P, hP, hedP, hPv, hPe, hPf, hPl, hseg⟩ := B.Γ_match i ed hed
    refine ⟨P, hP, hedP, hPv, hPe, hPf, hPl, fun p q hp hq he hnp hnq hmid k hek => ?_⟩
    have hne : P.verts[p]'(Nat.lt_trans hp hq) ≠ P.verts[q]'hq := fun heq => by
      have := List.nodup_iff_injective_getElem.mp hP.2.1
        (show P.verts[(⟨p, Nat.lt_trans hp hq⟩ : Fin P.verts.length)] =
              P.verts[(⟨q, hq⟩ : Fin P.verts.length)] from heq)
      have : p = q := congrArg Fin.val this
      wr_omega
    simp only [CellRefinement.withDiag, hne, ↓reduceIte]
    exact hseg p q hp hq he hnp hnq hmid k hek
  Γ_sep := B.Γ_sep
  Γ_nested := B.Γ_nested

theorem withDiagChords_insideV (diag : Fin B.cells.length → ℕ → Fin B.M.F) (i : Fin (3 * n + 2)) :
    (B.withDiagChords diag).insideV i = B.insideV i := rfl

theorem withDiagChords_insideE (diag : Fin B.cells.length → ℕ → Fin B.M.F) (i : Fin (3 * n + 2)) :
    (B.withDiagChords diag).insideE i = B.insideE i := rfl

theorem withDiagChords_coreV (diag : Fin B.cells.length → ℕ → Fin B.M.F) :
    (B.withDiagChords diag).coreV = B.coreV := rfl

theorem withDiagChords_coreE (diag : Fin B.cells.length → ℕ → Fin B.M.F) :
    (B.withDiagChords diag).coreE = B.coreE := rfl

/-- Replace only the `face` numbers of `B.cells` (preserving `ports`, `verts`, `edges`, and all
refinements). -/
def withCellFaces (f : Fin B.cells.length → ℕ) : BandSphere G n :=
  let cells' : List Cell := List.ofFn fun k : Fin B.cells.length => { B.cells[k] with face := f k }
  have hlen : cells'.length = B.cells.length := List.length_ofFn
  have hget : ∀ (k : Fin cells'.length),
      cells'[k] = { B.cells[k.1]'(hlen ▸ k.2) with face := f ⟨k.1, hlen ▸ k.2⟩ } := fun k => by
    simp [cells']
  { M := B.M
    valid := B.valid
    sphere := B.sphere
    fOpen := B.fOpen
    fOut := B.fOut
    nodes_lt := B.nodes_lt
    cells := cells'
    refs := fun k =>
      let r := B.refs ⟨k.1, hlen ▸ k.2⟩
      let r' : CellRefinement B.M { B.cells[k.1]'(hlen ▸ k.2) with face := f ⟨k.1, hlen ▸ k.2⟩ } :=
        { faceA := r.faceA, faceB := r.faceB, chord := r.chord
          faceB_eq_of_ne_two := r.faceB_eq_of_ne_two
          faceA_ne_faceB_of_two := r.faceA_ne_faceB_of_two
          port_in_faceA := r.port_in_faceA, port_in_faceB := r.port_in_faceB
          chord_lab := r.chord_lab, chord_t0 := r.chord_t0
          chord_sameFace_faceA := r.chord_sameFace_faceA
          chord_t2_faceB_of_two := r.chord_t2_faceB_of_two
          chord_sameEdge_iff := r.chord_sameEdge_iff
          tri_boundary := r.tri_boundary, tri_t2_ne := r.tri_t2_ne }
      r'.cast (hget k).symm
    cell_ord := fun c hc => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hc
      exact B.cell_ord B.cells[k] (List.getElem_mem k.2)
    cell_nd := fun c hc => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hc
      exact B.cell_nd B.cells[k] (List.getElem_mem k.2)
    cell_faces := fun k₁ k₂ hne => by
      have hne' : (⟨k₁.1, hlen ▸ k₁.2⟩ : Fin B.cells.length) ≠ ⟨k₂.1, hlen ▸ k₂.2⟩ :=
        fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))
      simpa [CellRefinement.cast_faceA, CellRefinement.cast_faceB] using B.cell_faces _ _ hne'
    cell_open := fun k => by
      simpa [CellRefinement.cast_faceA, CellRefinement.cast_faceB] using B.cell_open ⟨k.1, hlen ▸ k.2⟩
    cell_chords := fun k₁ k₂ hne a ha b hb hab a' ha' b' hb' hab' => by
      have hne' : (⟨k₁.1, hlen ▸ k₁.2⟩ : Fin B.cells.length) ≠ ⟨k₂.1, hlen ▸ k₂.2⟩ :=
        fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))
      rw [hget k₁] at ha hb
      rw [hget k₂] at ha' hb'
      simpa [CellRefinement.cast_chord] using
        B.cell_chords ⟨k₁.1, hlen ▸ k₁.2⟩ ⟨k₂.1, hlen ▸ k₂.2⟩ hne' a ha b hb hab a' ha' b' hb' hab'
    cell_edges := fun c hc => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hc
      exact B.cell_edges B.cells[k] (List.getElem_mem k.2)
    cell_edisj := fun k₁ k₂ hne => by
      have hne' : (⟨k₁.1, hlen ▸ k₁.2⟩ : Fin B.cells.length) ≠ ⟨k₂.1, hlen ▸ k₂.2⟩ :=
        fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))
      rw [hget k₁, hget k₂]
      exact B.cell_edisj ⟨k₁.1, hlen ▸ k₁.2⟩ ⟨k₂.1, hlen ▸ k₂.2⟩ hne'
    cell_np := fun c hc => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hc
      exact B.cell_np B.cells[k] (List.getElem_mem k.2)
    cell_sh := fun k₁ k₂ hne => by
      have hne' : (⟨k₁.1, hlen ▸ k₁.2⟩ : Fin B.cells.length) ≠ ⟨k₂.1, hlen ▸ k₂.2⟩ :=
        fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))
      rw [hget k₁, hget k₂]
      exact B.cell_sh ⟨k₁.1, hlen ▸ k₁.2⟩ ⟨k₂.1, hlen ▸ k₂.2⟩ hne'
    ports := B.ports
    ports_nodup := B.ports_nodup
    ports_app := B.ports_app
    D := B.D
    Γ := B.Γ
    D_cyc := B.D_cyc
    D_disj := B.D_disj
    D_cov := fun i e he => by
      obtain ⟨k, hk⟩ := B.D_cov i e he
      refine ⟨⟨k.1, hlen.symm ▸ k.2⟩, ?_⟩
      rw [hget ⟨k.1, hlen.symm ▸ k.2⟩]
      exact hk
    ports_off := B.ports_off
    Γ_cyc := B.Γ_cyc
    Γ_len := B.Γ_len
    Γ_lab := B.Γ_lab
    Γ_nodes := B.Γ_nodes
    Γ_match := fun i ed hed => by
      obtain ⟨P, hP, hedP, hPv, hPe, hPf, hPl, hseg⟩ := B.Γ_match i ed hed
      refine ⟨P, hP, hedP, hPv, hPe, hPf, hPl, fun p q hp hq he hnp hnq hmid k hek => ?_⟩
      rw [hget k] at hek
      simpa [CellRefinement.cast_chord] using
        hseg p q hp hq he hnp hnq hmid ⟨k.1, hlen ▸ k.2⟩ hek
    Γ_sep := B.Γ_sep
    Γ_nested := B.Γ_nested }

theorem withCellFaces_insideV (f : Fin B.cells.length → ℕ) (i : Fin (3 * n + 2)) :
    (B.withCellFaces f).insideV i = B.insideV i := by
  ext v
  simp only [BandSphere.insideV, withCellFaces, CellRefinement.cast_faceA, Set.mem_ofPred_eq]
  constructor
  · rintro (h | ⟨k, hs, hv⟩ | h)
    · exact Or.inl h
    · have hk : k.1 < B.cells.length := by simpa using k.2
      exact Or.inr (Or.inl ⟨⟨k.1, hk⟩, hs, by simpa using hv⟩)
    · exact Or.inr (Or.inr h)
  · rintro (h | ⟨k, hs, hv⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨⟨k.1, by simp⟩, hs, by simpa using hv⟩)
    · exact Or.inr (Or.inr h)

theorem withCellFaces_insideE (f : Fin B.cells.length → ℕ) (i : Fin (3 * n + 2)) :
    (B.withCellFaces f).insideE i = B.insideE i := by
  ext e
  simp only [BandSphere.insideE, withCellFaces, CellRefinement.cast_faceA, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨k, hs, he⟩ | h)
    · have hk : k.1 < B.cells.length := by simpa using k.2
      exact Or.inl ⟨⟨k.1, hk⟩, hs, by simpa using he⟩
    · exact Or.inr h
  · rintro (⟨k, hs, he⟩ | h)
    · exact Or.inl ⟨⟨k.1, by simp⟩, hs, by simpa using he⟩
    · exact Or.inr h

theorem withCellFaces_coreV (f : Fin B.cells.length → ℕ) :
    (B.withCellFaces f).coreV = B.coreV := by
  ext v
  simp only [BandSphere.coreV, withCellFaces, CellRefinement.cast_faceA, Set.mem_ofPred_eq]
  constructor
  · rintro (h | ⟨k, hs, hv⟩)
    · exact Or.inl h
    · have hk : k.1 < B.cells.length := by simpa using k.2
      exact Or.inr ⟨⟨k.1, hk⟩, hs, by simpa using hv⟩
  · rintro (h | ⟨k, hs, hv⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨k.1, by simp⟩, hs, by simpa using hv⟩

theorem withCellFaces_coreE (f : Fin B.cells.length → ℕ) :
    (B.withCellFaces f).coreE = B.coreE := by
  ext e
  simp only [BandSphere.coreE, withCellFaces, CellRefinement.cast_faceA, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hs, he⟩
    have hk : k.1 < B.cells.length := by simpa using k.2
    exact ⟨⟨k.1, hk⟩, hs, by simpa using he⟩
  · rintro ⟨k, hs, he⟩
    exact ⟨⟨k.1, by simp⟩, hs, by simpa using he⟩

/-! ### 5. Replacing the `3n + 2` traces `Γ` with `OnCycle`-equivalent traces -/

private theorem onCycle_sameEdge_lab {M : NodeMap} (hM : M.IsValid) {C : List (Fin M.F)}
    {c : Fin M.F} (hc : M.toMap.OnCycle C c) :
    ∃ c' ∈ C, (M.lab c = M.lab c' ∧ M.lab (M.t0 c) = M.lab (M.t0 c')) ∨
      (M.lab c = M.lab (M.t0 c') ∧ M.lab (M.t0 c) = M.lab c') := by
  obtain ⟨c', hc', hse⟩ := hc
  refine ⟨c', hc', ?_⟩
  have hstep : ∀ a b : Fin M.F, Relation.EqvGen M.eStep a b →
      (M.lab a = M.lab b ∧ M.lab (M.t0 a) = M.lab (M.t0 b)) ∨
      (M.lab a = M.lab (M.t0 b) ∧ M.lab (M.t0 a) = M.lab b) := by
    intro a b h
    induction h with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · exact Or.inr ⟨by rw [hM.1.t0_t0], rfl⟩
      · exact Or.inl ⟨(hM.2.1 u).2.symm, by rw [hM.1.t0_t2, (hM.2.1 (M.t0 u)).2]⟩
    | refl u => exact Or.inl ⟨rfl, rfl⟩
    | symm u v _ ih =>
      rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr ⟨h2.symm, h1.symm⟩
    | trans u v w _ _ ih1 ih2 =>
      rcases ih1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases ih2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · exact Or.inl ⟨a1.trans b1, a2.trans b2⟩
      · exact Or.inr ⟨a1.trans b1, a2.trans b2⟩
      · exact Or.inr ⟨a1.trans b2, a2.trans b1⟩
      · exact Or.inl ⟨a1.trans b2, a2.trans b1⟩
  exact hstep c c' (Map.sameEdge_iff_eqvGen.mp hse.symm)

private theorem lab_eq_of_sameVertex' {M : NodeMap} (hM : M.IsValid) {a b : Fin M.F}
    (h : M.SameVertex a b) : M.lab a = M.lab b := by
  have hgen := Map.sameVertex_iff_eqvGen.mp h
  clear h
  induction hgen with
  | rel u v huv =>
    rcases huv with rfl | rfl
    · exact (hM.2.1 u).1.symm
    · exact (hM.2.1 u).2.symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private theorem mem_cycle_lab_t0_exists {M : NodeMap} (hM : M.IsValid) {C : List (Fin M.F)}
    (hC : M.toMap.IsCycle C) {c : Fin M.F} (hc : c ∈ C) :
    ∃ c₂ ∈ C, M.lab c₂ = M.lab (M.t0 c) := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
  let nxt : ℕ := (j + 1) % C.length
  have hnxt : nxt < C.length := Nat.mod_lt _ hC.1
  refine ⟨C[nxt]'hnxt, List.getElem_mem hnxt, ?_⟩
  have hsv : M.SameVertex (C[nxt]'hnxt) (M.t0 (C[j]'hj)) := (hC.2.2.2 ⟨j, hj⟩).symm
  exact lab_eq_of_sameVertex' hM hsv

/-- Replace the `3n + 2` traces `B.Γ` by any `OnCycle`-equivalent simple cycles `Γ'` of length
`≥ 4`, preserving `insideV`, `insideE`, `coreV`, and `coreE`. -/
def withTracesOfOnCycle (Γ' : Fin (3 * n + 2) → List (Fin B.M.F))
    (hcyc : ∀ i, B.M.IsCycle (Γ' i))
    (hlen : ∀ i, 4 ≤ (Γ' i).length)
    (honC : ∀ i z, B.M.OnCycle (Γ' i) z ↔ B.M.OnCycle (B.Γ i) z) : BandSphere G n :=
  have hsfs : ∀ i z w, B.M.SameFaceSide (Γ' i) z w ↔ B.M.SameFaceSide (B.Γ i) z w := fun i =>
    Map.sameFaceSide_iff_of_onCycle_iff (honC i)
  have hlab : ∀ i c, c ∈ Γ' i →
      (∃ v ∈ (B.D i).verts, B.M.lab c = some v) ∧
      ∃ v ∈ (B.D i).verts, B.M.lab (B.M.t0 c) = some v := fun i c hc => by
    have hon : B.M.OnCycle (B.Γ i) c := (honC i c).mp ⟨c, hc, B.M.sameEdge_refl c⟩
    obtain ⟨c', hc', hpair⟩ := onCycle_sameEdge_lab B.valid hon
    obtain ⟨h1, h2⟩ := B.Γ_lab i c' hc'
    rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨by rwa [ha], by rwa [hb]⟩
    · exact ⟨by rwa [ha], by rwa [hb]⟩
  have hnodes : ∀ i v, (∃ c ∈ Γ' i, B.M.lab c = some v) ↔ v ∈ (B.D i).verts ∧ B.M.IsNode v := by
    intro i v
    rw [← B.Γ_nodes i v]
    constructor
    · rintro ⟨c, hc, hlc⟩
      have hon : B.M.OnCycle (B.Γ i) c := (honC i c).mp ⟨c, hc, B.M.sameEdge_refl c⟩
      obtain ⟨c', hc', ⟨ha, _⟩ | ⟨ha, _⟩⟩ := onCycle_sameEdge_lab B.valid hon
      · exact ⟨c', hc', ha ▸ hlc⟩
      · obtain ⟨c₂, hc₂, h2⟩ := mem_cycle_lab_t0_exists B.valid (B.Γ_cyc i) hc'
        exact ⟨c₂, hc₂, h2.trans (ha ▸ hlc)⟩
    · rintro ⟨c, hc, hlc⟩
      have hon : B.M.OnCycle (Γ' i) c := (honC i c).mpr ⟨c, hc, B.M.sameEdge_refl c⟩
      obtain ⟨c', hc', ⟨ha, _⟩ | ⟨ha, _⟩⟩ := onCycle_sameEdge_lab B.valid hon
      · exact ⟨c', hc', ha ▸ hlc⟩
      · obtain ⟨c₂, hc₂, h2⟩ := mem_cycle_lab_t0_exists B.valid (hcyc i) hc'
        exact ⟨c₂, hc₂, h2.trans (ha ▸ hlc)⟩
  have hmatch : ∀ i, PieceChordMatch G B.M B.cells B.refs (B.D i) (Γ' i) := by
    intro i ed hed
    obtain ⟨P, hP, hedP, hPv, hPe, hPf, hPl, hseg⟩ := B.Γ_match i ed hed
    exact ⟨P, hP, hedP, hPv, hPe, hPf, hPl, fun p q hp hq he hnp hnq hmid k hek =>
      (honC i _).mpr (hseg p q hp hq he hnp hnq hmid k hek)⟩
  { M := B.M, valid := B.valid, sphere := B.sphere, fOpen := B.fOpen, fOut := B.fOut
    nodes_lt := B.nodes_lt, cells := B.cells, refs := B.refs
    cell_ord := B.cell_ord, cell_nd := B.cell_nd, cell_faces := B.cell_faces
    cell_open := B.cell_open, cell_chords := B.cell_chords, cell_edges := B.cell_edges
    cell_edisj := B.cell_edisj, cell_np := B.cell_np, cell_sh := B.cell_sh
    ports := B.ports, ports_nodup := B.ports_nodup, ports_app := B.ports_app
    D := B.D, Γ := Γ', D_cyc := B.D_cyc, D_disj := B.D_disj, D_cov := B.D_cov
    ports_off := B.ports_off, Γ_cyc := hcyc, Γ_len := hlen, Γ_lab := hlab
    Γ_nodes := hnodes, Γ_match := hmatch
    Γ_sep := fun i h => B.Γ_sep i ((hsfs i B.fOpen B.fOut).mp h)
    Γ_nested := fun i j hij z hz => (hsfs j z B.fOpen).mpr (B.Γ_nested i j hij z ((hsfs i z B.fOpen).mp hz)) }

theorem withTracesOfOnCycle_insideV {Γ' : Fin (3 * n + 2) → List (Fin B.M.F)}
    (hcyc : ∀ i, B.M.IsCycle (Γ' i)) (hlen : ∀ i, 4 ≤ (Γ' i).length)
    (honC : ∀ i z, B.M.OnCycle (Γ' i) z ↔ B.M.OnCycle (B.Γ i) z) (i : Fin (3 * n + 2)) :
    (B.withTracesOfOnCycle Γ' hcyc hlen honC).insideV i = B.insideV i := by
  have hsfs := Map.sameFaceSide_iff_of_onCycle_iff (honC i)
  ext v; simp only [BandSphere.insideV, withTracesOfOnCycle, onChosenSide, Set.mem_ofPred_eq, hsfs]

theorem withTracesOfOnCycle_insideE {Γ' : Fin (3 * n + 2) → List (Fin B.M.F)}
    (hcyc : ∀ i, B.M.IsCycle (Γ' i)) (hlen : ∀ i, 4 ≤ (Γ' i).length)
    (honC : ∀ i z, B.M.OnCycle (Γ' i) z ↔ B.M.OnCycle (B.Γ i) z) (i : Fin (3 * n + 2)) :
    (B.withTracesOfOnCycle Γ' hcyc hlen honC).insideE i = B.insideE i := by
  have hsfs := Map.sameFaceSide_iff_of_onCycle_iff (honC i)
  ext e; simp only [BandSphere.insideE, withTracesOfOnCycle, onChosenSide, Set.mem_ofPred_eq, hsfs]

theorem withTracesOfOnCycle_coreV {Γ' : Fin (3 * n + 2) → List (Fin B.M.F)}
    (hcyc : ∀ i, B.M.IsCycle (Γ' i)) (hlen : ∀ i, 4 ≤ (Γ' i).length)
    (honC : ∀ i z, B.M.OnCycle (Γ' i) z ↔ B.M.OnCycle (B.Γ i) z) :
    (B.withTracesOfOnCycle Γ' hcyc hlen honC).coreV = B.coreV := by
  have hsfs := Map.sameFaceSide_iff_of_onCycle_iff (honC (BandSphere.top n))
  ext v
  simp only [BandSphere.coreV, withTracesOfOnCycle, onChosenSide, Set.mem_ofPred_eq,
    hsfs, honC (BandSphere.top n)]

theorem withTracesOfOnCycle_coreE {Γ' : Fin (3 * n + 2) → List (Fin B.M.F)}
    (hcyc : ∀ i, B.M.IsCycle (Γ' i)) (hlen : ∀ i, 4 ≤ (Γ' i).length)
    (honC : ∀ i z, B.M.OnCycle (Γ' i) z ↔ B.M.OnCycle (B.Γ i) z) :
    (B.withTracesOfOnCycle Γ' hcyc hlen honC).coreE = B.coreE := by
  have hsfs := Map.sameFaceSide_iff_of_onCycle_iff (honC (BandSphere.top n))
  ext e
  simp only [BandSphere.coreE, withTracesOfOnCycle, onChosenSide, Set.mem_ofPred_eq, hsfs]

end BandSphere

/-! ## 2. Functoriality of `NodeMap.splitSide` under `NodeMapIso` and `OnCycle`-equivalence -/

private theorem simpleFace_sameVertex_eq_or_t1 {M : Map} (hM : M.IsClosed) {x a b : Fin M.F}
    (hS : M.IsSimpleFace x) (ha : M.SameFace x a) (hb : M.SameFace x b) (hv : M.SameVertex a b) :
    b = a ∨ b = M.t1 a := by
  have hfl_pos : 0 < M.faceLength x := hM.faceLength_pos x
  have hrep : ∀ z : Fin M.F, M.SameFace x z →
      ∃ i : Fin (M.faceLength x), z = M.faceStep^[i.1] x ∨ z = M.t1 (M.faceStep^[i.1] x) := by
    intro z hz
    obtain ⟨⟨i, flag⟩, hfe⟩ := (Map.faceFlagsEquiv hM x).surjective ⟨z, hz⟩
    cases flag with
    | false =>
      have hval : z = M.faceStep^[i.1] x := by
        have := congrArg Subtype.val hfe
        rw [Map.faceFlagsEquiv_apply_false] at this
        exact this.symm
      exact ⟨i, Or.inl hval⟩
    | true =>
      have hval : z = M.t0 (M.faceStep^[i.1] x) := by
        have := congrArg Subtype.val hfe
        rw [Map.faceFlagsEquiv_apply_true] at this
        exact this.symm
      refine ⟨⟨(i.1 + 1) % M.faceLength x, Nat.mod_lt _ hfl_pos⟩, Or.inr ?_⟩
      have hstep : M.faceStep^[i.1 + 1] x = M.t1 (M.t0 (M.faceStep^[i.1] x)) := by
        rw [Function.iterate_succ_apply']; rfl
      rw [hval, Map.faceStep_iterate_mod_faceLength, hstep, hM.t1_t1]
  obtain ⟨i, hi⟩ := hrep a ha
  obtain ⟨j, hj⟩ := hrep b hb
  have hsa : M.SameVertex (M.faceStep^[i.1] x) a := by
    rcases hi with rfl | rfl
    · exact M.sameVertex_refl _
    · exact M.sameVertex_t1 _
  have hsb : M.SameVertex b (M.faceStep^[j.1] x) := by
    rcases hj with rfl | rfl
    · exact M.sameVertex_refl _
    · exact (M.sameVertex_t1 _).symm
  have hij : i = j := hS.2 i j ((hsa.trans hv).trans hsb)
  subst hij
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr (hM.t1_t1 _).symm
  · exact Or.inl rfl

/-- Functoriality of `NodeMap.splitSide`: an isomorphism `φ : NodeMapIso M₁ M₂` sending a simple
cycle `C₁` to an `OnCycle`-equivalent simple cycle `C₂` lifts to an isomorphism
`ψ : NodeMapIso (M₁.splitSide ... C₁ f₁) (M₂.splitSide ... C₂ (φ.e f₁))` mapping `splitIn z` to
`splitIn (φ.e z)` and sending `splitBdryFlag` into the boundary face of the target cut. -/
theorem splitSide_iso_of_onCycle {M₁ M₂ : NodeMap} (φ : NodeMapIso M₁ M₂)
    (hM₁ : M₁.IsValid) (hχ₁ : M₁.eulerChar = 2)
    {C₁ : List (Fin M₁.F)} (hC₁ : M₁.toMap.IsCycle C₁)
    {C₂ : List (Fin M₂.F)} (hC₂ : M₂.toMap.IsCycle C₂)
    (honC : ∀ z : Fin M₁.F, M₂.toMap.OnCycle C₂ (φ.e z) ↔ M₁.toMap.OnCycle C₁ z)
    (f₁ : Fin M₁.F) :
    let hM₂ : M₂.IsValid := φ.isValid_of hM₁
    let hχ₂ : M₂.eulerChar = 2 := φ.eulerChar_eq.trans hχ₁
    let S₁ := M₁.splitSide hM₁ hχ₁ C₁ hC₁ f₁
    let S₂ := M₂.splitSide hM₂ hχ₂ C₂ hC₂ (φ.e f₁)
    ∃ ψ : NodeMapIso S₁ S₂,
      (∀ z hz, ∃ hz', ψ.e (M₁.toMap.splitIn hM₁.1 hχ₁ C₁ hC₁ f₁ z hz) =
        M₂.toMap.splitIn hM₂.1 hχ₂ C₂ hC₂ (φ.e f₁) (φ.e z) hz') ∧
      S₂.SameFace (ψ.e (M₁.toMap.splitBdryFlag hM₁.1 hχ₁ C₁ hC₁ f₁))
        (M₂.toMap.splitBdryFlag hM₂.1 hχ₂ C₂ hC₂ (φ.e f₁)) := by
  intro hM₂ hχ₂ S₁ S₂
  have hsfs_fwd : ∀ a b : Fin M₁.F,
      M₁.toMap.SameFaceSide C₁ a b → M₂.toMap.SameFaceSide C₂ (φ.e a) (φ.e b) := by
    intro a b h
    induction h with
    | rel u v huv =>
      apply Relation.EqvGen.rel
      rcases huv with hsf | ⟨ht2, hno⟩
      · left
        rcases hsf with rfl | rfl
        · exact Or.inl (φ.map_t0 u).symm
        · exact Or.inr (φ.map_t1 u).symm
      · exact Or.inr ⟨by rw [ht2, ← φ.map_t2], fun hc => hno ((honC u).mp hc)⟩
    | refl u => exact Relation.EqvGen.refl _
    | symm u v _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans u v w _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have hsfs_bwd : ∀ a b : Fin M₂.F,
      M₂.toMap.SameFaceSide C₂ a b → M₁.toMap.SameFaceSide C₁ (φ.e.symm a) (φ.e.symm b) := by
    intro a b h
    induction h with
    | rel u v huv =>
      apply Relation.EqvGen.rel
      rcases huv with hsf | ⟨ht2, hno⟩
      · left
        rcases hsf with rfl | rfl
        · exact Or.inl (φ.e.injective (by rw [Equiv.apply_symm_apply, ← φ.map_t0, Equiv.apply_symm_apply]))
        · exact Or.inr (φ.e.injective (by rw [Equiv.apply_symm_apply, ← φ.map_t1, Equiv.apply_symm_apply]))
      · refine Or.inr ⟨?_, fun hc => hno (by rw [← Equiv.apply_symm_apply φ.e u]; exact (honC _).mpr hc)⟩
        rw [ht2]
        exact φ.e.injective (by rw [Equiv.apply_symm_apply, ← φ.map_t2, Equiv.apply_symm_apply])
    | refl u => exact Relation.EqvGen.refl _
    | symm u v _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans u v w _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have hsfs : ∀ a b : Fin M₁.F,
      M₂.toMap.SameFaceSide C₂ (φ.e a) (φ.e b) ↔ M₁.toMap.SameFaceSide C₁ a b := fun a b =>
    ⟨fun h => by simpa using hsfs_bwd (φ.e a) (φ.e b) h, hsfs_fwd a b⟩
  have honSide : ∀ z : Fin M₁.F,
      onChosenSide M₂.toMap C₂ (φ.e f₁) (φ.e z) ↔ onChosenSide M₁.toMap C₁ f₁ z := fun z =>
    hsfs z f₁
  have hmem_fwd : ∀ z : Fin M₁.F,
      (onChosenSide M₁.toMap C₁ f₁ z ∨ M₁.toMap.OnCycle C₁ z) →
      (onChosenSide M₂.toMap C₂ (φ.e f₁) (φ.e z) ∨ M₂.toMap.OnCycle C₂ (φ.e z)) := fun z hz =>
    hz.elim (fun h => Or.inl ((honSide z).mpr h)) (fun h => Or.inr ((honC z).mpr h))
  have hmem_bwd : ∀ z : Fin M₂.F,
      (onChosenSide M₂.toMap C₂ (φ.e f₁) z ∨ M₂.toMap.OnCycle C₂ z) →
      (onChosenSide M₁.toMap C₁ f₁ (φ.e.symm z) ∨ M₁.toMap.OnCycle C₁ (φ.e.symm z)) := fun z hz => by
    have hz' : onChosenSide M₂.toMap C₂ (φ.e f₁) (φ.e (φ.e.symm z)) ∨ M₂.toMap.OnCycle C₂ (φ.e (φ.e.symm z)) := by
      simpa using hz
    exact hz'.elim (fun h => Or.inl ((honSide _).mp h)) (fun h => Or.inr ((honC _).mp h))
  let toF : Fin S₁.F → Fin S₂.F := fun x =>
    M₂.toMap.splitIn hM₂.1 hχ₂ C₂ hC₂ (φ.e f₁)
      (φ.e (M₁.toMap.splitOut hM₁.1 hχ₁ C₁ hC₁ f₁ x))
      (hmem_fwd _ (Map.splitOut_mem hM₁.1 hχ₁ hC₁ x))
  let invF : Fin S₂.F → Fin S₁.F := fun y =>
    M₁.toMap.splitIn hM₁.1 hχ₁ C₁ hC₁ f₁
      (φ.e.symm (M₂.toMap.splitOut hM₂.1 hχ₂ C₂ hC₂ (φ.e f₁) y))
      (hmem_bwd _ (Map.splitOut_mem hM₂.1 hχ₂ hC₂ y))
  have hto_out : ∀ x, M₂.toMap.splitOut hM₂.1 hχ₂ C₂ hC₂ (φ.e f₁) (toF x) =
      φ.e (M₁.toMap.splitOut hM₁.1 hχ₁ C₁ hC₁ f₁ x) := fun x =>
    Map.splitOut_splitIn hM₂.1 hχ₂ hC₂ _ _
  have hinv_out : ∀ y, M₁.toMap.splitOut hM₁.1 hχ₁ C₁ hC₁ f₁ (invF y) =
      φ.e.symm (M₂.toMap.splitOut hM₂.1 hχ₂ C₂ hC₂ (φ.e f₁) y) := fun y =>
    Map.splitOut_splitIn hM₁.1 hχ₁ hC₁ _ _
  let e : Fin S₁.F ≃ Fin S₂.F :=
    { toFun := toF
      invFun := invF
      left_inv := fun x => Map.splitOut_injective hM₁.1 hχ₁ hC₁ (by rw [hinv_out, hto_out, Equiv.symm_apply_apply])
      right_inv := fun y => Map.splitOut_injective hM₂.1 hχ₂ hC₂ (by rw [hto_out, hinv_out, Equiv.apply_symm_apply]) }
  have hS₁_cl : S₁.toMap.IsClosed := Map.splitSide_isClosed hM₁.1 hχ₁ hC₁
  have hS₂_cl : S₂.toMap.IsClosed := Map.splitSide_isClosed hM₂.1 hχ₂ hC₂
  let ψ : NodeMapIso S₁ S₂ :=
    { toMapIso :=
      { equiv := e
        map_t0 := fun x => Map.splitOut_injective hM₂.1 hχ₂ hC₂ (by
          change M₂.toMap.splitOut hM₂.1 hχ₂ C₂ hC₂ (φ.e f₁) (toF (S₁.t0 x)) =
            M₂.toMap.splitOut hM₂.1 hχ₂ C₂ hC₂ (φ.e f₁) (S₂.t0 (toF x))
          rw [hto_out]
          dsimp only [S₁, S₂, NodeMap.splitSide]
          rw [Map.splitSide_t0_out hM₁.1 hχ₁ hC₁ x, Map.splitSide_t0_out hM₂.1 hχ₂ hC₂ (toF x),
            hto_out, φ.map_t0])
        map_t2 := fun x => Map.splitOut_injective hM₂.1 hχ₂ hC₂ (by
          change M₂.toMap.splitOut hM₂.1 hχ₂ C₂ hC₂ (φ.e f₁) (toF (S₁.t2 x)) =
            M₂.toMap.splitOut hM₂.1 hχ₂ C₂ hC₂ (φ.e f₁) (S₂.t2 (toF x))
          rw [hto_out]
          dsimp only [S₁, S₂, NodeMap.splitSide]
          rw [Map.splitSide_t2_out hM₁.1 hχ₁ hC₁ x, Map.splitSide_t2_out hM₂.1 hχ₂ hC₂ (toF x),
            hto_out, φ.map_t2])
        map_t1 := fun x => by
          change toF (S₁.t1 x) = S₂.t1 (toF x)
          by_cases hin : onChosenSide M₁.toMap C₁ f₁ (M₁.toMap.splitOut hM₁.1 hχ₁ C₁ hC₁ f₁ x)
          · apply Map.splitOut_injective hM₂.1 hχ₂ hC₂
            have hin2 : onChosenSide M₂.toMap C₂ (φ.e f₁) (M₂.toMap.splitOut hM₂.1 hχ₂ C₂ hC₂ (φ.e f₁) (toF x)) := by
              rw [hto_out]; exact (honSide _).mpr hin
            rw [hto_out]
            dsimp only [S₁, S₂, NodeMap.splitSide]
            rw [Map.splitSide_t1_inSide hM₁.1 hχ₁ hC₁ x hin,
              Map.splitSide_t1_inSide hM₂.1 hχ₂ hC₂ (toF x) hin2, hto_out, φ.map_t1]
          · have hnot1 : ¬ onChosenSide M₁.toMap C₁ f₁ (M₁.toMap.splitOut hM₁.1 hχ₁ C₁ hC₁ f₁ (S₁.t1 x)) := by
              intro h1
              have ht1 := Map.splitSide_t1_inSide hM₁.1 hχ₁ hC₁ (S₁.t1 x) h1
              have hinv1 : (M₁.toMap.splitSide hM₁.1 hχ₁ C₁ hC₁ f₁).t1 (S₁.t1 x) = x := hS₁_cl.t1_t1 x
              rw [hinv1] at ht1
              have : onChosenSide M₁.toMap C₁ f₁ (M₁.t1 (M₁.toMap.splitOut hM₁.1 hχ₁ C₁ hC₁ f₁ (S₁.t1 x))) :=
                Relation.EqvGen.trans _ _ _
                  (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl)))) h1
              exact hin (ht1 ▸ this)
            have hsf_x : S₂.SameFace (M₂.toMap.splitBdryFlag hM₂.1 hχ₂ C₂ hC₂ (φ.e f₁)) (toF x) :=
              (Map.splitSide_bdryFace_iff hM₂.1 hχ₂ hC₂ (toF x)).mpr (by rw [hto_out]; exact fun h => hin ((honSide _).mp h))
            have hsf_tx : S₂.SameFace (M₂.toMap.splitBdryFlag hM₂.1 hχ₂ C₂ hC₂ (φ.e f₁)) (toF (S₁.t1 x)) :=
              (Map.splitSide_bdryFace_iff hM₂.1 hχ₂ hC₂ (toF (S₁.t1 x))).mpr (by rw [hto_out]; exact fun h => hnot1 ((honSide _).mp h))
            have hsv1 : M₁.SameVertex (M₁.toMap.splitOut hM₁.1 hχ₁ C₁ hC₁ f₁ x)
                (M₁.toMap.splitOut hM₁.1 hχ₁ C₁ hC₁ f₁ (S₁.t1 x)) :=
              Map.splitSide_sameVertex_imp hM₁.1 hχ₁ hC₁ (S₁.toMap.sameVertex_t1 x)
            have hsv2 : S₂.SameVertex (toF x) (toF (S₁.t1 x)) :=
              (Map.splitSide_sameVertex_iff hM₂.1 hχ₂ hC₂ (toF x) (toF (S₁.t1 x))).mpr (by
                rw [hto_out, hto_out]; exact (φ.sameVertex_iff _ _).mpr hsv1)
            have hne : toF (S₁.t1 x) ≠ toF x := fun heq =>
              (hS₁_cl.2.2.1 x).2.1 (e.injective heq)
            rcases simpleFace_sameVertex_eq_or_t1 hS₂_cl (Map.splitSide_bdryFace_isSimple hM₂.1 hχ₂ hC₂)
                hsf_x hsf_tx hsv2 with h | h
            · exact (hne h).elim
            · exact h }
      map_lab := fun x => by
        change M₂.lab (M₂.toMap.splitOut hM₂.1 hχ₂ C₂ hC₂ (φ.e f₁) (toF x)) =
          M₁.lab (M₁.toMap.splitOut hM₁.1 hχ₁ C₁ hC₁ f₁ x)
        rw [hto_out, φ.map_lab] }
  refine ⟨ψ, fun z hz => ⟨hmem_fwd z hz, ?_⟩, ?_⟩
  · apply Map.splitOut_injective hM₂.1 hχ₂ hC₂
    have h1 : M₂.toMap.splitOut hM₂.1 hχ₂ C₂ hC₂ (φ.e f₁) (ψ.e (M₁.toMap.splitIn hM₁.1 hχ₁ C₁ hC₁ f₁ z hz)) =
        φ.e (M₁.toMap.splitOut hM₁.1 hχ₁ C₁ hC₁ f₁ (M₁.toMap.splitIn hM₁.1 hχ₁ C₁ hC₁ f₁ z hz)) :=
      hto_out _
    rw [Map.splitOut_splitIn hM₁.1 hχ₁ hC₁ z hz] at h1
    exact h1.trans (Map.splitOut_splitIn hM₂.1 hχ₂ hC₂ (φ.e z) (hmem_fwd z hz)).symm
  · have hnot_b1 : ¬ onChosenSide M₁.toMap C₁ f₁
        (M₁.toMap.splitOut hM₁.1 hχ₁ C₁ hC₁ f₁ (M₁.toMap.splitBdryFlag hM₁.1 hχ₁ C₁ hC₁ f₁)) :=
      (Map.splitSide_bdryFace_iff hM₁.1 hχ₁ hC₁ _).mp (S₁.toMap.sameFace_refl _)
    have h1 := hto_out (M₁.toMap.splitBdryFlag hM₁.1 hχ₁ C₁ hC₁ f₁)
    refine ((Map.splitSide_bdryFace_iff hM₂.1 hχ₂ hC₂ _).mpr ?_).symm
    change ¬ onChosenSide M₂.toMap C₂ (φ.e f₁)
      (M₂.toMap.splitOut hM₂.1 hχ₂ C₂ hC₂ (φ.e f₁) (toF (M₁.toMap.splitBdryFlag hM₁.1 hχ₁ C₁ hC₁ f₁)))
    rw [h1]
    exact fun h => hnot_b1 ((honSide _).mp h)

end

end MinorDecomp
