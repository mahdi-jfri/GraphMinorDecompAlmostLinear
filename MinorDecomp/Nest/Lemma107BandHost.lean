module

public import MinorDecomp.Nest.Lemma107BandPic
public import MinorDecomp.Nest.Lemma107PlanarCore
import MinorDecomp.Wram.FastArithHook

/-!
# Filling the vortex cells of the host

The rendition `B` of Lemma 10.7 is the host rendition with new contents in its
vortex cells: the vortex of each opening and the part of the inner region assigned to it. The
vertices of the region that get no opening go to one new cell with no terminals.

`hostFill` does this for any bordered rendition `H` with injective vortex cells `hole o` that hold
no edges. The new content of `hole o` is `(Vh o, Eh o)`, and the new cell with no terminals holds
`(Vf, Ef)`. The new cell needs a face of its own, a monogon added inside the outer face
(`addFreeZeroPortFace`), which keeps the surface. The conditions say that the new contents are
disjoint from each other and from the host, except at the terminals of the vortex cells, and that
together with the host they cover the new graph.
-/

namespace MinorDecomp

public section

/-- The vertices of a set below `n`, as a list. -/
@[expose] noncomputable def setList (N : ℕ) (X : Set ℕ) : List ℕ :=
  open Classical in (List.range N).filter fun v => decide (v ∈ X)

theorem mem_setList {N : ℕ} {X : Set ℕ} {v : ℕ} (hX : ∀ x ∈ X, x < N) :
    v ∈ setList N X ↔ v ∈ X := by
  classical
  unfold setList
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hX v h, h⟩⟩

/-- The outputs of `hostFill`. -/
structure HostFillOut (G : Graph) (V E : Set ℕ) (Ω : List ℕ) (H : Rendition) {k : ℕ}
    (hole : Fin k → Fin H.cells.length) (Vh Eh : Fin k → Set ℕ) where
  B : Rendition
  holes : Fin k → Fin B.cells.length
  rend : B.IsBorderedRenditionOn G V E Ω
  euler : B.map.eulerChar = H.map.eulerChar
  orient : B.map.IsOrientable ↔ H.map.IsOrientable
  holes_inj : Function.Injective holes
  holes_disj : ∀ o₁ o₂, o₁ ≠ o₂ →
    ∀ (h₁ : B.cells[holes o₁].face < B.map.F) (h₂ : B.cells[holes o₂].face < B.map.F)
      (z₁ z₂ : Fin B.map.F), B.map.SameFace ⟨_, h₁⟩ z₁ → B.map.SameFace ⟨_, h₂⟩ z₂ →
      ¬ B.map.SameVertex z₁ z₂
  ordinary : ∀ i : Fin B.cells.length, (∀ o, i ≠ holes o) → B.cells[i].IsOrdinary
  hole_verts : ∀ o v, v ∈ B.cells[holes o].verts ↔ v ∈ Vh o
  hole_edges : ∀ o e, e ∈ B.cells[holes o].edges ↔ e ∈ Eh o
  hole_ports : ∀ o, B.cells[holes o].ports = H.cells[hole o].ports

namespace HostFill

variable {G : Graph} {V₀ E₀ V E : Set ℕ} {Ω : List ℕ} {H : Rendition} {k : ℕ}
  {hole : Fin k → Fin H.cells.length}

/-- The vortex cell at index `i`, if any. -/
noncomputable def holeOf (hole : Fin k → Fin H.cells.length) (i : Fin H.cells.length) :
    Option (Fin k) :=
  open Classical in if h : ∃ o, hole o = i then some h.choose else none

theorem holeOf_hole (hinj : Function.Injective hole) (o : Fin k) :
    holeOf hole (hole o) = some o := by
  classical
  have h : ∃ o', hole o' = hole o := ⟨o, rfl⟩
  unfold holeOf
  rw [dif_pos h]
  exact congrArg some (hinj h.choose_spec)

theorem holeOf_some {i : Fin H.cells.length} {o : Fin k} (h : holeOf hole i = some o) :
    hole o = i := by
  classical
  unfold holeOf at h
  split_ifs at h with hex
  · cases h
    exact hex.choose_spec

end HostFill

open HostFill in
/-- **Filling the vortex cells of a bordered rendition.** -/
theorem hostFill {G : Graph} {V₀ E₀ V E : Set ℕ} {Ω : List ℕ} {H : Rendition} {k : ℕ}
    (hH : H.IsBorderedRenditionOn G V₀ E₀ Ω)
    (hole : Fin k → Fin H.cells.length) (hinj : Function.Injective hole)
    (hhole_edges : ∀ o, H.cells[hole o].edges = [])
    (hhole_ord : ∀ i : Fin H.cells.length, (∀ o, i ≠ hole o) → H.cells[i].IsOrdinary)
    (hhole_disj : ∀ o₁ o₂, o₁ ≠ o₂ →
      ∀ (h₁ : H.cells[hole o₁].face < H.map.F) (h₂ : H.cells[hole o₂].face < H.map.F)
        (z₁ z₂ : Fin H.map.F), H.map.SameFace ⟨_, h₁⟩ z₁ → H.map.SameFace ⟨_, h₂⟩ z₂ →
        ¬ H.map.SameVertex z₁ z₂)
    (Vh Eh : Fin k → Set ℕ) (Vf Ef : Set ℕ)
    (hV_lt : ∀ v ∈ V, v < G.n) (hE_lt : ∀ e ∈ E, e < G.m)
    (hV₀ : ∀ v ∈ V₀, v ∈ V) (hE₀ : ∀ e ∈ E₀, e ∈ E)
    (hVh : ∀ o, ∀ v ∈ Vh o, v ∈ V) (hVf : ∀ v ∈ Vf, v ∈ V)
    (hholeV : ∀ o, ∀ v ∈ H.cells[hole o].verts, v ∈ Vh o)
    (hVh_V₀ : ∀ o, ∀ v ∈ Vh o, v ∈ V₀ → v ∈ H.cells[hole o].ports)
    (hVh_disj : ∀ o o', o ≠ o' → ∀ v ∈ Vh o, v ∉ Vh o')
    (hVf_V₀ : ∀ v ∈ Vf, v ∉ V₀) (hVf_Vh : ∀ v ∈ Vf, ∀ o, v ∉ Vh o)
    (hV_cov : ∀ v ∈ V, v ∈ V₀ ∨ (∃ o, v ∈ Vh o) ∨ v ∈ Vf)
    (hEh : ∀ o, ∀ e ∈ Eh o, ∃ h : e < G.m, e ∈ E ∧
      (G.edge ⟨e, h⟩).1 ∈ Vh o ∧ (G.edge ⟨e, h⟩).2 ∈ Vh o)
    (hEf : ∀ e ∈ Ef, ∃ h : e < G.m, e ∈ E ∧ (G.edge ⟨e, h⟩).1 ∈ Vf ∧ (G.edge ⟨e, h⟩).2 ∈ Vf)
    (hEh_disj : ∀ o o', o ≠ o' → ∀ e ∈ Eh o, e ∉ Eh o')
    (hEh_E₀ : ∀ o, ∀ e ∈ Eh o, e ∉ E₀) (hEf_E₀ : ∀ e ∈ Ef, e ∉ E₀)
    (hEf_Eh : ∀ e ∈ Ef, ∀ o, e ∉ Eh o)
    (hE_cov : ∀ e ∈ E, e ∈ E₀ ∨ (∃ o, e ∈ Eh o) ∨ e ∈ Ef) :
    Nonempty (HostFillOut G V E Ω H hole Vh Eh) := by
  classical
  obtain ⟨hval, hnodeV, ⟨hout_lt, hout_app⟩, hcellP, hcellO, hcellD, hcellE, hcovE, hcovV, hnp,
    hsh⟩ := hH
  obtain ⟨M', emb, f_free, hM', hχ, hor, hnode, happ_out, hfree, hsv, hface⟩ :=
    addFreeZeroPortFace hval hout_app
  let outF : Fin H.map.F := ⟨H.outer, hout_lt⟩
  have hcell_lt : ∀ i : Fin H.cells.length, H.cells[i].face < H.map.F := fun i =>
    (hcellP _ (List.getElem_mem i.2)).2.2.2.choose
  have hcell_noout : ∀ i : Fin H.cells.length, ¬ H.map.SameFace outF ⟨_, hcell_lt i⟩ := fun i h =>
    hcellO _ (List.getElem_mem i.2) (hcell_lt i) hout_lt (Map.sameFace_symm h)
  let nf : Fin H.cells.length → ℕ := fun i => (emb ⟨_, hcell_lt i⟩).1
  have hVhn : ∀ o, ∀ v ∈ Vh o, v < G.n := fun o v hv => hV_lt v (hVh o v hv)
  have hVfn : ∀ v ∈ Vf, v < G.n := fun v hv => hV_lt v (hVf v hv)
  have hEhm : ∀ o, ∀ e ∈ Eh o, e < G.m := fun o e he => (hEh o e he).1
  have hEfm : ∀ e ∈ Ef, e < G.m := fun e he => (hEf e he).1
  let newCell : Fin H.cells.length → Cell := fun i =>
    match holeOf hole i with
    | some o => ⟨H.cells[i].ports, setList G.n (Vh o), setList G.m (Eh o), nf i⟩
    | none => ⟨H.cells[i].ports, H.cells[i].verts, H.cells[i].edges, nf i⟩
  let free : Cell := ⟨[], setList G.n Vf, setList G.m Ef, f_free.1⟩
  let cellsB : List Cell := List.ofFn newCell ++ [free]
  let B : Rendition := ⟨M', (emb outF).1, cellsB, H.center⟩
  have hmemB : ∀ c, c ∈ B.cells ↔ (∃ i, newCell i = c) ∨ c = free := by
    intro c
    simp [B, cellsB, List.mem_ofFn]
  have hlenB : B.cells.length = H.cells.length + 1 := by simp [B, cellsB]
  have hlt : ∀ i : Fin H.cells.length, i.1 < B.cells.length := fun i => by rw [hlenB]; wr_omega
  have hltF : H.cells.length < B.cells.length := by rw [hlenB]; wr_omega
  have hgetB : ∀ j : Fin B.cells.length,
      B.cells[j] = if h : j.1 < H.cells.length then newCell ⟨j.1, h⟩ else free := by
    intro j
    show cellsB[j.1]'j.2 = _
    by_cases h : j.1 < H.cells.length
    · rw [dif_pos h]
      simp only [cellsB]
      rw [List.getElem_append_left (by simpa using h)]
      simp
    · rw [dif_neg h]
      simp only [cellsB]
      rw [List.getElem_append_right (by simp; wr_omega)]
      simp
  have hgetB' : ∀ i : Fin H.cells.length,
      B.cells[(⟨i.1, hlt i⟩ : Fin B.cells.length)] = newCell i := fun i => by
    rw [hgetB]
    exact dif_pos i.2
  have hgetFree : B.cells[(⟨H.cells.length, hltF⟩ : Fin B.cells.length)] = free := by
    rw [hgetB]
    exact dif_neg (lt_irrefl _)
  have hHc : ∀ i j : Fin H.cells.length, i = j → H.cells[i] = H.cells[j] := by
    rintro i j rfl
    rfl
  -- the cells at the vortex and the others
  have hnew_hole : ∀ o, newCell (hole o) =
      ⟨H.cells[hole o].ports, setList G.n (Vh o), setList G.m (Eh o), nf (hole o)⟩ := by
    intro o
    simp only [newCell, holeOf_hole hinj o]
  have hnew_other : ∀ i, holeOf hole i = none →
      newCell i = ⟨H.cells[i].ports, H.cells[i].verts, H.cells[i].edges, nf i⟩ := by
    intro i hi
    simp only [newCell, hi]
  have hnew_ports : ∀ i, (newCell i).ports = H.cells[i].ports := by
    intro i
    simp only [newCell]
    split <;> rfl
  have hnew_face : ∀ i, (newCell i).face = nf i := by
    intro i
    simp only [newCell]
    split <;> rfl
  -- vertices and edges of a new cell
  have hnew_cases : ∀ i, (holeOf hole i = none ∧ (newCell i).verts = H.cells[i].verts ∧
      (newCell i).edges = H.cells[i].edges) ∨
      ∃ o, hole o = i ∧ (∀ v, v ∈ (newCell i).verts ↔ v ∈ Vh o) ∧
        (∀ e, e ∈ (newCell i).edges ↔ e ∈ Eh o) := by
    intro i
    rcases hi : holeOf hole i with _ | o
    · exact Or.inl ⟨rfl, by rw [hnew_other i hi], by rw [hnew_other i hi]⟩
    · have ho := holeOf_some hi
      subst ho
      refine Or.inr ⟨o, rfl, fun v => ?_, fun e => ?_⟩
      · rw [hnew_hole o]
        exact mem_setList (hVhn o)
      · rw [hnew_hole o]
        exact mem_setList (hEhm o)
  have hfreeV : ∀ v, v ∈ free.verts ↔ v ∈ Vf := fun v => mem_setList hVfn
  have hfreeE : ∀ e, e ∈ free.edges ↔ e ∈ Ef := fun e => mem_setList hEfm
  -- the face transfers
  have hface_new : ∀ i, (newCell i).face < M'.F := fun i => by
    rw [hnew_face i]
    exact (emb _).2
  have hfeq : ∀ i, (⟨(newCell i).face, hface_new i⟩ : Fin M'.F) = emb ⟨_, hcell_lt i⟩ :=
    fun i => Fin.ext (hnew_face i)
  have hfaceB : ∀ (j : Fin B.cells.length) (h : B.cells[j].face < B.map.F),
      (⟨B.cells[j].face, h⟩ : Fin B.map.F) =
        if hj : j.1 < H.cells.length then emb ⟨_, hcell_lt ⟨j.1, hj⟩⟩ else f_free := by
    intro j h
    apply Fin.ext
    show B.cells[j].face = _
    rw [hgetB j]
    split_ifs with hj
    · exact hnew_face _
    · rfl
  have hcellV0 : ∀ i : Fin H.cells.length, ∀ v ∈ H.cells[i].verts, v ∈ V₀ := fun i v hv =>
    (hcellP _ (List.getElem_mem i.2)).2.2.1 v hv
  have hcellE0 : ∀ i : Fin H.cells.length, ∀ e ∈ H.cells[i].edges, e ∈ E₀ := fun i e he =>
    (hcellE _ (List.getElem_mem i.2) e he).2.1
  have hholeV' : ∀ o (i : Fin H.cells.length), hole o = i → ∀ v ∈ H.cells[i].verts, v ∈ Vh o := by
    rintro o i rfl
    exact hholeV o
  -- the rendition
  have hrend : B.IsBorderedRenditionOn G V E Ω := by
    refine ⟨hM', fun v hv => hV₀ v (hnodeV v ((hnode v).mp hv)), ⟨(emb outF).2, happ_out⟩, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- cells: terminals, vertices, faces
      intro c hc
      rcases (hmemB c).mp hc with ⟨i, rfl⟩ | rfl
      · have hP := hcellP _ (List.getElem_mem i.2)
        refine ⟨by rw [hnew_ports]; exact hP.1, ?_, ?_, ⟨hface_new i, ?_⟩⟩
        · intro v hv
          rw [hnew_ports] at hv
          rcases hnew_cases i with ⟨_, hvs, _⟩ | ⟨o, rfl, hvs, _⟩
          · rw [hvs]; exact hP.2.1 v hv
          · exact (hvs v).mpr (hholeV o v (hP.2.1 v hv))
        · intro v hv
          rcases hnew_cases i with ⟨_, hvs, _⟩ | ⟨o, rfl, hvs, _⟩
          · rw [hvs] at hv; exact hV₀ v (hP.2.2.1 v hv)
          · exact hVh o v ((hvs v).mp hv)
        · rw [hfeq i, hnew_ports]
          exact (hface _ (fun h => hcell_noout i h)).2.2 _ (by
            obtain ⟨h', happ⟩ := hP.2.2.2
            exact happ)
      · refine ⟨List.nodup_nil, fun v hv => (by cases hv), fun v hv => hVf v ((hfreeV v).mp hv),
          ⟨f_free.2, ?_⟩⟩
        exact ⟨f_free, Map.sameFace_refl _ _, Fin.elim0, fun a => a.elim0, fun a => a.elim0,
          fun a => a.elim0⟩
    · -- faces are not the outer face
      intro c hc hcf ho
      rcases (hmemB c).mp hc with ⟨i, rfl⟩ | rfl
      · have : (⟨(newCell i).face, hcf⟩ : Fin M'.F) = emb ⟨_, hcell_lt i⟩ := hfeq i
        rw [this]
        intro h
        exact hcell_noout i (Map.sameFace_symm (((hface _ (hcell_noout i)).1 outF).mp h))
      · exact hfree outF
    · -- distinct faces
      intro a b hab ha hb
      rw [hfaceB a ha, hfaceB b hb]
      by_cases ha' : a.1 < H.cells.length <;> by_cases hb' : b.1 < H.cells.length
      · rw [dif_pos ha', dif_pos hb']
        intro h
        have hne : (⟨a.1, ha'⟩ : Fin H.cells.length) ≠ ⟨b.1, hb'⟩ := fun h =>
          hab (Fin.ext (by simpa using congrArg Fin.val h))
        exact hcellD _ _ hne (hcell_lt _) (hcell_lt _)
          (((hface _ (hcell_noout ⟨a.1, ha'⟩)).1 _).mp h)
      · rw [dif_pos ha', dif_neg hb']
        intro h
        exact hfree _ (Map.sameFace_symm h)
      · rw [dif_neg ha', dif_pos hb']
        intro h
        exact hfree _ h
      · have h1 : a.1 < H.cells.length + 1 := lt_of_lt_of_eq a.2 hlenB
        have h2 : b.1 < H.cells.length + 1 := lt_of_lt_of_eq b.2 hlenB
        exact absurd (Fin.ext (by wr_omega)) hab
    · -- edges have their ends in the cell
      intro c hc e he
      rcases (hmemB c).mp hc with ⟨i, rfl⟩ | rfl
      · rcases hnew_cases i with ⟨_, hvs, hes⟩ | ⟨o, rfl, hvs, hes⟩
        · rw [hes] at he
          obtain ⟨h, hE, h1, h2⟩ := hcellE _ (List.getElem_mem i.2) e he
          rw [hvs]
          exact ⟨h, hE₀ e hE, h1, h2⟩
        · obtain ⟨h, hE, h1, h2⟩ := hEh o e ((hes e).mp he)
          exact ⟨h, hE, (hvs _).mpr h1, (hvs _).mpr h2⟩
      · obtain ⟨h, hE, h1, h2⟩ := hEf e ((hfreeE e).mp he)
        exact ⟨h, hE, (hfreeV _).mpr h1, (hfreeV _).mpr h2⟩
    · -- every edge in exactly one cell
      have hidx : ∀ (j : Fin B.cells.length) (e : ℕ), e ∈ B.cells[j].edges →
          (∃ (h : j.1 < H.cells.length), ((holeOf hole ⟨j.1, h⟩ = none ∧ e ∈ E₀ ∧
            e ∈ H.cells[(⟨j.1, h⟩ : Fin H.cells.length)].edges) ∨
              ∃ o, hole o = ⟨j.1, h⟩ ∧ e ∈ Eh o)) ∨
          (j.1 = H.cells.length ∧ e ∈ Ef) := by
        intro j e he
        rw [hgetB j] at he
        by_cases hj : j.1 < H.cells.length
        · rw [dif_pos hj] at he
          refine Or.inl ⟨hj, ?_⟩
          rcases hnew_cases ⟨j.1, hj⟩ with ⟨hn, _, hes⟩ | ⟨o, ho, _, hes⟩
          · rw [hes] at he
            exact Or.inl ⟨hn, hcellE0 _ e he, he⟩
          · exact Or.inr ⟨o, ho, (hes e).mp he⟩
        · rw [dif_neg hj] at he
          have h1 : j.1 < H.cells.length + 1 := lt_of_lt_of_eq j.2 hlenB
          exact Or.inr ⟨by wr_omega, (hfreeE e).mp he⟩
      intro e he
      rcases hE_cov e he with he0 | ⟨o, heo⟩ | hef
      · obtain ⟨i, hei, huniq⟩ := hcovE e he0
        have hi_none : holeOf hole i = none := by
          rcases hi : holeOf hole i with _ | o
          · rfl
          · have := holeOf_some hi
            subst this
            rw [hhole_edges o] at hei
            cases hei
        refine ⟨⟨i.1, hlt i⟩, ?_, ?_⟩
        · rw [hgetB' i, hnew_other i hi_none]
          exact hei
        · intro j hj
          rcases hidx j e hj with ⟨hjl, ⟨_, _, hej⟩ | ⟨o, _, heo⟩⟩ | ⟨_, hef⟩
          · have := congrArg Fin.val (huniq ⟨j.1, hjl⟩ hej)
            exact Fin.ext this
          · exact absurd he0 (hEh_E₀ o e heo)
          · exact absurd he0 (hEf_E₀ e hef)
      · refine ⟨⟨(hole o).1, hlt (hole o)⟩, ?_, ?_⟩
        · rw [hgetB' (hole o), hnew_hole o]
          exact (mem_setList (hEhm o)).mpr heo
        · intro j hj
          rcases hidx j e hj with ⟨hjl, ⟨_, he0, _⟩ | ⟨o', ho', heo'⟩⟩ | ⟨_, hef⟩
          · exact absurd he0 (hEh_E₀ o e heo)
          · by_cases hoo : o' = o
            · subst hoo
              have := (congrArg Fin.val ho').symm
              exact Fin.ext this
            · exact absurd heo (hEh_disj o' o hoo e heo')
          · exact absurd heo (hEf_Eh e hef o)
      · refine ⟨⟨H.cells.length, hltF⟩, ?_, ?_⟩
        · rw [hgetFree]
          exact (hfreeE e).mpr hef
        · intro j hj
          rcases hidx j e hj with ⟨_, ⟨_, he0, _⟩ | ⟨o', _, heo'⟩⟩ | ⟨hjl, _⟩
          · exact absurd he0 (hEf_E₀ e hef)
          · exact absurd heo' (hEf_Eh e hef o')
          · exact Fin.ext hjl
    · -- every vertex is a node or in a cell
      intro v hv
      rcases hV_cov v hv with hv0 | ⟨o, hvo⟩ | hvf
      · rcases hcovV v hv0 with hn | ⟨c, hc, hvc⟩
        · exact Or.inl ((hnode v).mpr hn)
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
          refine Or.inr ⟨newCell ⟨i, hi⟩, (hmemB _).mpr (Or.inl ⟨_, rfl⟩), ?_⟩
          rcases hnew_cases ⟨i, hi⟩ with ⟨_, hvs, _⟩ | ⟨o, ho, hvs, _⟩
          · rw [hvs]; exact hvc
          · exact (hvs v).mpr (hholeV' o _ ho v hvc)
      · refine Or.inr ⟨newCell (hole o), (hmemB _).mpr (Or.inl ⟨_, rfl⟩), ?_⟩
        rw [hnew_hole o]
        exact (mem_setList (hVhn o)).mpr hvo
      · exact Or.inr ⟨free, (hmemB _).mpr (Or.inr rfl), (hfreeV v).mpr hvf⟩
    · -- a node in a cell is a terminal
      intro c hc v hv hn
      have hn0 : H.map.IsNode v := (hnode v).mp hn
      rcases (hmemB c).mp hc with ⟨i, rfl⟩ | rfl
      · rw [hnew_ports]
        rcases hnew_cases i with ⟨_, hvs, _⟩ | ⟨o, rfl, hvs, _⟩
        · rw [hvs] at hv
          exact hnp _ (List.getElem_mem i.2) v hv hn0
        · exact hVh_V₀ o v ((hvs v).mp hv) (hnodeV v hn0)
      · exact absurd (hnodeV v hn0) (hVf_V₀ v ((hfreeV v).mp hv))
    · -- shared vertices are nodes
      intro a b hab v hva hvb
      rw [hgetB a] at hva
      rw [hgetB b] at hvb
      -- the vertex in a new cell lies in the old cell or in the new content
      have hin : ∀ (i : Fin H.cells.length), v ∈ (newCell i).verts →
          (holeOf hole i = none ∧ v ∈ H.cells[i].verts) ∨ ∃ o, hole o = i ∧ v ∈ Vh o := by
        intro i hv
        rcases hnew_cases i with ⟨hn, hvs, _⟩ | ⟨o, ho, hvs, _⟩
        · rw [hvs] at hv; exact Or.inl ⟨hn, hv⟩
        · exact Or.inr ⟨o, ho, (hvs v).mp hv⟩
      -- a terminal of a vortex cell that lies in an old cell
      have hport : ∀ o (i : Fin H.cells.length), hole o = i → v ∈ Vh o → v ∈ V₀ →
          v ∈ H.cells[i].verts := by
        rintro o i rfl hvo hv0
        exact (hcellP _ (List.getElem_mem (hole o).2)).2.1 v (hVh_V₀ o v hvo hv0)
      by_cases ha' : a.1 < H.cells.length <;> by_cases hb' : b.1 < H.cells.length
      · rw [dif_pos ha'] at hva
        rw [dif_pos hb'] at hvb
        have hne : (⟨a.1, ha'⟩ : Fin H.cells.length) ≠ ⟨b.1, hb'⟩ := fun h =>
          hab (Fin.ext (by simpa using congrArg Fin.val h))
        refine (hnode v).mpr ?_
        rcases hin _ hva with ⟨_, hva'⟩ | ⟨o, ho, hvo⟩ <;>
          rcases hin _ hvb with ⟨_, hvb'⟩ | ⟨o', ho', hvo'⟩
        · exact hsh _ _ hne v hva' hvb'
        · exact hsh _ _ hne v hva' (hport o' _ ho' hvo' (hcellV0 _ v hva'))
        · exact hsh _ _ hne v (hport o _ ho hvo (hcellV0 _ v hvb')) hvb'
        · have hoo : o ≠ o' := by
            rintro rfl
            exact hne (ho.symm.trans ho')
          exact absurd hvo' (hVh_disj o o' hoo v hvo)
      · rw [dif_neg hb'] at hvb
        have hvf := (hfreeV v).mp hvb
        rw [dif_pos ha'] at hva
        rcases hin _ hva with ⟨_, hva'⟩ | ⟨o, _, hvo⟩
        · exact absurd (hcellV0 _ v hva') (hVf_V₀ v hvf)
        · exact absurd hvo (hVf_Vh v hvf o)
      · rw [dif_neg ha'] at hva
        have hvf := (hfreeV v).mp hva
        rw [dif_pos hb'] at hvb
        rcases hin _ hvb with ⟨_, hvb'⟩ | ⟨o, _, hvo⟩
        · exact absurd (hcellV0 _ v hvb') (hVf_V₀ v hvf)
        · exact absurd hvo (hVf_Vh v hvf o)
      · have h1 : a.1 < H.cells.length + 1 := lt_of_lt_of_eq a.2 hlenB
        have h2 : b.1 < H.cells.length + 1 := lt_of_lt_of_eq b.2 hlenB
        exact absurd (Fin.ext (by wr_omega)) hab
  -- the vortex cells
  let holesB : Fin k → Fin B.cells.length := fun o => ⟨(hole o).1, hlt (hole o)⟩
  have hgetHole : ∀ o, B.cells[holesB o] = newCell (hole o) := fun o => hgetB' (hole o)
  refine ⟨⟨B, holesB, hrend, hχ, hor, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro o o' h
    have := congrArg Fin.val h
    exact hinj (Fin.ext this)
  · intro o₁ o₂ hoo h₁ h₂ z₁ z₂ hz₁ hz₂ hsv'
    have e₁ := (hfaceB (holesB o₁) h₁).trans (dif_pos (hole o₁).2)
    have e₂ := (hfaceB (holesB o₂) h₂).trans (dif_pos (hole o₂).2)
    have hz₁' : M'.SameFace (emb ⟨_, hcell_lt (hole o₁)⟩) z₁ := by
      rw [← e₁]
      exact hz₁
    have hz₂' : M'.SameFace (emb ⟨_, hcell_lt (hole o₂)⟩) z₂ := by
      rw [← e₂]
      exact hz₂
    obtain ⟨w₁, rfl, hw₁⟩ := (hface _ (hcell_noout (hole o₁))).2.1 z₁ hz₁'
    obtain ⟨w₂, rfl, hw₂⟩ := (hface _ (hcell_noout (hole o₂))).2.1 z₂ hz₂'
    exact hhole_disj o₁ o₂ hoo (hcell_lt _) (hcell_lt _) w₁ w₂ hw₁ hw₂ ((hsv w₁ w₂).mp hsv')
  · intro j hj
    unfold Cell.IsOrdinary
    rw [hgetB j]
    by_cases hjl : j.1 < H.cells.length
    · rw [dif_pos hjl, hnew_ports]
      refine hhole_ord ⟨j.1, hjl⟩ fun o ho => hj o (Fin.ext ?_)
      show j.1 = (hole o).1
      rw [← ho]
    · rw [dif_neg hjl]
      simp [free]
  · intro o v
    rw [hgetHole, hnew_hole o]
    exact mem_setList (hVhn o)
  · intro o e
    rw [hgetHole, hnew_hole o]
    exact mem_setList (hEhm o)
  · intro o
    rw [hgetHole, hnew_ports]

end

end MinorDecomp
