module

public import MinorDecomp.Nest.L107ChildAddLoopMath
public import MinorDecomp.Nest.Lemma107BandHoles
public import MinorDecomp.Nest.Lemma107BandCtr
public import MinorDecomp.Nest.Lemma107BandWords
public import MinorDecomp.Nest.Lemma108Contract
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Deterministic Host-Fill Mathematics for Planar Lemma 10.7 (`L107ChildHostMath`)

Constructs the deterministic filled host rendition `l107ChildHostRend` using `l107ChildAddLoopMap`
and `l107ChildSetList`, proves it yields `d.HostFill m Z₂ side` (`l107ChildHostFill`), and proves
the word-level mask identities and encoding length bound.
-/

namespace MinorDecomp

open scoped Classical

/-! ## 1. Deterministic `hostFill` -/

@[expose] public section

/-- Deterministic filled cell list of `H`: replaces `verts` and `edges` at each vortex cell
`hole o` by `l107ChildSetList G.n (Vh o)` and `l107ChildSetList G.m (Eh o)`, leaves all other cells
unchanged, and appends the free 0-terminal cell on face `H.map.F + 2`. -/
noncomputable def l107ChildHostCells (G : Graph) (H : Rendition) {k : ℕ}
    (hole : Fin k → Fin H.cells.length) (Vh Eh : Fin k → Set ℕ) (Vf Ef : Set ℕ) : List Cell :=
  List.ofFn (fun i : Fin H.cells.length =>
    match HostFill.holeOf hole i with
    | some o => ⟨H.cells[i].ports, l107ChildSetList G.n (Vh o), l107ChildSetList G.m (Eh o),
        H.cells[i].face⟩
    | none => H.cells[i]) ++
  [⟨[], l107ChildSetList G.n Vf, l107ChildSetList G.m Ef, H.map.F + 2⟩]

/-- Deterministic filled host rendition: adds a loop at `⟨H.outer, hout_lt⟩` and fills the vortex
cells plus the free 0-terminal cell. -/
noncomputable def l107ChildHostRend (G : Graph) (H : Rendition) (hout_lt : H.outer < H.map.F)
    {k : ℕ} (hole : Fin k → Fin H.cells.length) (Vh Eh : Fin k → Set ℕ)
    (Vf Ef : Set ℕ) : Rendition where
  map := l107ChildAddLoopMap H.map ⟨H.outer, hout_lt⟩
  outer := H.outer
  cells := l107ChildHostCells G H hole Vh Eh Vf Ef
  center := H.center

end

public section

open HostFill in
/-- Deterministic `hostFill`: builds the explicit `HostFillOut` whose rendition is
`l107ChildHostRend G H hout_lt hole Vh Eh Vf Ef` and whose holes are `fun o => ⟨(hole o).1, _⟩`. -/
noncomputable def l107ChildHostFillOf {G : Graph} {V₀ E₀ V E : Set ℕ} {Ω : List ℕ} {H : Rendition}
    {k : ℕ} (hH : H.IsBorderedRenditionOn G V₀ E₀ Ω)
    (hole : Fin k → Fin H.cells.length) (hinj : Function.Injective hole)
    (hhole_edges : ∀ o, H.cells[hole o].edges = [])
    (hhole_ord : ∀ i : Fin H.cells.length, (∀ o, i ≠ hole o) → H.cells[i].IsOrdinary)
    (hhole_disj : ∀ o₁ o₂, o₁ ≠ o₂ →
      ∀ (h₁ : H.cells[hole o₁].face < H.map.F) (h₂ : H.cells[hole o₂].face < H.map.F)
        (z₁ z₂ : Fin H.map.F), H.map.SameFace ⟨_, h₁⟩ z₁ → H.map.SameFace ⟨_, h₂⟩ z₂ →
        ¬ H.map.SameVertex z₁ z₂)
    (Vh Eh : Fin k → Set ℕ) (Vf Ef : Set ℕ)
    (hV_lt : ∀ v ∈ V, v < G.n) (_hE_lt : ∀ e ∈ E, e < G.m)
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
    { out : HostFillOut G V E Ω H hole Vh Eh //
      out.B = l107ChildHostRend G H hH.2.2.1.1 hole Vh Eh Vf Ef ∧
      ∀ o, (out.holes o).1 = (hole o).1 } := by
  have hval := hH.1
  have hnodeV := hH.2.1
  have hout_lt : H.outer < H.map.F := hH.2.2.1.1
  have hout_app : H.map.AppearsAround ⟨H.outer, hout_lt⟩ Ω := hH.2.2.1.2
  have hcellP := hH.2.2.2.1
  have hcellO := hH.2.2.2.2.1
  have hcellD := hH.2.2.2.2.2.1
  have hcellE := hH.2.2.2.2.2.2.1
  have hcovE := hH.2.2.2.2.2.2.2.1
  have hcovV := hH.2.2.2.2.2.2.2.2.1
  have hnp := hH.2.2.2.2.2.2.2.2.2.1
  have hsh := hH.2.2.2.2.2.2.2.2.2.2
  let outF : Fin H.map.F := ⟨H.outer, hout_lt⟩
  let M' := l107ChildAddLoopMap H.map outF
  let emb : Fin H.map.F → Fin M'.F := H.map.toMap.oldFlag
  let f_free : Fin M'.F := H.map.toMap.newFlag2
  have hloop := l107ChildAddLoop_spec hval (Map.sameFace_refl _ outF) hout_app
  have hM' := hloop.1
  have hχ := hloop.2.1
  have hor := hloop.2.2.1
  have hnode := hloop.2.2.2.1
  have happ_out := hloop.2.2.2.2.1
  have hfree := hloop.2.2.2.2.2.1
  have hsv := hloop.2.2.2.2.2.2.1
  have hface := hloop.2.2.2.2.2.2.2
  have hcell_lt : ∀ i : Fin H.cells.length, H.cells[i].face < H.map.F := fun i =>
    (hcellP _ (List.getElem_mem i.2)).2.2.2.choose
  have hcell_noout : ∀ i : Fin H.cells.length, ¬ H.map.SameFace outF ⟨_, hcell_lt i⟩ := fun i h =>
    hcellO _ (List.getElem_mem i.2) (hcell_lt i) hout_lt (Map.sameFace_symm h)
  have hVhn : ∀ o, ∀ v ∈ Vh o, v < G.n := fun o v hv => hV_lt v (hVh o v hv)
  have hVfn : ∀ v ∈ Vf, v < G.n := fun v hv => hV_lt v (hVf v hv)
  have hEhm : ∀ o, ∀ e ∈ Eh o, e < G.m := fun o e he => (hEh o e he).1
  have hEfm : ∀ e ∈ Ef, e < G.m := fun e he => (hEf e he).1
  let newCell : Fin H.cells.length → Cell := fun i =>
    match holeOf hole i with
    | some o => ⟨H.cells[i].ports, l107ChildSetList G.n (Vh o), l107ChildSetList G.m (Eh o),
        H.cells[i].face⟩
    | none => H.cells[i]
  let free : Cell := ⟨[], l107ChildSetList G.n Vf, l107ChildSetList G.m Ef, f_free.1⟩
  let B : Rendition := l107ChildHostRend G H hout_lt hole Vh Eh Vf Ef
  have hB_cells : B.cells = List.ofFn newCell ++ [free] := rfl
  have hmemB : ∀ c, c ∈ B.cells ↔ (∃ i, newCell i = c) ∨ c = free := by
    intro c; simp [hB_cells, List.mem_ofFn]
  have hlenB : B.cells.length = H.cells.length + 1 := by simp [hB_cells]
  have hlt : ∀ i : Fin H.cells.length, i.1 < B.cells.length := fun i => by rw [hlenB]; wr_omega
  have hltF : H.cells.length < B.cells.length := by rw [hlenB]; wr_omega
  have hgetB : ∀ j : Fin B.cells.length,
      B.cells[j] = if h : j.1 < H.cells.length then newCell ⟨j.1, h⟩ else free := by
    intro j
    have hj_len : j.1 < (List.ofFn newCell ++ [free]).length := by rw [← hB_cells]; exact j.2
    suffices h : (List.ofFn newCell ++ [free])[j.1]'hj_len =
        if h : j.1 < H.cells.length then newCell ⟨j.1, h⟩ else free by
      simpa [hB_cells] using h
    by_cases h : j.1 < H.cells.length
    · rw [dite_eq_left h, List.getElem_append_left (by simpa using h)]; simp
    · rw [dite_eq_right h, List.getElem_append_right (by simp; wr_omega)]; simp
  have hgetB' : ∀ i : Fin H.cells.length,
      B.cells[(⟨i.1, hlt i⟩ : Fin B.cells.length)] = newCell i := fun i => by
    rw [hgetB]; exact dite_eq_left i.2
  have hgetFree : B.cells[(⟨H.cells.length, hltF⟩ : Fin B.cells.length)] = free := by
    rw [hgetB]; exact dite_eq_right (lt_irrefl _)
  have hnew_hole : ∀ o, newCell (hole o) =
      ⟨H.cells[hole o].ports, l107ChildSetList G.n (Vh o), l107ChildSetList G.m (Eh o),
        H.cells[hole o].face⟩ :=
    fun o => by simp only [newCell, holeOf_hole hinj o]
  have hnew_other : ∀ i, holeOf hole i = none → newCell i = H.cells[i] := fun i hi => by
    simp only [newCell, hi]
  have hnew_ports : ∀ i, (newCell i).ports = H.cells[i].ports := fun i => by
    simp only [newCell]; split <;> rfl
  have hnew_face : ∀ i, (newCell i).face = (emb ⟨_, hcell_lt i⟩).1 := fun i => by
    simp only [newCell, emb, Map.oldFlag]; split <;> rfl
  have hnew_cases : ∀ i, (holeOf hole i = none ∧ (newCell i).verts = H.cells[i].verts ∧
      (newCell i).edges = H.cells[i].edges) ∨
      ∃ o, hole o = i ∧ (∀ v, v ∈ (newCell i).verts ↔ v ∈ Vh o) ∧
        (∀ e, e ∈ (newCell i).edges ↔ e ∈ Eh o) := by
    intro i
    rcases hi : holeOf hole i with _ | o
    · exact Or.inl ⟨rfl, by rw [hnew_other i hi], by rw [hnew_other i hi]⟩
    · have ho := holeOf_some hi; subst ho
      exact Or.inr ⟨o, rfl, fun v => by rw [hnew_hole o]; exact mem_l107ChildSetList (hVhn o),
        fun e => by rw [hnew_hole o]; exact mem_l107ChildSetList (hEhm o)⟩
  have hfreeV : ∀ v, v ∈ free.verts ↔ v ∈ Vf := fun _ => mem_l107ChildSetList hVfn
  have hfreeE : ∀ e, e ∈ free.edges ↔ e ∈ Ef := fun _ => mem_l107ChildSetList hEfm
  have hface_new : ∀ i, (newCell i).face < M'.F := fun i => by
    rw [hnew_face i]; exact (emb _).2
  have hfeq : ∀ i, (⟨(newCell i).face, hface_new i⟩ : Fin M'.F) = emb ⟨_, hcell_lt i⟩ :=
    fun i => Fin.ext (hnew_face i)
  have hfaceB : ∀ (j : Fin B.cells.length) (h : B.cells[j].face < B.map.F),
      (⟨B.cells[j].face, h⟩ : Fin B.map.F) =
        if hj : j.1 < H.cells.length then emb ⟨_, hcell_lt ⟨j.1, hj⟩⟩ else f_free := by
    intro j h; apply Fin.ext; show B.cells[j].face = _; rw [hgetB j]
    split_ifs with hj
    · exact hnew_face _
    · rfl
  have hcellV0 : ∀ i : Fin H.cells.length, ∀ v ∈ H.cells[i].verts, v ∈ V₀ := fun i v hv =>
    (hcellP _ (List.getElem_mem i.2)).2.2.1 v hv
  have hcellE0 : ∀ i : Fin H.cells.length, ∀ e ∈ H.cells[i].edges, e ∈ E₀ := fun i e he =>
    (hcellE _ (List.getElem_mem i.2) e he).2.1
  have hholeV' : ∀ o (i : Fin H.cells.length), hole o = i → ∀ v ∈ H.cells[i].verts, v ∈ Vh o := by
    rintro o i rfl; exact hholeV o
  have hrend : B.IsBorderedRenditionOn G V E Ω := by
    refine ⟨hM', fun v hv => hV₀ v (hnodeV v ((hnode v).mp hv)), ⟨(emb outF).2, happ_out⟩, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc
      rcases (hmemB c).mp hc with ⟨i, rfl⟩ | rfl
      · have hP := hcellP _ (List.getElem_mem i.2)
        refine ⟨by rw [hnew_ports]; exact hP.1, ?_, ?_, ⟨hface_new i, ?_⟩⟩
        · intro v hv; rw [hnew_ports] at hv
          rcases hnew_cases i with ⟨_, hvs, _⟩ | ⟨o, rfl, hvs, _⟩
          · rw [hvs]; exact hP.2.1 v hv
          · exact (hvs v).mpr (hholeV o v (hP.2.1 v hv))
        · intro v hv
          rcases hnew_cases i with ⟨_, hvs, _⟩ | ⟨o, rfl, hvs, _⟩
          · rw [hvs] at hv; exact hV₀ v (hP.2.2.1 v hv)
          · exact hVh o v ((hvs v).mp hv)
        · change M'.AppearsAround ⟨(newCell i).face, hface_new i⟩ (newCell i).ports
          rw [hfeq i, hnew_ports]
          exact (hface _ (fun h => hcell_noout i h)).2.2 _ hP.2.2.2.choose_spec
      · refine ⟨List.nodup_nil, (fun v hv => by cases hv), (fun v hv => hVf v ((hfreeV v).mp hv)),
          ⟨f_free.2, ⟨f_free, Map.sameFace_refl _ _, Fin.elim0, fun a => a.elim0,
            fun a => a.elim0, fun a => a.elim0⟩⟩⟩
    · intro c hc hcf ho
      rcases (hmemB c).mp hc with ⟨i, rfl⟩ | rfl
      · change ¬ M'.SameFace ⟨(newCell i).face, hcf⟩ (emb outF)
        have : (⟨(newCell i).face, hcf⟩ : Fin M'.F) = emb ⟨_, hcell_lt i⟩ := hfeq i
        rw [this]; intro h
        exact hcell_noout i (Map.sameFace_symm (((hface _ (hcell_noout i)).1 outF).mp h))
      · exact hfree outF
    · intro a b hab ha hb
      rw [hfaceB a ha, hfaceB b hb]
      by_cases ha' : a.1 < H.cells.length <;> by_cases hb' : b.1 < H.cells.length
      · rw [dite_eq_left ha', dite_eq_left hb']; intro h
        have hne : (⟨a.1, ha'⟩ : Fin H.cells.length) ≠ ⟨b.1, hb'⟩ := fun h =>
          hab (Fin.ext (by simpa using congrArg Fin.val h))
        exact hcellD _ _ hne (hcell_lt _) (hcell_lt _)
          (((hface _ (hcell_noout ⟨a.1, ha'⟩)).1 _).mp h)
      · rw [dite_eq_left ha', dite_eq_right hb']; intro h; exact hfree _ (Map.sameFace_symm h)
      · rw [dite_eq_right ha', dite_eq_left hb']; intro h; exact hfree _ h
      · have h1 : a.1 < H.cells.length + 1 := lt_of_lt_of_eq a.2 hlenB
        have h2 : b.1 < H.cells.length + 1 := lt_of_lt_of_eq b.2 hlenB
        exact absurd (Fin.ext (by wr_omega)) hab
    · intro c hc e he
      rcases (hmemB c).mp hc with ⟨i, rfl⟩ | rfl
      · rcases hnew_cases i with ⟨_, hvs, hes⟩ | ⟨o, rfl, hvs, hes⟩
        · rw [hes] at he; obtain ⟨h, hE, h1, h2⟩ := hcellE _ (List.getElem_mem i.2) e he
          rw [hvs]; exact ⟨h, hE₀ e hE, h1, h2⟩
        · obtain ⟨h, hE, h1, h2⟩ := hEh o e ((hes e).mp he)
          exact ⟨h, hE, (hvs _).mpr h1, (hvs _).mpr h2⟩
      · obtain ⟨h, hE, h1, h2⟩ := hEf e ((hfreeE e).mp he)
        exact ⟨h, hE, (hfreeV _).mpr h1, (hfreeV _).mpr h2⟩
    · have hidx : ∀ (j : Fin B.cells.length) (e : ℕ), e ∈ B.cells[j].edges →
          (∃ (h : j.1 < H.cells.length), ((holeOf hole ⟨j.1, h⟩ = none ∧ e ∈ E₀ ∧
            e ∈ H.cells[(⟨j.1, h⟩ : Fin H.cells.length)].edges) ∨
              ∃ o, hole o = ⟨j.1, h⟩ ∧ e ∈ Eh o)) ∨
          (j.1 = H.cells.length ∧ e ∈ Ef) := by
        intro j e he; rw [hgetB j] at he
        by_cases hj : j.1 < H.cells.length
        · rw [dite_eq_left hj] at he; refine Or.inl ⟨hj, ?_⟩
          rcases hnew_cases ⟨j.1, hj⟩ with ⟨hn, _, hes⟩ | ⟨o, ho, _, hes⟩
          · rw [hes] at he; exact Or.inl ⟨hn, hcellE0 _ e he, he⟩
          · exact Or.inr ⟨o, ho, (hes e).mp he⟩
        · rw [dite_eq_right hj] at he
          have h1 : j.1 < H.cells.length + 1 := lt_of_lt_of_eq j.2 hlenB
          exact Or.inr ⟨by wr_omega, (hfreeE e).mp he⟩
      intro e he
      rcases hE_cov e he with he0 | ⟨o, heo⟩ | hef
      · obtain ⟨i, hei, huniq⟩ := hcovE e he0
        have hi_none : holeOf hole i = none := by
          rcases hi : holeOf hole i with _ | o
          · rfl
          · have := holeOf_some hi; subst this; rw [hhole_edges o] at hei; cases hei
        refine ⟨⟨i.1, hlt i⟩, by rw [hgetB' i, hnew_other i hi_none]; exact hei, fun j hj => ?_⟩
        rcases hidx j e hj with ⟨hjl, ⟨_, _, hej⟩ | ⟨o, _, heo⟩⟩ | ⟨_, hef⟩
        · have hv := congrArg Fin.val (huniq ⟨j.1, hjl⟩ hej)
          exact Fin.ext hv
        · exact absurd he0 (hEh_E₀ o e heo)
        · exact absurd he0 (hEf_E₀ e hef)
      · refine ⟨⟨(hole o).1, hlt (hole o)⟩,
          by rw [hgetB' (hole o), hnew_hole o]; exact (mem_l107ChildSetList (hEhm o)).mpr heo,
          fun j hj => ?_⟩
        rcases hidx j e hj with ⟨hjl, ⟨_, he0, _⟩ | ⟨o', ho', heo'⟩⟩ | ⟨_, hef⟩
        · exact absurd he0 (hEh_E₀ o e heo)
        · by_cases hoo : o' = o
          · subst hoo; exact Fin.ext (congrArg Fin.val ho').symm
          · exact absurd heo (hEh_disj o' o hoo e heo')
        · exact absurd heo (hEf_Eh e hef o)
      · refine ⟨⟨H.cells.length, hltF⟩, by rw [hgetFree]; exact (hfreeE e).mpr hef, fun j hj => ?_⟩
        rcases hidx j e hj with ⟨_, ⟨_, he0, _⟩ | ⟨o', _, heo'⟩⟩ | ⟨hjl, _⟩
        · exact absurd he0 (hEf_E₀ e hef)
        · exact absurd heo' (hEf_Eh e hef o')
        · exact Fin.ext hjl
    · intro v hv
      rcases hV_cov v hv with hv0 | ⟨o, hvo⟩ | hvf
      · rcases hcovV v hv0 with hn | ⟨c, hc, hvc⟩
        · exact Or.inl ((hnode v).mpr hn)
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
          refine Or.inr ⟨newCell ⟨i, hi⟩, (hmemB _).mpr (Or.inl ⟨_, rfl⟩), ?_⟩
          rcases hnew_cases ⟨i, hi⟩ with ⟨_, hvs, _⟩ | ⟨o, ho, hvs, _⟩
          · rw [hvs]; exact hvc
          · exact (hvs v).mpr (hholeV' o _ ho v hvc)
      · refine Or.inr ⟨newCell (hole o), (hmemB _).mpr (Or.inl ⟨_, rfl⟩),
          by rw [hnew_hole o]; exact (mem_l107ChildSetList (hVhn o)).mpr hvo⟩
      · exact Or.inr ⟨free, (hmemB _).mpr (Or.inr rfl), (hfreeV v).mpr hvf⟩
    · intro c hc v hv hn
      have hn0 : H.map.IsNode v := (hnode v).mp hn
      rcases (hmemB c).mp hc with ⟨i, rfl⟩ | rfl
      · rw [hnew_ports]
        rcases hnew_cases i with ⟨_, hvs, _⟩ | ⟨o, rfl, hvs, _⟩
        · rw [hvs] at hv; exact hnp _ (List.getElem_mem i.2) v hv hn0
        · exact hVh_V₀ o v ((hvs v).mp hv) (hnodeV v hn0)
      · exact absurd (hnodeV v hn0) (hVf_V₀ v ((hfreeV v).mp hv))
    · intro a b hab v hva hvb
      rw [hgetB a] at hva; rw [hgetB b] at hvb
      have hin : ∀ (i : Fin H.cells.length), v ∈ (newCell i).verts →
          (holeOf hole i = none ∧ v ∈ H.cells[i].verts) ∨ ∃ o, hole o = i ∧ v ∈ Vh o := by
        intro i hv
        rcases hnew_cases i with ⟨hn, hvs, _⟩ | ⟨o, ho, hvs, _⟩
        · rw [hvs] at hv; exact Or.inl ⟨hn, hv⟩
        · exact Or.inr ⟨o, ho, (hvs v).mp hv⟩
      have hport : ∀ o (i : Fin H.cells.length), hole o = i → v ∈ Vh o → v ∈ V₀ →
          v ∈ H.cells[i].verts := by
        rintro o i rfl hvo hv0; exact (hcellP _ (List.getElem_mem (hole o).2)).2.1 v (hVh_V₀ o v hvo hv0)
      by_cases ha' : a.1 < H.cells.length <;> by_cases hb' : b.1 < H.cells.length
      · rw [dite_eq_left ha'] at hva; rw [dite_eq_left hb'] at hvb
        have hne : (⟨a.1, ha'⟩ : Fin H.cells.length) ≠ ⟨b.1, hb'⟩ := fun h =>
          hab (Fin.ext (by simpa using congrArg Fin.val h))
        refine (hnode v).mpr ?_
        rcases hin _ hva with ⟨_, hva'⟩ | ⟨o, ho, hvo⟩ <;>
          rcases hin _ hvb with ⟨_, hvb'⟩ | ⟨o', ho', hvo'⟩
        · exact hsh _ _ hne v hva' hvb'
        · exact hsh _ _ hne v hva' (hport o' _ ho' hvo' (hcellV0 _ v hva'))
        · exact hsh _ _ hne v (hport o _ ho hvo (hcellV0 _ v hvb')) hvb'
        · have hoo : o ≠ o' := by rintro rfl; exact hne (ho.symm.trans ho')
          exact absurd hvo' (hVh_disj o o' hoo v hvo)
      · rw [dite_eq_right hb'] at hvb; have hvf := (hfreeV v).mp hvb
        rw [dite_eq_left ha'] at hva
        rcases hin _ hva with ⟨_, hva'⟩ | ⟨o, _, hvo⟩
        · exact absurd (hcellV0 _ v hva') (hVf_V₀ v hvf)
        · exact absurd hvo (hVf_Vh v hvf o)
      · rw [dite_eq_right ha'] at hva; have hvf := (hfreeV v).mp hva
        rw [dite_eq_left hb'] at hvb
        rcases hin _ hvb with ⟨_, hvb'⟩ | ⟨o, _, hvo⟩
        · exact absurd (hcellV0 _ v hvb') (hVf_V₀ v hvf)
        · exact absurd hvo (hVf_Vh v hvf o)
      · have h1 : a.1 < H.cells.length + 1 := lt_of_lt_of_eq a.2 hlenB
        have h2 : b.1 < H.cells.length + 1 := lt_of_lt_of_eq b.2 hlenB
        exact absurd (Fin.ext (by wr_omega)) hab
  let holesB : Fin k → Fin B.cells.length := fun o => ⟨(hole o).1, hlt (hole o)⟩
  have hgetHole : ∀ o, B.cells[holesB o] = newCell (hole o) := fun o => hgetB' (hole o)
  refine ⟨⟨B, holesB, hrend, hχ, hor,
    fun o o' h => by have hv := congrArg Fin.val h; exact hinj (Fin.ext hv),
    fun o₁ o₂ hoo h₁ h₂ z₁ z₂ hz₁ hz₂ hsv' => ?_,
    fun j hj => ?_,
    fun o v => by rw [hgetHole, hnew_hole o]; exact mem_l107ChildSetList (hVhn o),
    fun o e => by rw [hgetHole, hnew_hole o]; exact mem_l107ChildSetList (hEhm o),
    fun o => by rw [hgetHole, hnew_ports]⟩, rfl, fun _ => rfl⟩
  · have e₁ := (hfaceB (holesB o₁) h₁).trans (dite_eq_left (hole o₁).2)
    have e₂ := (hfaceB (holesB o₂) h₂).trans (dite_eq_left (hole o₂).2)
    have hz₁' : M'.SameFace (emb ⟨_, hcell_lt (hole o₁)⟩) z₁ := by rw [← e₁]; exact hz₁
    have hz₂' : M'.SameFace (emb ⟨_, hcell_lt (hole o₂)⟩) z₂ := by rw [← e₂]; exact hz₂
    obtain ⟨w₁, rfl, hw₁⟩ := (hface _ (hcell_noout (hole o₁))).2.1 z₁ hz₁'
    obtain ⟨w₂, rfl, hw₂⟩ := (hface _ (hcell_noout (hole o₂))).2.1 z₂ hz₂'
    exact hhole_disj o₁ o₂ hoo (hcell_lt _) (hcell_lt _) w₁ w₂ hw₁ hw₂ ((hsv w₁ w₂).mp hsv')
  · unfold Cell.IsOrdinary; rw [hgetB j]
    by_cases hjl : j.1 < H.cells.length
    · rw [dite_eq_left hjl, hnew_ports]
      exact hhole_ord ⟨j.1, hjl⟩ fun o ho => hj o (Fin.ext (by show j.1 = (hole o).1; rw [← ho]))
    · rw [dite_eq_right hjl]; simp [free]

end

/-! ## 2. Deterministic `BandSphereData.HostFill` and masks -/

namespace BandSphereData

variable {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
  {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
  {κ : BandKind} {r : ℕ} {blk : Fin (κ.blocks * r) → Fin K} {L Gd : List Path}
  {gpairs : List (ℕ × ℕ)} {nG : Fin κ.openings → ℕ}
  {gap : (o : Fin κ.openings) → Fin (nG o) → Fin K}
  (d : BandSphereData D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)

@[expose] public section

/-- The unassigned vertices of the inner region at level `m`. -/
def freeV (m : ℕ) (Z₂ : Finset ℕ) (side : ℕ → Option (Fin κ.openings)) : Set ℕ :=
  {v | v ∈ d.regV m ∧ v ∉ Z₂ ∧ side v = none}

/-- The unassigned edges of the inner region at level `m`. -/
def freeE (m : ℕ) (Z₂ : Finset ℕ) (side : ℕ → Option (Fin κ.openings)) : Set ℕ :=
  {e | e ∈ d.regE m ∧ ∃ h : e < S.graph.m, (S.graph.edge ⟨e, h⟩).1 ∉ Z₂ ∧
    (S.graph.edge ⟨e, h⟩).2 ∉ Z₂ ∧ side (S.graph.edge ⟨e, h⟩).1 = none}

end

public section

/-- Deterministic `HostFill` for `d`, whose rendition is `l107ChildHostRend` at `d.host.outer`. -/
noncomputable def l107ChildHostFill {m : ℕ} (hm : m ≤ 3 * n) {Z₂ : Finset ℕ}
    {side : ℕ → Option (Fin κ.openings)} (hA : d.IsAssign m Z₂ side) :
    { out : HostFillOut S.graph {v | v < S.graph.n ∧ v ∉ d.Z ∪ Z₂}
        {j | ∃ h : j < S.graph.m, (S.graph.edge ⟨j, h⟩).1 ∉ d.Z ∪ Z₂ ∧
          (S.graph.edge ⟨j, h⟩).2 ∉ d.Z ∪ Z₂}
        S.sites d.host d.hole (d.holeV m Z₂ side) (d.holeE m Z₂ side) //
      out.B = l107ChildHostRend S.graph d.host d.host_rend.2.2.1.1 d.hole
        (d.holeV m Z₂ side) (d.holeE m Z₂ side) (d.freeV m Z₂ side) (d.freeE m Z₂ side) ∧
      ∀ o, (out.holes o).1 = (d.hole o).1 } := by
  have hcellP := d.host_rend.2.2.2.1
  have hcellE := d.host_rend.2.2.2.2.2.2.1
  have hcovE := d.host_rend.2.2.2.2.2.2.2.1
  have hZ₂R : ∀ z ∈ Z₂, z ∈ d.regV m := fun z hz => (hA.1 z hz).1
  have hcoreZ : ∀ o, ∀ x ∈ (d.sph o).coreV, x ∉ d.Z := fun o x hx =>
    d.inside_not_Z ((d.sph o).coreV_sub_insideV hx)
  have hcoreN : ∀ o, ∀ x ∈ (d.sph o).coreV, x < S.graph.n := fun o x hx =>
    (d.sph o).insideV_lt ((d.sph o).coreV_sub_insideV hx)
  have hhostV : ∀ v ∈ bandHostV S.graph d.Z d.Vout d.sph, v ∉ d.regV m := fun v hv hR' =>
    d.regV_not_host hm hR' hv
  have hholePorts : ∀ o v, v ∈ d.host.cells[d.hole o].ports ↔ v ∈ (d.sph o).topList := by
    intro o v; rw [d.hole_ports o]; split_ifs
    · exact List.mem_reverse
    · exact Iff.rfl
  exact l107ChildHostFillOf d.host_rend d.hole d.hole_inj d.hole_edges d.host_ordinary d.hole_disj
    (d.holeV m Z₂ side) (d.holeE m Z₂ side) (d.freeV m Z₂ side) (d.freeE m Z₂ side)
    (fun v hv => hv.1) (fun e ⟨h, _⟩ => h)
    (fun v hv => ⟨hv.1, by rw [Finset.mem_union]; rintro (hz | hz); exact hv.2.1 hz; exact hhostV v hv (hZ₂R v hz)⟩)
    (fun e he => by
      obtain ⟨i, hi, _⟩ := hcovE e he
      obtain ⟨h, _, h1, h2⟩ := hcellE _ (List.getElem_mem i.2) e hi
      have hV := (hcellP _ (List.getElem_mem i.2)).2.2.1
      refine ⟨h, ?_, ?_⟩ <;> (rw [Finset.mem_union]; rintro (hz | hz))
      · exact (hV _ h1).2.1 hz
      · exact hhostV _ (hV _ h1) (hZ₂R _ hz)
      · exact (hV _ h2).2.1 hz
      · exact hhostV _ (hV _ h2) (hZ₂R _ hz))
    (by
      rintro o v (⟨hC, hR'⟩ | ⟨hR', hz, _⟩)
      · exact ⟨hcoreN o v hC, by rw [Finset.mem_union]; rintro (h | h); exact hcoreZ o v hC h; exact hR' (hZ₂R v h)⟩
      · obtain ⟨hn, hZ⟩ := d.regV_lt_Z hR'
        exact ⟨hn, by rw [Finset.mem_union]; rintro (h | h); exact hZ h; exact hz h⟩)
    (by
      rintro v ⟨hR', hz, _⟩
      obtain ⟨hn, hZ⟩ := d.regV_lt_Z hR'
      exact ⟨hn, by rw [Finset.mem_union]; rintro (h | h); exact hZ h; exact hz h⟩)
    (fun o v hv => by
      rw [d.hole_verts o] at hv
      have ht := (hholePorts o v).mp hv
      exact Or.inl ⟨d.topList_coreV ht, d.topList_not_regV hm ht⟩)
    (by
      rintro o v (⟨hC, _⟩ | ⟨hR', _, _⟩) hv0
      · exact (hholePorts o v).mpr (hv0.2.2.2 o hC)
      · exact (hhostV v hv0 hR').elim)
    (by
      rintro o o' hoo v (⟨hC, hR'⟩ | ⟨hR', _, hs⟩) (⟨hC', hR''⟩ | ⟨hR'', _, hs'⟩)
      · exact d.coreV_disj hoo hC hC'
      · exact hR' hR''
      · exact hR'' hR'
      · rw [hs] at hs'; exact hoo (Option.some.inj hs'))
    (fun v ⟨hR', _, _⟩ hv0 => hhostV v hv0 hR')
    (by
      rintro v ⟨hR', _, hs⟩ o (⟨_, hR''⟩ | ⟨_, _, hs'⟩)
      · exact hR'' hR'
      · rw [hs] at hs'; cases hs')
    (by
      rintro v ⟨hn, hvZ⟩; rw [Finset.mem_union, not_or] at hvZ
      by_cases hR' : v ∈ d.regV m
      · rcases hs : side v with _ | o
        · exact Or.inr (Or.inr ⟨hR', hvZ.2, hs⟩)
        · exact Or.inr (Or.inl ⟨o, Or.inr ⟨hR', hvZ.2, hs⟩⟩)
      · by_cases hcore : ∃ o, v ∈ (d.sph o).coreV ∧ v ∉ (d.sph o).topList
        · obtain ⟨o, hC, _⟩ := hcore; exact Or.inr (Or.inl ⟨o, Or.inl ⟨hC, hR'⟩⟩)
        · push Not at hcore; exact Or.inl ⟨hn, hvZ.1, fun hV => hR' (Or.inl hV), hcore⟩)
    (by
      rintro o e (⟨hC, hR'⟩ | ⟨hR', h, hz1, hz2, hs⟩)
      · obtain ⟨h, hc1, hc2⟩ := d.coreE_ends hC
        obtain ⟨ha1, hz1⟩ := d.core_end_hole hm hA hC hR' h (Or.inl ⟨rfl, rfl⟩)
        obtain ⟨ha2, hz2⟩ := d.core_end_hole hm hA hC hR' h (Or.inr ⟨rfl, rfl⟩)
        refine ⟨h, ⟨h, ?_, ?_⟩, ha1, ha2⟩ <;> (rw [Finset.mem_union]; rintro (hz | hz))
        · exact hcoreZ o _ hc1 hz
        · exact hz1 hz
        · exact hcoreZ o _ hc2 hz
        · exact hz2 hz
      · obtain ⟨_, hr1, hr2⟩ := d.regE_ends hR'
        have hs2 := (hA.2.2 e hR' h hz1 hz2).symm.trans hs
        refine ⟨h, ⟨h, ?_, ?_⟩, Or.inr ⟨hr1, hz1, hs⟩, Or.inr ⟨hr2, hz2, hs2⟩⟩ <;>
          (rw [Finset.mem_union]; rintro (hz | hz))
        · exact (d.regV_lt_Z hr1).2 hz
        · exact hz1 hz
        · exact (d.regV_lt_Z hr2).2 hz
        · exact hz2 hz)
    (by
      rintro e ⟨hR', h, hz1, hz2, hs⟩
      obtain ⟨_, hr1, hr2⟩ := d.regE_ends hR'
      have hs2 := (hA.2.2 e hR' h hz1 hz2).symm.trans hs
      refine ⟨h, ⟨h, ?_, ?_⟩, ⟨hr1, hz1, hs⟩, ⟨hr2, hz2, hs2⟩⟩ <;>
        (rw [Finset.mem_union]; rintro (hz | hz))
      · exact (d.regV_lt_Z hr1).2 hz
      · exact hz1 hz
      · exact (d.regV_lt_Z hr2).2 hz
      · exact hz2 hz)
    (by
      rintro o o' hoo e (⟨hC, hR'⟩ | ⟨hR', _, _, _, hs⟩) (⟨hC', hR''⟩ | ⟨hR'', _, _, _, hs'⟩)
      · exact d.coreV_disj hoo (d.coreE_ends hC).2.1 (d.coreE_ends hC').2.1
      · exact hR' hR''
      · exact hR'' hR'
      · rw [hs] at hs'; exact hoo (Option.some.inj hs'))
    (by
      rintro o e (⟨hC, _⟩ | ⟨hR', _⟩) he0
      · exact he0.2.2.2.2 o hC
      · exact d.regE_not_hostE hm hR' he0)
    (fun e ⟨hR', _⟩ he0 => d.regE_not_hostE hm hR' he0)
    (by
      rintro e ⟨hR', _, _, _, hs⟩ o (⟨_, hR''⟩ | ⟨_, _, _, _, hs'⟩)
      · exact hR'' hR'
      · rw [hs] at hs'; cases hs')
    (by
      rintro e ⟨h, hz1, hz2⟩; rw [Finset.mem_union, not_or] at hz1 hz2
      by_cases hR' : e ∈ d.regE m
      · rcases hs : side (S.graph.edge ⟨e, h⟩).1 with _ | o
        · exact Or.inr (Or.inr ⟨hR', h, hz1.2, hz2.2, hs⟩)
        · exact Or.inr (Or.inl ⟨o, Or.inr ⟨hR', h, hz1.2, hz2.2, hs⟩⟩)
      · by_cases hcore : ∃ o, e ∈ (d.sph o).coreE
        · obtain ⟨o, hC⟩ := hcore; exact Or.inr (Or.inl ⟨o, Or.inl ⟨hC, hR'⟩⟩)
        · push Not at hcore; exact Or.inl ⟨h, hz1.1, hz2.1, fun hE => hR' (Or.inl hE), hcore⟩)

end

end BandSphereData

/-! ## 3. Word-level mask identities and host encoding bound -/

public section

/-- Word `v` of `sideWords N side` equals `0` iff `side v = none`, and `o.1 + 1` iff `side v = some o`. -/
theorem l107Child_sideWords_getD {N k : ℕ} (side : ℕ → Option (Fin k)) {v : ℕ} (hv : v < N) :
    (sideWords N side).getD v 0 =
      match side v with
      | none => 0
      | some o => o.1 + 1 := by
  unfold sideWords
  rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_ofFn]
  rfl

/-- Length of `l107ChildHostRend.encode` is bounded linearly in `H.encode.length`, `G.n`, `G.m`. -/
theorem l107ChildHostRend_encode_length_le {G : Graph} {H : Rendition} (hout_lt : H.outer < H.map.F)
    {k : ℕ} (hole : Fin k → Fin H.cells.length)
    (Vh Eh : Fin k → Set ℕ) (Vf Ef : Set ℕ) :
    (l107ChildHostRend G H hout_lt hole Vh Eh Vf Ef).encode.length ≤
      H.encode.length + 16 + k * (G.n + G.m) + G.n + G.m + 4 := by
  have hcells_sum : ∀ (f : Fin H.cells.length → Cell),
      ((List.ofFn f).flatMap Cell.encode).length = ∑ i : Fin H.cells.length, (f i).encode.length := by
    intro f; rw [List.length_flatMap, List.map_ofFn, List.sum_ofFn]; rfl
  have hH_sum : (H.cells.flatMap Cell.encode).length =
      ∑ i : Fin H.cells.length, H.cells[i].encode.length := by
    conv_lhs => rw [← List.ofFn_getElem (xs := H.cells)]
    exact hcells_sum _
  let newC : Fin H.cells.length → Cell := fun i =>
    match HostFill.holeOf hole i with
    | some o => ⟨H.cells[i].ports, l107ChildSetList G.n (Vh o), l107ChildSetList G.m (Eh o),
        H.cells[i].face⟩
    | none => H.cells[i]
  have hnew_le : ∀ i : Fin H.cells.length,
      (newC i).encode.length ≤ H.cells[i].encode.length +
        if (HostFill.holeOf hole i).isSome then G.n + G.m else 0 := by
    intro i; dsimp only [newC]
    rcases hi : HostFill.holeOf hole i with _ | o
    · simp
    · simp only [Option.isSome_some, ↓reduceIte, Cell.encode, encList, List.length_append,
        List.length_cons, List.length_nil]
      have h1 := l107ChildSetList_length_le G.n (Vh o)
      have h2 := l107ChildSetList_length_le G.m (Eh o)
      wr_omega
  have hsum_le : ∑ i : Fin H.cells.length, (newC i).encode.length ≤
      ∑ i : Fin H.cells.length, H.cells[i].encode.length + k * (G.n + G.m) := by
    calc ∑ i : Fin H.cells.length, (newC i).encode.length
        ≤ ∑ i : Fin H.cells.length, (H.cells[i].encode.length +
            if (HostFill.holeOf hole i).isSome then G.n + G.m else 0) :=
          Finset.sum_le_sum fun i _ => hnew_le i
      _ = (∑ i : Fin H.cells.length, H.cells[i].encode.length) +
          ∑ i : Fin H.cells.length, (if (HostFill.holeOf hole i).isSome then G.n + G.m else 0) :=
          Finset.sum_add_distrib
      _ ≤ (∑ i : Fin H.cells.length, H.cells[i].encode.length) + k * (G.n + G.m) := by
          gcongr
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
          apply Nat.mul_le_mul_right
          have hsub : (Finset.univ.filter fun i : Fin H.cells.length =>
              (HostFill.holeOf hole i).isSome) ⊆ Finset.univ.image hole := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hi
            obtain ⟨o, ho⟩ := hi
            exact Finset.mem_image.mpr ⟨o, Finset.mem_univ o, HostFill.holeOf_some ho⟩
          exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
  have hfree_le : (Cell.mk [] (l107ChildSetList G.n Vf) (l107ChildSetList G.m Ef)
      (H.map.F + 2)).encode.length ≤ G.n + G.m + 4 := by
    simp only [Cell.encode, encList, List.length_append, List.length_cons, List.length_nil]
    have h1 := l107ChildSetList_length_le G.n Vf
    have h2 := l107ChildSetList_length_le G.m Ef
    wr_omega
  have hmap_len : (l107ChildAddLoopMap H.map ⟨H.outer, hout_lt⟩).encode.length =
      H.map.encode.length + 16 := by
    simp only [NodeMap.encode, Map.encode, List.length_append, List.length_cons, List.length_ofFn,
      l107ChildAddLoopMap_F]
    wr_omega
  simp only [Rendition.encode, l107ChildHostRend, l107ChildHostCells, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, List.length_cons,
    List.length_nil, hmap_len, hH_sum]
  have hnew_sum : ((List.ofFn fun i : Fin H.cells.length =>
      match HostFill.holeOf hole i with
      | some o => Cell.mk H.cells[i].ports (l107ChildSetList G.n (Vh o))
          (l107ChildSetList G.m (Eh o)) H.cells[i].face
      | none => H.cells[i]).flatMap Cell.encode).length =
      ∑ i : Fin H.cells.length, (newC i).encode.length := hcells_sum newC
  rw [hnew_sum]
  wr_omega

end

end MinorDecomp
