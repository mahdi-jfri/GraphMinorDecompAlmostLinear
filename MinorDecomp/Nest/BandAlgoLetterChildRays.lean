module

public import MinorDecomp.Nest.BandAlgoLetterChildCylTab
public import MinorDecomp.Nest.BandAlgoPlanarDet
public import MinorDecomp.Nest.Lemma107BandWords
public import MinorDecomp.Nest.BandAlgoPlanarKind
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The cuts, joins and words of a letter band, read from the tables of the program (Lemma 10.7)

The child program of a band reads, besides the child cylinder, the parts of the drawing `d` of
the band: the words of the sphere of the opening, and the indices `cut` and `join` of the gap
radial paths. The letter programs compute them from their own tables. Here we show, for any band
kind, that the tables give these parts once they are the parts of the sphere:

* `BandSphereData.bandCutDet_eq`: the first vertex of a gap radial path marked by the mask of the
  opening nodes is at its cut (`cut_opening`);
* `BandSphereData.bandJoinDet_eq`: the last vertex before the cut that lies on the top level
  cycle and on the top trace is at its join (`join_last`, with `BandSphere.Γ_nodes`);
* `BandSphere.words_eq_lpSphereWords`: a sphere is written as the words `lpSphereWords` of a
  record whose fields are its parts;
* `lcCellRefMeta_diag`: in the chords that the program writes for a cell with two or three
  terminals, the chord from a terminal to itself is the chord from that terminal to another
  terminal; `lcRefineChordFn_diag`: for the other cells it is the first face of the cell. So the
  diagonal chords of the program are flags of the sphere too.
-/

namespace MinorDecomp

public section

/-! ## 1. Masks of lists and the top trace -/

/-- The mask of a list reads `1` exactly at the members of the list below its length. -/
theorem markListMask_getD_eq_one_iff_lt (N : ℕ) (ls : List ℕ) (i : ℕ) :
    (markListMask N ls).getD i 0 = 1 ↔ i < N ∧ i ∈ ls := by
  by_cases hi : i < N
  · rw [List.getD_eq_getElem _ _ (by simp [markListMask, hi])]
    simp only [markListMask, List.getElem_map, List.getElem_range]
    split_ifs with h <;> simp [h, hi]
  · rw [List.getD_eq_default _ _ (by simp [markListMask]; wr_omega)]
    simp [hi]

/-- The number that the program reads for the label of a flag is the label, or `0` for no
label. -/
theorem NodeMap.labN_sub_one (M : NodeMap) (z : Fin M.F) : M.labN z.1 - 1 = (M.lab z).getD 0 := by
  rw [NodeMap.labN_val]
  cases M.lab z <;> simp [labCode]

namespace BandSphere

variable {G : Graph} {n : ℕ} (B : BandSphere G n)

/-- The labels of the top trace, as the program reads them, are `topList`. -/
theorem topList_eq_labN : (B.Γ (top n)).map (fun z => B.M.labN z.1 - 1) = B.topList := by
  unfold topList
  exact List.map_congr_left fun z _ => NodeMap.labN_sub_one _ z

/-- A node of the top trace is a node of the map on the top level cycle (`Γ_nodes`), since every
flag of the trace has a label (`Γ_lab`). -/
theorem mem_topList_iff (v : ℕ) : v ∈ B.topList ↔ v ∈ (B.D (top n)).verts ∧ B.M.IsNode v := by
  rw [← B.Γ_nodes]
  unfold topList
  simp only [List.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨⟨w, _, hw⟩, _⟩ := B.Γ_lab _ c hc
    exact ⟨c, hc, by rw [hw]; rfl⟩
  · rintro ⟨c, hc, hlab⟩
    exact ⟨c, hc, by rw [hlab]; rfl⟩

/-- An opening node is a vertex of the graph: it labels a corner of the opening face. -/
theorem port_lt {v : ℕ} (hv : v ∈ B.ports) : v < G.n := by
  obtain ⟨x, _, pos, _, _, hlab⟩ := B.ports_app
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  exact B.nodes_lt _ ⟨_, hlab ⟨i, hi⟩⟩

/-- **A sphere as the words of a record.** When the fields of `sp` are the parts of `B` (the
map, the two faces, the opening nodes, the cells with their faces and all their chords, the
level cycles and the traces), `lpSphereWords sp` is `B.words`. -/
theorem words_eq_lpSphereWords (sp : PlanarSphereDet) (hM : B.M = sp.M)
    (hfo : B.fOpen.1 = sp.fOpen) (hfout : B.fOut.1 = sp.fOut) (hports : B.ports = sp.ports)
    (hcells : B.cells = sp.cells)
    (hfA : ∀ k : Fin B.cells.length, (B.refs k).faceA.1 = sp.faceAs.getD k.1 0)
    (hfB : ∀ k : Fin B.cells.length, (B.refs k).faceB.1 = sp.faceBs.getD k.1 0)
    (hch : ∀ k : Fin B.cells.length, ∀ a ∈ B.cells[k].ports, ∀ b ∈ B.cells[k].ports,
      ((B.refs k).chord a b).1 = sp.chord k.1 a b)
    (hD : ∀ i : Fin (3 * n + 2), B.D i = sp.D.getD i.1 ⟨[], []⟩)
    (hΓ : ∀ i : Fin (3 * n + 2), (B.Γ i).map Fin.val = sp.Γ.getD i.1 [])
    (hDlen : sp.D.length = 3 * n + 2) (hΓlen : sp.Γ.length = 3 * n + 2) :
    B.words = lpSphereWords sp := by
  have h1 : [sp.M.encode, [sp.fOpen, sp.fOut, sp.cells.length], sp.ports] =
      [B.M.encode, [B.fOpen.1, B.fOut.1, B.cells.length], B.ports] := by
    rw [← hM, ← hfo, ← hfout, ← hcells, ← hports]
  have h2 : sp.cells.map Cell.encode =
      List.ofFn (fun k : Fin B.cells.length => B.cells[k].encode) := by
    apply List.ext_getElem (by simp [hcells])
    intro j h1' h2'
    have hj : j < B.cells.length := by rw [List.length_ofFn] at h2'; exact h2'
    have hjs : j < sp.cells.length := by rw [List.length_map] at h1'; exact h1'
    simp only [List.getElem_map, List.getElem_ofFn]
    exact congrArg Cell.encode (by
      have h := congrArg (fun l : List Cell => l.getD j emptyCell) hcells.symm
      rwa [List.getD_eq_getElem _ _ hjs, List.getD_eq_getElem _ _ hj] at h)
  have h3 : (List.range sp.cells.length).map (lpRefWords sp) = List.ofFn B.refWords := by
    apply List.ext_getElem (by simp [hcells])
    intro j h1' h2'
    have hj : j < B.cells.length := by simpa using h2'
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    unfold lpRefWords BandSphere.refWords
    have hcell_get : sp.cells.getD j emptyCell = B.cells[j]'hj := by
      rw [← hcells, List.getD_eq_getElem _ _ hj]
    rw [← hfA ⟨j, hj⟩, ← hfB ⟨j, hj⟩, hcell_get]
    congr 1
    apply List.flatMap_congr
    intro a ha
    apply List.map_congr_left
    intro b hb
    exact (hch ⟨j, hj⟩ a ha b hb).symm
  have h4 : sp.D.map Cycle.verts = List.ofFn (fun i : Fin (3 * n + 2) => (B.D i).verts) := by
    apply List.ext_getElem (by simp [hDlen])
    intro j h1' h2'
    have hj : j < 3 * n + 2 := by rw [List.length_ofFn] at h2'; exact h2'
    have hjs : j < sp.D.length := hDlen.symm ▸ hj
    simp only [List.getElem_map, List.getElem_ofFn]
    rw [hD ⟨j, hj⟩, List.getD_eq_getElem _ _ hjs]
  have h5 : sp.D.map Cycle.edges = List.ofFn (fun i : Fin (3 * n + 2) => (B.D i).edges) := by
    apply List.ext_getElem (by simp [hDlen])
    intro j h1' h2'
    have hj : j < 3 * n + 2 := by rw [List.length_ofFn] at h2'; exact h2'
    have hjs : j < sp.D.length := hDlen.symm ▸ hj
    simp only [List.getElem_map, List.getElem_ofFn]
    rw [hD ⟨j, hj⟩, List.getD_eq_getElem _ _ hjs]
  have h6 : sp.Γ = List.ofFn (fun i : Fin (3 * n + 2) => (B.Γ i).map Fin.val) := by
    apply List.ext_getElem (by simp [hΓlen])
    intro j h1' h2'
    have hj : j < 3 * n + 2 := by rw [List.length_ofFn] at h2'; exact h2'
    have hjs : j < sp.Γ.length := hΓlen.symm ▸ hj
    simp only [List.getElem_ofFn]
    rw [hΓ ⟨j, hj⟩, List.getD_eq_getElem _ _ hjs]
  unfold lpSphereWords lpSphereParts BandSphere.words BandSphere.parts
  rw [h1, h2, h3, h4, h5, h6]

/-- **A sphere with new diagonal chords as the words of a record.** The form of
`words_eq_lpSphereWords` for `B.withDiagChords diag`: the chords between distinct terminals are
those of `B`, and the diagonal chords are `diag`. -/
theorem withDiagChords_words_eq (diag : Fin B.cells.length → ℕ → Fin B.M.F) (sp : PlanarSphereDet)
    (hM : B.M = sp.M) (hfo : B.fOpen.1 = sp.fOpen) (hfout : B.fOut.1 = sp.fOut)
    (hports : B.ports = sp.ports) (hcells : B.cells = sp.cells)
    (hfA : ∀ k : Fin B.cells.length, (B.refs k).faceA.1 = sp.faceAs.getD k.1 0)
    (hfB : ∀ k : Fin B.cells.length, (B.refs k).faceB.1 = sp.faceBs.getD k.1 0)
    (hch : ∀ k : Fin B.cells.length, ∀ a ∈ B.cells[k].ports, ∀ b ∈ B.cells[k].ports, a ≠ b →
      ((B.refs k).chord a b).1 = sp.chord k.1 a b)
    (hdiag : ∀ k : Fin B.cells.length, ∀ a ∈ B.cells[k].ports, (diag k a).1 = sp.chord k.1 a a)
    (hD : ∀ i : Fin (3 * n + 2), B.D i = sp.D.getD i.1 ⟨[], []⟩)
    (hΓ : ∀ i : Fin (3 * n + 2), (B.Γ i).map Fin.val = sp.Γ.getD i.1 [])
    (hDlen : sp.D.length = 3 * n + 2) (hΓlen : sp.Γ.length = 3 * n + 2) :
    (B.withDiagChords diag).words = lpSphereWords sp := by
  refine (B.withDiagChords diag).words_eq_lpSphereWords sp hM hfo hfout hports hcells hfA hfB
    ?_ hD hΓ hDlen hΓlen
  intro k a ha b hb
  change (((B.refs k).withDiag (diag k)).chord a b).1 = _
  simp only [CellRefinement.withDiag]
  split_ifs with hab
  · subst hab
    exact hdiag k a ha
  · exact hch k a ha b hb hab

end BandSphere

/-! ## 2. The cut and the join of a gap radial path -/

namespace BandSphereData

variable {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
  {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
  {κ : BandKind} {r : ℕ} {blk : Fin (κ.blocks * r) → Fin K} {L Gd : List Path}
  {gpairs : List (ℕ × ℕ)} {nG : Fin κ.openings → ℕ}
  {gap : (o : Fin κ.openings) → Fin (nG o) → Fin K}
  (d : BandSphereData D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)

/-- **The cut of a gap radial path from the mask of the opening nodes.** The cut is the first place
where the radial path meets an opening node (`cut_opening`), and the opening nodes are vertices of
the graph (`BandSphere.port_lt`). -/
theorem bandCutDet_eq (o : Fin κ.openings) (k : Fin (nG o)) :
    bandCutDet (P (gap o k)) (markListMask S.graph.n (d.sph o).ports) = d.cut o k := by
  have hco := d.cut_opening o k
  have hlt := (d.join_lt_cut o k).2
  refine bandCutDet_spec (S := {v | v < S.graph.n ∧ v ∈ (d.sph o).ports})
    (fun j _ => markListMask_getD_eq_one_iff_lt _ _ _) hlt ?_ ?_
  · rw [← List.getD_eq_getElem _ 0 hlt]
    exact ⟨(d.sph o).port_lt hco.1, hco.1⟩
  · intro t ht h
    rw [← List.getD_eq_getElem _ 0 (Nat.lt_trans ht hlt)] at h
    exact hco.2.2 t ht o h.2

/-- **The join of a gap radial path from the masks of the top level cycle and of the top trace.**
Before the cut, the vertices on the top level cycle and on the top trace are the nodes of the map on
that cycle (`BandSphere.mem_topList_iff`). The join is the last of them (`join_last`). -/
theorem bandJoinDet_eq (o : Fin κ.openings) (k : Fin (nG o)) :
    bandJoinDet (P (gap o k)) (d.cut o k)
      (markListMask S.graph.n ((d.sph o).D (BandSphere.top n)).verts)
      (markListMask S.graph.n (d.sph o).topList) = d.join o k := by
  classical
  obtain ⟨hjlt, hclt⟩ := d.join_lt_cut o k
  have hjl := d.join_last o k
  let A : Set ℕ := {v | v < S.graph.n ∧ v ∈ ((d.sph o).D (BandSphere.top n)).verts}
  let B : Set ℕ := {v | v < S.graph.n ∧ v ∈ (d.sph o).topList}
  have hAB : ∀ v, v ∈ A ∧ v ∈ B ↔
      v ∈ ((d.sph o).D (BandSphere.top n)).verts ∧ (d.sph o).M.IsNode v := by
    intro v
    simp only [A, B, Set.mem_ofPred_eq, BandSphere.mem_topList_iff]
    constructor
    · rintro ⟨⟨_, h1⟩, _, _, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      have hv := (d.sph o).nodes_lt v h2
      exact ⟨⟨hv, h1⟩, hv, h1, h2⟩
  let Sx : Finset (Fin (d.cut o k)) := Finset.univ.filter fun j =>
    (P (gap o k)).verts[j.1]'(Nat.lt_trans j.2 hclt) ∈ A ∧
      (P (gap o k)).verts[j.1]'(Nat.lt_trans j.2 hclt) ∈ B
  have hmem_join : (⟨d.join o k, hjlt⟩ : Fin (d.cut o k)) ∈ Sx := by
    simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hAB, ← List.getD_eq_getElem _ 0]
    exact ⟨hjl.1, hjl.2.2.1⟩
  have hne : Sx.Nonempty := ⟨_, hmem_join⟩
  rw [bandJoinDet_spec (le_of_lt hclt) (A := A) (B := B)
    (fun j _ => markListMask_getD_eq_one_iff_lt _ _ _)
    (fun j _ => markListMask_getD_eq_one_iff_lt _ _ _) Sx (fun j => by simp [Sx]) hne]
  apply le_antisymm
  · by_contra hgt
    have hgt' : d.join o k < (Sx.max' hne).1 := Nat.lt_of_not_ge hgt
    have hmax_mem := Finset.max'_mem Sx hne
    simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and] at hmax_mem
    rw [hAB, ← List.getD_eq_getElem _ 0] at hmax_mem
    exact (hjl.2.2.2 _ hgt' (le_of_lt (Sx.max' hne).2) hmax_mem.1).2 hmax_mem.2
  · exact Finset.le_max' Sx _ hmem_join

end BandSphereData

/-! ## 3. The diagonal chords of the program -/

/-- Three distinct numbers hold one that differs from any two given numbers. -/
private theorem exists_mem_ne_ne {x y z : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (s t : ℕ) : ∃ b ∈ [x, y, z], b ≠ s ∧ b ≠ t := by
  by_cases h1 : x ≠ s ∧ x ≠ t
  · exact ⟨x, by simp, h1⟩
  by_cases h2 : y ≠ s ∧ y ≠ t
  · exact ⟨y, by simp, h2⟩
  exact ⟨z, by simp, by wr_omega, by wr_omega⟩

/-- Three distinct numbers hold two others than any one of them. -/
private theorem exists_two_ne {x y z a : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ha : a ∈ [x, y, z]) : ∃ p ∈ [x, y, z], ∃ q ∈ [x, y, z], p ≠ q ∧ p ≠ a ∧ q ≠ a := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact ⟨y, by simp, z, by simp, hyz, hxy.symm, hxz.symm⟩
  · exact ⟨x, by simp, z, by simp, hxz, hxy, hyz.symm⟩
  · exact ⟨x, by simp, y, by simp, hxy, hxz, hyz⟩

/-- The diagonal of the chords of a cell with three terminals, as the program names them by three
numbers `u`, `v`, `w`. -/
private theorem ch3_diag {x y z u v w base : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (mp : ℕ → ℕ) (ch : ℕ → ℕ → ℕ) (hch : ∀ a b, ch a b =
      if a = u then (if b = v then base + 2 else base + 11)
      else if a = v then (if b = w then base + 6 else base + 3)
      else if b = u then base + 10 else base + 7)
    (hrev : ∀ p ∈ [x, y, z], ∀ q ∈ [x, y, z], p ≠ q → mp (ch p q) ≠ mp (ch q p))
    (hinj : ∀ a ∈ [x, y, z], ∀ p ∈ [x, y, z], ∀ q ∈ [x, y, z], a ≠ p → a ≠ q → p ≠ q →
      mp (ch a p) ≠ mp (ch a q))
    {a : ℕ} (ha : a ∈ [x, y, z]) : ∃ b ∈ [x, y, z], b ≠ a ∧ ch a a = ch a b := by
  by_cases hau : a = u
  · subst hau
    by_cases hav : a = v
    · -- `u = v` would give one chord both ways between the two other terminals
      subst hav
      exfalso
      obtain ⟨p, hp, q, hq, hpq, hpa, hqa⟩ := exists_two_ne hxy hxz hyz ha
      exact hrev p hp q hq hpq (by simp [hch, hpa, hqa])
    · obtain ⟨b, hb, hba, hbv⟩ := exists_mem_ne_ne hxy hxz hyz a v
      exact ⟨b, hb, hba, by simp [hch, hav, hbv]⟩
  · by_cases hav : a = v
    · subst hav
      by_cases haw : a = w
      · -- `v = w` would give one chord from `v` to both other terminals
        subst haw
        exfalso
        obtain ⟨p, hp, q, hq, hpq, hpa, hqa⟩ := exists_two_ne hxy hxz hyz ha
        exact hinj a ha p hp q hq (Ne.symm hpa) (Ne.symm hqa) hpq (by simp [hch, hau, hpa, hqa])
      · obtain ⟨b, hb, hba, hbw⟩ := exists_mem_ne_ne hxy hxz hyz a w
        exact ⟨b, hb, hba, by simp [hch, hau, haw, hbw]⟩
    · obtain ⟨b, hb, hba, hbu⟩ := exists_mem_ne_ne hxy hxz hyz a u
      exact ⟨b, hb, hba, by simp [hch, hau, hav, hbu]⟩

/-- **The diagonal chords of the program.** For a cell with two or three distinct terminals, the
chord that the program writes from a terminal to itself is the chord from that terminal to some
other terminal. The hypotheses ask that the chords between distinct terminals, moved by `mp`, are
flags with the labels of a refinement: the chord from `p` to `q` differs from the chord from `q` to
`p`, and two chords from one terminal to two other terminals differ. With three terminals the
program names the terminals by the labels of three of its flags, and these hypotheses rule out names
that would give a terminal no other chord equal to its diagonal. -/
theorem lcCellRefMeta_diag (M' : NodeMap) (c : Cell) (base : ℕ) (mp : ℕ → ℕ)
    (hnd : c.ports.Nodup) (h23 : c.ports.length = 2 ∨ c.ports.length = 3)
    (hrev : ∀ p ∈ c.ports, ∀ q ∈ c.ports, p ≠ q →
      mp ((lcCellRefMeta M' c base).2.2 p q) ≠ mp ((lcCellRefMeta M' c base).2.2 q p))
    (hinj : ∀ a ∈ c.ports, ∀ p ∈ c.ports, ∀ q ∈ c.ports, a ≠ p → a ≠ q → p ≠ q →
      mp ((lcCellRefMeta M' c base).2.2 a p) ≠ mp ((lcCellRefMeta M' c base).2.2 a q))
    {a : ℕ} (ha : a ∈ c.ports) :
    ∃ b ∈ c.ports, b ≠ a ∧
      (lcCellRefMeta M' c base).2.2 a a = (lcCellRefMeta M' c base).2.2 a b := by
  rcases h23 with h2 | h3
  · -- two terminals: the chord does not depend on its second end
    obtain ⟨x, y, hxy⟩ : ∃ x y, c.ports = [x, y] := by
      match hps : c.ports, h2 with
      | [x, y], _ => exact ⟨x, y, rfl⟩
    have hne : x ≠ y := by
      have := hnd; rw [hxy] at this; simpa using this
    have hch : ∀ a b, (lcCellRefMeta M' c base).2.2 a b =
        if a = M'.labN base - 1 then base else base + 1 := by
      intro a b
      simp only [lcCellRefMeta, h2, ↓reduceIte]
    rw [hxy] at ha ⊢
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨y, by simp, hne.symm, by simp only [hch]⟩
    · exact ⟨x, by simp, hne, by simp only [hch]⟩
  · -- three terminals
    obtain ⟨x, y, z, hxyz⟩ : ∃ x y z, c.ports = [x, y, z] := by
      match hps : c.ports, h3 with
      | [x, y, z], _ => exact ⟨x, y, z, rfl⟩
    have hnd' := hnd
    rw [hxyz] at hnd'
    simp only [List.nodup_cons, List.mem_cons, or_false, not_or, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true] at hnd'
    obtain ⟨⟨hxy, hxz⟩, hyz⟩ := hnd'
    have hch : ∀ a b, (lcCellRefMeta M' c base).2.2 a b =
        if a = M'.labN (base + 2) - 1 then
          (if b = M'.labN (base + 6) - 1 then base + 2 else base + 11)
        else if a = M'.labN (base + 6) - 1 then
          (if b = M'.labN (base + 10) - 1 then base + 6 else base + 3)
        else if b = M'.labN (base + 2) - 1 then base + 10 else base + 7 := by
      intro a b
      simp only [lcCellRefMeta, h3]
      rfl
    rw [hxyz] at ha hrev hinj ⊢
    exact ch3_diag hxy hxz hyz mp _ hch (fun p hp q hq h => hrev p hp q hq h)
      (fun a ha p hp q hq h1 h2 h3 => hinj a ha p hp q hq h1 h2 h3) ha

/-- **The diagonal chords of a refined list of cells.** In the chords that the program writes
for the cells of a refined map, the chord from a terminal to itself is the chord from that terminal
to another terminal when the cell has two or three terminals (`lcCellRefMeta_diag`), and it is the
first face of the cell otherwise. The hypotheses on `mp` are those of `lcCellRefMeta_diag`. -/
theorem lcRefineChordFn_diag (F0 : ℕ) (M' : NodeMap) (cells : List Cell) (center k : ℕ)
    (mp : ℕ → ℕ) (hnd : (cells.getD k emptyCell).ports.Nodup)
    (hrev : ∀ p ∈ (cells.getD k emptyCell).ports, ∀ q ∈ (cells.getD k emptyCell).ports, p ≠ q →
      mp (lcRefineChordFn F0 M' cells center k p q) ≠ mp (lcRefineChordFn F0 M' cells center k q p))
    (hinj : ∀ a ∈ (cells.getD k emptyCell).ports, ∀ p ∈ (cells.getD k emptyCell).ports,
      ∀ q ∈ (cells.getD k emptyCell).ports, a ≠ p → a ≠ q → p ≠ q →
        mp (lcRefineChordFn F0 M' cells center k a p) ≠
          mp (lcRefineChordFn F0 M' cells center k a q))
    {a : ℕ} (ha : a ∈ (cells.getD k emptyCell).ports) :
    (∃ b ∈ (cells.getD k emptyCell).ports, b ≠ a ∧
      lcRefineChordFn F0 M' cells center k a a = lcRefineChordFn F0 M' cells center k a b) ∨
    lcRefineChordFn F0 M' cells center k a a = (lcRefineFaceAs F0 M' cells center).getD k 0 := by
  by_cases h23 : (cells.getD k emptyCell).ports.length = 2 ∨
      (cells.getD k emptyCell).ports.length = 3
  · exact Or.inl (lcCellRefMeta_diag M' _ _ mp hnd h23 hrev hinj ha)
  · right
    have hk : k < cells.length := by
      by_contra hk
      rw [List.getD_eq_default _ _ (by wr_omega)] at ha
      simp [emptyCell] at ha
    have key : ∀ base, (lcCellRefMeta M' (cells.getD k emptyCell) base).2.2 a a =
        (cells.getD k emptyCell).face ∧
        (lcCellRefMeta M' (cells.getD k emptyCell) base).1 = (cells.getD k emptyCell).face := by
      intro base
      generalize cells.getD k emptyCell = c at h23 ⊢
      rw [not_or] at h23
      simp only [lcCellRefMeta, h23.1, h23.2, ↓reduceIte, and_self]
    have hfa : (lcRefineFaceAs F0 M' cells center).getD k 0 = (cells.getD k emptyCell).face := by
      unfold lcRefineFaceAs
      rw [List.getD_eq_getElem (List.map _ (List.range cells.length)) 0 (by simpa using hk),
        List.getElem_map, List.getElem_range]
      split_ifs
      · rfl
      · exact (key _).2
    rw [hfa]
    exact (key _).1

end

end MinorDecomp
