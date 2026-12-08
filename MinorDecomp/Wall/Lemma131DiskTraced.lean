module

public import MinorDecomp.Wall.Lemma131RefineCell
import MinorDecomp.Wram.FastArithHook

/-!
# Concrete `TracedMap` from `IsDiskMap` chord-refinement fold for Lemma 13.1

Proves `diskTracedMap`: folding `diskRefineCell` over all non-vortex cells `i ≠ R.center` of an
`IsDiskMap` cylindrical rendition produces an explicit `TracedMap S R` with closed-form
`shrunkFace` (`diskRefineShrunk`) and `chord` (`diskRefineChord`), `T.map.F ≤ R.map.F + 12 * R.cells.length`,
and every flag labeled in the same node predicate `P`.
-/

namespace MinorDecomp

private def CellRefinement.lift' {M M' : NodeMap} {c : Cell} (cr : CellRefinement M c)
    (hF : M.F ≤ M'.F)
    (hmap_t0 : ∀ z : Fin M.F, M'.t0 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ =
      ⟨(M.t0 z).1, Nat.lt_of_lt_of_le (M.t0 z).2 hF⟩)
    (hmap_t2 : ∀ z : Fin M.F, M'.t2 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ =
      ⟨(M.t2 z).1, Nat.lt_of_lt_of_le (M.t2 z).2 hF⟩)
    (hmap_lab : ∀ z : Fin M.F, M'.lab ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ = M.lab z)
    (hmap_e : ∀ u v : Fin M.F,
      M'.SameEdge ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 hF⟩ ↔ M.SameEdge u v)
    (hmap_fA : ∀ v : Fin M.F,
      M'.SameFace ⟨cr.faceA.1, Nat.lt_of_lt_of_le cr.faceA.2 hF⟩
        ⟨v.1, Nat.lt_of_lt_of_le v.2 hF⟩ ↔ M.SameFace cr.faceA v)
    (hmap_fB : ∀ v : Fin M.F,
      M'.SameFace ⟨cr.faceB.1, Nat.lt_of_lt_of_le cr.faceB.2 hF⟩
        ⟨v.1, Nat.lt_of_lt_of_le v.2 hF⟩ ↔ M.SameFace cr.faceB v)
    (hmap_fA_mem : ∀ z : Fin M'.F,
      M'.SameFace ⟨cr.faceA.1, Nat.lt_of_lt_of_le cr.faceA.2 hF⟩ z →
        ∃ w : Fin M.F, z = ⟨w.1, Nat.lt_of_lt_of_le w.2 hF⟩ ∧ M.SameFace cr.faceA w) :
    CellRefinement M' c :=
  let liftF (z : Fin M.F) : Fin M'.F := ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩
  { faceA := liftF cr.faceA
    faceB := liftF cr.faceB
    chord := fun a b => liftF (cr.chord a b)
    faceB_eq_of_ne_two := fun h => congrArg liftF (cr.faceB_eq_of_ne_two h)
    faceA_ne_faceB_of_two := fun h hsf => cr.faceA_ne_faceB_of_two h ((hmap_fA cr.faceB).mp hsf)
    port_in_faceA := fun p hp => by
      obtain ⟨z, hzf, hzl⟩ := cr.port_in_faceA p hp
      exact ⟨liftF z, ((hmap_fA z).mpr hzf.symm).symm, (hmap_lab z).trans hzl⟩
    port_in_faceB := fun p hp => by
      obtain ⟨z, hzf, hzl⟩ := cr.port_in_faceB p hp
      exact ⟨liftF z, ((hmap_fB z).mpr hzf.symm).symm, (hmap_lab z).trans hzl⟩
    chord_lab := fun a ha b hb hab => by
      obtain ⟨h1, h2⟩ := cr.chord_lab a ha b hb hab
      exact ⟨(hmap_lab _).trans h1, by rw [hmap_t0]; exact (hmap_lab _).trans h2⟩
    chord_t0 := fun a ha b hb hab => by
      rw [hmap_t0]; exact congrArg liftF (cr.chord_t0 a ha b hb hab)
    chord_sameFace_faceA := fun a ha b hb hab =>
      ((hmap_fA _).mpr (cr.chord_sameFace_faceA a ha b hb hab).symm).symm
    chord_t2_faceB_of_two := fun h2 a ha b hb hab => by
      rw [hmap_t2]; exact ((hmap_fB _).mpr (cr.chord_t2_faceB_of_two h2 a ha b hb hab).symm).symm
    chord_sameEdge_iff := fun a ha b hb hab a' ha' b' hb' hab' =>
      (hmap_e _ _).trans (cr.chord_sameEdge_iff a ha b hb hab a' ha' b' hb' hab')
    tri_boundary := fun h3 z hz => by
      obtain ⟨w, rfl, hw⟩ := hmap_fA_mem z hz.symm
      obtain ⟨a, ha, b, hb, hab, hse⟩ := cr.tri_boundary h3 w hw.symm
      exact ⟨a, ha, b, hb, hab, (hmap_e _ _).mpr hse⟩
    tri_t2_ne := fun h3 a ha b hb hab hsf => by
      rw [hmap_t2] at hsf
      exact cr.tri_t2_ne h3 a ha b hb hab ((hmap_fA _).mp hsf.symm).symm }

private structure DiskFoldInv (M₀ Mk : BaseMap) (cells : List Cell) (center k : ℕ) where
  hF : M₀.F ≤ Mk.F
  valid : Mk.IsValid
  euler : Mk.eulerChar = M₀.eulerChar
  isNode_iff : ∀ v, Mk.IsNode v ↔ M₀.IsNode v
  t0_old : ∀ z : Fin M₀.F, Mk.t0 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ =
    ⟨(M₀.t0 z).1, Nat.lt_of_lt_of_le (M₀.t0 z).2 hF⟩
  t2_old : ∀ z : Fin M₀.F, Mk.t2 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ =
    ⟨(M₀.t2 z).1, Nat.lt_of_lt_of_le (M₀.t2 z).2 hF⟩
  lab_old : ∀ z : Fin M₀.F, Mk.lab ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ = M₀.lab z
  lab_pred : ∀ (P : ℕ → Prop), (∀ z : Fin M₀.F, ∃ v, P v ∧ M₀.lab z = some v) →
    ∀ z : Fin Mk.F, ∃ v, P v ∧ Mk.lab z = some v
  sameEdge_old : ∀ u v : Fin M₀.F,
    Mk.SameEdge ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 hF⟩ ↔ M₀.SameEdge u v
  refs : ∀ (i : Fin cells.length), i.1 < k → i.1 ≠ center →
    CellRefinement Mk.toNodeMap cells[i]
  ref_faceA_val : ∀ (i : Fin cells.length) (hik : i.1 < k) (hic : i.1 ≠ center),
    (refs i hik hic).faceA.1 = diskRefineShrunk M₀ cells center i.1
  ref_chord_val : ∀ (i : Fin cells.length) (hik : i.1 < k) (hic : i.1 ≠ center),
    ∀ a ∈ cells[i].ports, ∀ b ∈ cells[i].ports, a ≠ b →
      ((refs i hik hic).chord a b).1 =
        diskRefineChord Mk.toNodeMap cells (diskRefineBase M₀ cells center) i.1 a b
  chord_not_sameEdge_old : ∀ (i : Fin cells.length) (hik : i.1 < k) (hic : i.1 ≠ center),
    ∀ a ∈ cells[i].ports, ∀ b ∈ cells[i].ports, a ≠ b → ∀ u : Fin M₀.F,
      ¬ Mk.SameEdge ((refs i hik hic).chord a b) ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩
  chords_disjoint : ∀ (i j : Fin cells.length) (hik : i.1 < k) (hic : i.1 ≠ center)
    (hjk : j.1 < k) (hjc : j.1 ≠ center), i ≠ j →
    ∀ a ∈ cells[i].ports, ∀ b ∈ cells[i].ports, a ≠ b →
    ∀ a' ∈ cells[j].ports, ∀ b' ∈ cells[j].ports, a' ≠ b' →
      ¬ Mk.SameEdge ((refs i hik hic).chord a b) ((refs j hjk hjc).chord a' b')
  faces_disjoint : ∀ (i j : Fin cells.length) (hik : i.1 < k) (hic : i.1 ≠ center)
    (hjk : j.1 < k) (hjc : j.1 ≠ center), i ≠ j →
      ¬ Mk.SameFace (refs i hik hic).faceA (refs j hjk hjc).faceA ∧
      ¬ Mk.SameFace (refs i hik hic).faceA (refs j hjk hjc).faceB ∧
      ¬ Mk.SameFace (refs i hik hic).faceB (refs j hjk hjc).faceA ∧
      ¬ Mk.SameFace (refs i hik hic).faceB (refs j hjk hjc).faceB
  untouched_sameFace : ∀ u : Fin M₀.F,
    (∀ (i : Fin cells.length), i.1 < k → i.1 ≠ center → ∀ hcf : cells[i].face < M₀.F, ¬ M₀.SameFace ⟨cells[i].face, hcf⟩ u) →
    ∀ v : Fin M₀.F,
      Mk.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 hF⟩ ↔ M₀.SameFace u v
  untouched_mem : ∀ u : Fin M₀.F,
    (∀ (i : Fin cells.length), i.1 < k → i.1 ≠ center → ∀ hcf : cells[i].face < M₀.F, ¬ M₀.SameFace ⟨cells[i].face, hcf⟩ u) →
    ∀ z : Fin Mk.F,
      Mk.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ z →
        ∃ w : Fin M₀.F, z = ⟨w.1, Nat.lt_of_lt_of_le w.2 hF⟩ ∧ M₀.SameFace u w
  untouched_appears : ∀ u : Fin M₀.F,
    (∀ (i : Fin cells.length), i.1 < k → i.1 ≠ center → ∀ hcf : cells[i].face < M₀.F, ¬ M₀.SameFace ⟨cells[i].face, hcf⟩ u) →
    ∀ ω, M₀.AppearsAround u ω → Mk.AppearsAround ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ω
  untouched_faceLength : ∀ u : Fin M₀.F,
    (∀ (i : Fin cells.length), i.1 < k → i.1 ≠ center → ∀ hcf : cells[i].face < M₀.F, ¬ M₀.SameFace ⟨cells[i].face, hcf⟩ u) →
    Mk.faceLength ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ = M₀.faceLength u
  refs_ne_untouched : ∀ (i : Fin cells.length) (hik : i.1 < k) (hic : i.1 ≠ center) (u : Fin M₀.F),
    (∀ (j : Fin cells.length), j.1 < k → j.1 ≠ center → ∀ hcf : cells[j].face < M₀.F, ¬ M₀.SameFace ⟨cells[j].face, hcf⟩ u) →
    ¬ Mk.SameFace (refs i hik hic).faceA ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ∧
    ¬ Mk.SameFace (refs i hik hic).faceB ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩

private lemma nodeMapLabTable_getD_lift {M M' : NodeMap} (hF : M.F ≤ M'.F)
    (hlab : ∀ z : Fin M.F, M'.lab ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ = M.lab z)
    {k : ℕ} (hk : k < M.F) :
    (nodeMapLabTable M').getD k 0 = (nodeMapLabTable M).getD k 0 := by
  rw [nodeMapLabTable_getD M' ⟨k, Nat.lt_of_lt_of_le hk hF⟩,
      nodeMapLabTable_getD M ⟨k, hk⟩, hlab ⟨k, hk⟩]

private lemma diskRefineFold_spec {M₀ : BaseMap} (hM₀ : M₀.IsValid) (cells : List Cell) (center : ℕ)
    (hcells : ∀ i : Fin cells.length, i.1 ≠ center →
      cells[i].ports.Nodup ∧ cells[i].ports.length ≤ 3 ∧
      ∃ h : cells[i].face < M₀.F, M₀.AppearsAround ⟨cells[i].face, h⟩ cells[i].ports ∧
        (cells[i].ports.length = 2 → M₀.faceLength ⟨cells[i].face, h⟩ = 2) ∧
        (cells[i].ports.length = 3 → M₀.faceLength ⟨cells[i].face, h⟩ = 3))
    (hdist : ∀ i j : Fin cells.length, i ≠ j →
      ∀ (hi : cells[i].face < M₀.F) (hj : cells[j].face < M₀.F),
        ¬ M₀.SameFace ⟨cells[i].face, hi⟩ ⟨cells[j].face, hj⟩) :
    ∀ k ≤ cells.length, Nonempty (DiskFoldInv M₀ (diskRefineFold M₀ cells center k) cells center k) := by
  intro k hk_le
  induction k with
  | zero =>
    exact ⟨{
      hF := le_rfl, valid := hM₀, euler := rfl, isNode_iff := fun _ => Iff.rfl
      t0_old := fun _ => rfl, t2_old := fun _ => rfl, lab_old := fun _ => rfl
      lab_pred := fun _ hP => hP
      sameEdge_old := fun _ _ => Iff.rfl
      refs := fun _ hik => by wr_omega
      ref_faceA_val := fun _ hik => by wr_omega
      ref_chord_val := fun _ hik => by wr_omega
      chord_not_sameEdge_old := fun _ hik => by wr_omega
      chords_disjoint := fun _ _ hik => by wr_omega
      faces_disjoint := fun _ _ hik => by wr_omega
      untouched_sameFace := fun _ _ _ => Iff.rfl
      untouched_mem := fun _ _ z hz => ⟨z, rfl, hz⟩
      untouched_appears := fun _ _ _ h => h
      untouched_faceLength := fun _ _ => rfl
      refs_ne_untouched := fun _ hik => by wr_omega }⟩
  | succ k ih =>
    obtain ⟨inv⟩ := ih (by wr_omega)
    have hk : k < cells.length := by wr_omega
    by_cases hkc : k = center
    · have hfold_eq : diskRefineFold M₀ cells center (k + 1) = diskRefineFold M₀ cells center k := by
        change (if hk' : k < cells.length then if k = center then diskRefineFold M₀ cells center k else _ else _) = _
        rw [dif_pos hk, if_pos hkc]
      have hlt_lt : ∀ {i : Fin cells.length}, i.1 < k + 1 → i.1 ≠ center → i.1 < k := fun hik hic => by wr_omega
      have hunt_lt : ∀ {u : Fin M₀.F},
          (∀ i : Fin cells.length, i.1 < k + 1 → i.1 ≠ center → ∀ hcf : cells[i].face < M₀.F, ¬ M₀.SameFace ⟨cells[i].face, hcf⟩ u) →
          (∀ i : Fin cells.length, i.1 < k → i.1 ≠ center → ∀ hcf : cells[i].face < M₀.F, ¬ M₀.SameFace ⟨cells[i].face, hcf⟩ u) :=
        fun h i hi hic => h i (by wr_omega) hic
      rw [hfold_eq]
      exact ⟨{
        hF := inv.hF, valid := inv.valid, euler := inv.euler, isNode_iff := inv.isNode_iff
        t0_old := inv.t0_old, t2_old := inv.t2_old, lab_old := inv.lab_old, lab_pred := inv.lab_pred
        sameEdge_old := inv.sameEdge_old
        refs := fun i hik hic => inv.refs i (hlt_lt hik hic) hic
        ref_faceA_val := fun i hik hic => inv.ref_faceA_val i (hlt_lt hik hic) hic
        ref_chord_val := fun i hik hic => inv.ref_chord_val i (hlt_lt hik hic) hic
        chord_not_sameEdge_old := fun i hik hic => inv.chord_not_sameEdge_old i (hlt_lt hik hic) hic
        chords_disjoint := fun i j hik hic hjk hjc hij =>
          inv.chords_disjoint i j (hlt_lt hik hic) hic (hlt_lt hjk hjc) hjc hij
        faces_disjoint := fun i j hik hic hjk hjc hij =>
          inv.faces_disjoint i j (hlt_lt hik hic) hic (hlt_lt hjk hjc) hjc hij
        untouched_sameFace := fun u hu => inv.untouched_sameFace u (hunt_lt hu)
        untouched_mem := fun u hu => inv.untouched_mem u (hunt_lt hu)
        untouched_appears := fun u hu => inv.untouched_appears u (hunt_lt hu)
        untouched_faceLength := fun u hu => inv.untouched_faceLength u (hunt_lt hu)
        refs_ne_untouched := fun i hik hic u hu => inv.refs_ne_untouched i (hlt_lt hik hic) hic u (hunt_lt hu) }⟩
    · -- Refine non-vortex cell `k ≠ center`:
      wr_set Mk := diskRefineFold M₀ cells center k
      wr_set ck := cells[k]'hk
      have hfold_eq : diskRefineFold M₀ cells center (k + 1) = diskRefineCell Mk ck := by
        show (if hk' : k < cells.length then if k = center then _ else diskRefineCell Mk (cells[k]'hk') else _) = _
        simp only [hk, hkc, ↓reduceDIte, ↓reduceIte]
        rfl
      obtain ⟨hnd_k, hlen_k, hfk0, happ_k0, hfl2_k0, hfl3_k0⟩ := hcells ⟨k, hk⟩ hkc
      simp only [Fin.getElem_fin] at hnd_k hlen_k hfk0 happ_k0 hfl2_k0 hfl3_k0
      change ck.ports.Nodup at hnd_k
      change ck.ports.length ≤ 3 at hlen_k
      change ck.face < M₀.F at hfk0
      change M₀.AppearsAround ⟨ck.face, hfk0⟩ ck.ports at happ_k0
      change ck.ports.length = 2 → M₀.faceLength ⟨ck.face, hfk0⟩ = 2 at hfl2_k0
      change ck.ports.length = 3 → M₀.faceLength ⟨ck.face, hfk0⟩ = 3 at hfl3_k0
      have hk_unt : ∀ i : Fin cells.length, i.1 < k → i.1 ≠ center →
          ∀ hcf : cells[i].face < M₀.F, ¬ M₀.SameFace ⟨cells[i].face, hcf⟩ ⟨ck.face, hfk0⟩ := by
        intro i hik _ hcf
        exact hdist i ⟨k, hk⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; wr_omega) hcf hfk0
      have hfk : ck.face < Mk.F := Nat.lt_of_lt_of_le hfk0 inv.hF
      have happ_k : Mk.AppearsAround ⟨ck.face, hfk⟩ ck.ports :=
        inv.untouched_appears ⟨ck.face, hfk0⟩ hk_unt ck.ports happ_k0
      have hfl_k : (ck.ports.length = 2 → Mk.faceLength ⟨ck.face, hfk⟩ = 2) ∧
          (ck.ports.length = 3 → Mk.faceLength ⟨ck.face, hfk⟩ = 3) := by
        have hfl_eq := inv.untouched_faceLength ⟨ck.face, hfk0⟩ hk_unt
        exact ⟨fun h => hfl_eq.trans (hfl2_k0 h), fun h => hfl_eq.trans (hfl3_k0 h)⟩
      obtain ⟨st⟩ := diskRefineCell_spec inv.valid hnd_k hlen_k hfk happ_k hfl_k
      let Mk1 := diskRefineCell Mk ck
      have hF_le : M₀.F ≤ Mk1.F := le_trans inv.hF st.hF
      have hcast : ∀ z : Fin M₀.F, (⟨(⟨z.1, Nat.lt_of_lt_of_le z.2 inv.hF⟩ : Fin Mk.F).1,
          Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le z.2 inv.hF) st.hF⟩ : Fin Mk1.F) =
          ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_le⟩ := fun _ => rfl
      have hprev_ne_ck : ∀ (i : Fin cells.length) (hik : i.1 < k) (hic : i.1 ≠ center),
          ¬ Mk.SameFace ⟨ck.face, hfk⟩ (inv.refs i hik hic).faceA ∧
          ¬ Mk.SameFace ⟨ck.face, hfk⟩ (inv.refs i hik hic).faceB := by
        intro i hik hic
        have h := inv.refs_ne_untouched i hik hic ⟨ck.face, hfk0⟩ hk_unt
        exact ⟨fun hsf => h.1 hsf.symm, fun hsf => h.2 hsf.symm⟩
      let liftRef (i : Fin cells.length) (hik : i.1 < k) (hic : i.1 ≠ center) :
          CellRefinement Mk1.toNodeMap cells[i] :=
        (inv.refs i hik hic).lift' st.hF st.t0_old st.t2_old st.lab_old st.sameEdge_old
          (st.untouched_sameFace _ hfk (hprev_ne_ck i hik hic).1)
          (st.untouched_sameFace _ hfk (hprev_ne_ck i hik hic).2)
          (st.untouched_mem _ hfk (hprev_ne_ck i hik hic).1)
      let mkRef (i : Fin cells.length) (hik : i.1 < k + 1) (hic : i.1 ≠ center) :
          CellRefinement Mk1.toNodeMap cells[i] :=
        if hlt : i.1 < k then liftRef i hlt hic
        else (show ck = cells[i] from by simp only [ck, Fin.getElem_fin]; congr 1; wr_omega) ▸ st.ref
      have hcast_faceA : ∀ {c₁ c₂ : Cell} (h : c₁ = c₂) (cr : CellRefinement Mk1.toNodeMap c₁),
          (h ▸ cr).faceA = cr.faceA := fun h _ => by cases h; rfl
      have hcast_faceB : ∀ {c₁ c₂ : Cell} (h : c₁ = c₂) (cr : CellRefinement Mk1.toNodeMap c₁),
          (h ▸ cr).faceB = cr.faceB := fun h _ => by cases h; rfl
      have hcast_chord : ∀ {c₁ c₂ : Cell} (h : c₁ = c₂) (cr : CellRefinement Mk1.toNodeMap c₁) (a b : ℕ),
          (h ▸ cr).chord a b = cr.chord a b := fun h _ _ _ => by cases h; rfl
      have hu_prev : ∀ u : Fin M₀.F,
          (∀ i : Fin cells.length, i.1 < k + 1 → i.1 ≠ center → ∀ hcf : cells[i].face < M₀.F, ¬ M₀.SameFace ⟨cells[i].face, hcf⟩ u) →
          (∀ i : Fin cells.length, i.1 < k → i.1 ≠ center → ∀ hcf : cells[i].face < M₀.F, ¬ M₀.SameFace ⟨cells[i].face, hcf⟩ u) ∧
          ¬ Mk.SameFace ⟨ck.face, hfk⟩ ⟨u.1, Nat.lt_of_lt_of_le u.2 inv.hF⟩ := by
        intro u hu
        have h1 : ∀ i : Fin cells.length, i.1 < k → i.1 ≠ center →
            ∀ hcf : cells[i].face < M₀.F, ¬ M₀.SameFace ⟨cells[i].face, hcf⟩ u :=
          fun i hik hic => hu i (by wr_omega) hic
        refine ⟨h1, ?_⟩
        rw [inv.untouched_sameFace ⟨ck.face, hfk0⟩ hk_unt u]
        exact hu ⟨k, hk⟩ (Nat.lt_succ_self k) hkc hfk0
      have htab_preserve : ∀ (i : Fin cells.length) (hik : i.1 < k) (hic : i.1 ≠ center) (a b : ℕ),
          diskRefineChord Mk1.toNodeMap cells (diskRefineBase M₀ cells center) i.1 a b =
          diskRefineChord Mk.toNodeMap cells (diskRefineBase M₀ cells center) i.1 a b := by
        intro i hik hic a b
        have hF_i : (diskRefineFold M₀ cells center (i.1 + 1)).F ≤ Mk.F :=
          diskRefineFold_F_mono M₀ cells center (by wr_omega)
        unfold diskRefineChord
        simp only [i.2, ↓reduceDIte]
        by_cases h2 : (cells[i.1]'i.2).ports.length = 2
        · simp only [h2, ↓reduceIte]
          have hstep_F : diskRefineBase M₀ cells center i.1 + 4 = (diskRefineFold M₀ cells center (i.1 + 1)).F := by
            unfold diskRefineBase
            change (diskRefineFold M₀ cells center i.1).F + 4 =
              (if hk' : i.1 < cells.length then if i.1 = center then _ else diskRefineCell (diskRefineFold M₀ cells center i.1) (cells[i.1]'hk') else _).F
            rw [dif_pos i.2, if_neg hic]
            unfold diskRefineCell
            have hfi : (cells[i.1]'i.2).face < (diskRefineFold M₀ cells center i.1).F :=
              Nat.lt_of_lt_of_le (hcells i hic).2.2.choose (diskRefineFold_F_le M₀ cells center i.1).1
            rw [dif_pos ⟨h2, hfi⟩]
          rw [nodeMapLabTable_getD_lift st.hF st.lab_old (by wr_omega)]
        · by_cases h3 : (cells[i.1]'i.2).ports.length = 3
          · simp only [h2, h3, ↓reduceIte]
            have hstep_F : diskRefineBase M₀ cells center i.1 + 12 = (diskRefineFold M₀ cells center (i.1 + 1)).F := by
              unfold diskRefineBase
              change (diskRefineFold M₀ cells center i.1).F + 12 =
                (if hk' : i.1 < cells.length then if i.1 = center then _ else diskRefineCell (diskRefineFold M₀ cells center i.1) (cells[i.1]'hk') else _).F
              rw [dif_pos i.2, if_neg hic]
              unfold diskRefineCell
              have hfi : (cells[i.1]'i.2).face < (diskRefineFold M₀ cells center i.1).F :=
                Nat.lt_of_lt_of_le (hcells i hic).2.2.choose (diskRefineFold_F_le M₀ cells center i.1).1
              rw [dif_neg (fun h => h2 h.1), dif_pos ⟨h3, hfi⟩]
            have hl2 : (nodeMapLabTable (diskRefineCell Mk ck).toNodeMap).getD (diskRefineBase M₀ cells center i.1 + 2) 0 =
                (nodeMapLabTable Mk.toNodeMap).getD (diskRefineBase M₀ cells center i.1 + 2) 0 :=
              nodeMapLabTable_getD_lift st.hF st.lab_old (by wr_omega)
            have hl6 : (nodeMapLabTable (diskRefineCell Mk ck).toNodeMap).getD (diskRefineBase M₀ cells center i.1 + 6) 0 =
                (nodeMapLabTable Mk.toNodeMap).getD (diskRefineBase M₀ cells center i.1 + 6) 0 :=
              nodeMapLabTable_getD_lift st.hF st.lab_old (by wr_omega)
            have hl10 : (nodeMapLabTable (diskRefineCell Mk ck).toNodeMap).getD (diskRefineBase M₀ cells center i.1 + 10) 0 =
                (nodeMapLabTable Mk.toNodeMap).getD (diskRefineBase M₀ cells center i.1 + 10) 0 :=
              nodeMapLabTable_getD_lift st.hF st.lab_old (by wr_omega)
            dsimp only [Mk1]
            rw [hl2, hl6, hl10]
            simp only [Nat.reduceEqDiff, ↓reduceIte]
          · simp only [h2, h3, ↓reduceIte]
      rw [hfold_eq]
      exact ⟨{
        hF := hF_le, valid := st.valid, euler := st.euler.trans inv.euler
        isNode_iff := fun v => (st.isNode_iff v).trans (inv.isNode_iff v)
        t0_old := fun z => by rw [← hcast z, st.t0_old, inv.t0_old]
        t2_old := fun z => by rw [← hcast z, st.t2_old, inv.t2_old]
        lab_old := fun z => by rw [← hcast z, st.lab_old, inv.lab_old]
        lab_pred := fun P hP => st.lab_pred P (inv.lab_pred P hP)
        sameEdge_old := fun u v => by rw [← hcast u, ← hcast v, st.sameEdge_old, inv.sameEdge_old]
        refs := mkRef
        ref_faceA_val := fun i hik hic => by
          dsimp only [mkRef]; split_ifs with hlt
          · exact inv.ref_faceA_val i hlt hic
          · rw [hcast_faceA, st.faceA_val]
            have hik_fin : i = ⟨k, hk⟩ := Fin.ext (show i.1 = k by wr_omega)
            subst hik_fin
            unfold diskRefineShrunk diskRefineBase
            simp only [hk, ↓reduceDIte, hkc, ↓reduceIte, ck, Mk]
        ref_chord_val := fun i hik hic a ha b hb hab => by
          dsimp only [mkRef]; split_ifs with hlt
          · exact (inv.ref_chord_val i hlt hic a ha b hb hab).trans (htab_preserve i hlt hic a b).symm
          · rw [hcast_chord]
            have hik_fin : i = ⟨k, hk⟩ := Fin.ext (show i.1 = k by wr_omega)
            subst hik_fin
            have hcv := st.chord_val a ha b hb hab
            rw [hcv]
            unfold diskRefineChord diskRefineBase
            simp only [hk, ↓reduceDIte, ck, Mk, Mk1]
        chord_not_sameEdge_old := fun i hik hic a ha b hb hab u => by
          dsimp only [mkRef]; split_ifs with hlt
          · rw [← hcast u]; exact (st.sameEdge_old _ _).not.mpr (inv.chord_not_sameEdge_old i hlt hic a ha b hb hab u)
          · have hik_eq : i.1 = k := by wr_omega
            have hck_eq : cells[i] = ck := by simp only [ck, Fin.getElem_fin, hik_eq]
            rw [hcast_chord, ← hcast u]
            exact st.chord_not_sameEdge_old a (hck_eq ▸ ha) b (hck_eq ▸ hb) hab ⟨u.1, Nat.lt_of_lt_of_le u.2 inv.hF⟩
        chords_disjoint := fun i j hik hic hjk hjc hij a ha b hb hab a' ha' b' hb' hab' => by
          dsimp only [mkRef]; split_ifs with hi hj hj
          · exact (st.sameEdge_old _ _).not.mpr (inv.chords_disjoint i j hi hic hj hjc hij a ha b hb hab a' ha' b' hb' hab')
          · have hjk_eq : j.1 = k := by wr_omega
            have hck_eq : cells[j] = ck := by simp only [ck, Fin.getElem_fin, hjk_eq]
            rw [hcast_chord]
            exact fun hse => st.chord_not_sameEdge_old a' (hck_eq ▸ ha') b' (hck_eq ▸ hb') hab'
              ((inv.refs i hi hic).chord a b) hse.symm
          · have hik_eq : i.1 = k := by wr_omega
            have hck_eq : cells[i] = ck := by simp only [ck, Fin.getElem_fin, hik_eq]
            rw [hcast_chord]
            exact st.chord_not_sameEdge_old a (hck_eq ▸ ha) b (hck_eq ▸ hb) hab ((inv.refs j hj hjc).chord a' b')
          · exact (hij (Fin.ext (by wr_omega))).elim
        faces_disjoint := fun i j hik hic hjk hjc hij => by
          dsimp only [mkRef]; split_ifs with hi hj hj
          · exact ⟨(st.untouched_sameFace _ hfk (hprev_ne_ck i hi hic).1 _).not.mpr (inv.faces_disjoint i j hi hic hj hjc hij).1,
              (st.untouched_sameFace _ hfk (hprev_ne_ck i hi hic).1 _).not.mpr (inv.faces_disjoint i j hi hic hj hjc hij).2.1,
              (st.untouched_sameFace _ hfk (hprev_ne_ck i hi hic).2 _).not.mpr (inv.faces_disjoint i j hi hic hj hjc hij).2.2.1,
              (st.untouched_sameFace _ hfk (hprev_ne_ck i hi hic).2 _).not.mpr (inv.faces_disjoint i j hi hic hj hjc hij).2.2.2⟩
          · rw [hcast_faceA, hcast_faceB]
            have hA := st.ref_ne_untouched (inv.refs i hi hic).faceA hfk (hprev_ne_ck i hi hic).1
            have hB := st.ref_ne_untouched (inv.refs i hi hic).faceB hfk (hprev_ne_ck i hi hic).2
            exact ⟨fun h => hA.1 h.symm, fun h => hA.2 h.symm, fun h => hB.1 h.symm, fun h => hB.2 h.symm⟩
          · rw [hcast_faceA, hcast_faceB]
            have hA := st.ref_ne_untouched (inv.refs j hj hjc).faceA hfk (hprev_ne_ck j hj hjc).1
            have hB := st.ref_ne_untouched (inv.refs j hj hjc).faceB hfk (hprev_ne_ck j hj hjc).2
            exact ⟨hA.1, hB.1, hA.2, hB.2⟩
          · exact (hij (Fin.ext (by wr_omega))).elim
        untouched_sameFace := fun u hu v => by
          obtain ⟨h1, h2'⟩ := hu_prev u hu
          rw [← hcast u, ← hcast v, st.untouched_sameFace _ hfk h2', inv.untouched_sameFace u h1 v]
        untouched_mem := fun u hu z hz => by
          obtain ⟨h1, h2'⟩ := hu_prev u hu
          rw [← hcast u] at hz
          obtain ⟨w₁, rfl, hw₁⟩ := st.untouched_mem _ hfk h2' z hz
          obtain ⟨w₀, rfl, hw₀⟩ := inv.untouched_mem u h1 w₁ hw₁
          exact ⟨w₀, hcast w₀, hw₀⟩
        untouched_appears := fun u hu ω hω => by
          obtain ⟨h1, h2'⟩ := hu_prev u hu
          rw [← hcast u]
          exact st.untouched_appears _ hfk h2' ω (inv.untouched_appears u h1 ω hω)
        untouched_faceLength := fun u hu => by
          obtain ⟨h1, h2'⟩ := hu_prev u hu
          rw [← hcast u, st.untouched_faceLength _ hfk h2', inv.untouched_faceLength u h1]
        refs_ne_untouched := fun i hik hic u hu => by
          obtain ⟨h1, h2'⟩ := hu_prev u hu
          dsimp only [mkRef]; split_ifs with hi
          · change ¬ Mk1.SameFace ⟨(inv.refs i hi hic).faceA.1, _⟩ _ ∧ ¬ Mk1.SameFace ⟨(inv.refs i hi hic).faceB.1, _⟩ _
            rw [← hcast u,
              st.untouched_sameFace _ hfk (hprev_ne_ck i hi hic).1,
              st.untouched_sameFace _ hfk (hprev_ne_ck i hi hic).2]
            exact inv.refs_ne_untouched i hi hic u h1
          · rw [hcast_faceA, hcast_faceB, ← hcast u]
            exact st.ref_ne_untouched _ hfk h2' }⟩

public section

/-- **Concrete `IsDiskMap` chord-refinement theorem:** given a cylindrical rendition `R` of `S`
whose map satisfies `IsDiskMap`'s face-length property (`faceLength = 2` for 2-terminal cells, `3`
for 3-terminal cells) and all flags labeled in `P`, `diskRefineFold` builds a concrete
`T : TracedMap S R` matching `diskRefineShrunk` and `diskRefineChord` verbatim. -/
theorem diskTracedMap {S : Society} {R : Rendition} (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (P : ℕ → Prop) (hLabP : ∀ z : Fin R.map.F, ∃ v, P v ∧ R.map.lab z = some v)
    (hFL : ∀ c ∈ R.cells, ∀ h : c.face < R.map.F,
      (c.ports.length = 2 → R.map.faceLength ⟨c.face, h⟩ = 2) ∧
      (c.ports.length = 3 → R.map.faceLength ⟨c.face, h⟩ = 3)) :
    let M₀ : BaseMap := ⟨R.map, fun _ => false⟩
    let M_fin : NodeMap := (diskRefineFold M₀ R.cells R.center R.cells.length).toNodeMap
    ∃ T : TracedMap S R,
      T.map = M_fin ∧
      T.map.F ≤ R.map.F + 12 * R.cells.length ∧
      (∀ z : Fin T.map.F, ∃ v, P v ∧ T.map.lab z = some v) ∧
      T.outerFlag.1 = R.outer ∧
      T.centerFlag.1 = (R.cells[R.center]'hCyl.1).face ∧
      (∀ i : Fin R.cells.length,
        (T.shrunkFace (fun _ => false) i).1 = diskRefineShrunk M₀ R.cells R.center i.1) ∧
      (∀ (i : Fin R.cells.length) (hi : i.1 ≠ R.center) (a b : ℕ),
        a ∈ R.cells[i].ports → b ∈ R.cells[i].ports → a ≠ b →
          ((T.cellData i hi).chord a b).1 =
            diskRefineChord T.map R.cells (diskRefineBase M₀ R.cells R.center) i.1 a b) := by
  intro M₀ M_fin
  have hM₀ : M₀.IsValid :=
    ⟨hR.map_valid, fun _ => ⟨rfl, rfl⟩, fun _ h => by simp [M₀] at h, fun _ _ h => by simp [M₀] at h⟩
  have hcells : ∀ i : Fin R.cells.length, i.1 ≠ R.center →
      R.cells[i].ports.Nodup ∧ R.cells[i].ports.length ≤ 3 ∧
      ∃ h : R.cells[i].face < M₀.F, M₀.AppearsAround ⟨R.cells[i].face, h⟩ R.cells[i].ports ∧
        (R.cells[i].ports.length = 2 → M₀.faceLength ⟨R.cells[i].face, h⟩ = 2) ∧
        (R.cells[i].ports.length = 3 → M₀.faceLength ⟨R.cells[i].face, h⟩ = 3) := by
    intro i hi
    obtain ⟨hnd, _, _, hf, happ⟩ := hR.cell_props (List.getElem_mem i.2)
    have hfl := hFL R.cells[i] (List.getElem_mem i.2) hf
    exact ⟨hnd, hCyl.2 i hi, hf, happ, hfl.1, hfl.2⟩
  have hdist : ∀ i j : Fin R.cells.length, i ≠ j →
      ∀ (hi : R.cells[i].face < M₀.F) (hj : R.cells[j].face < M₀.F),
        ¬ M₀.SameFace ⟨R.cells[i].face, hi⟩ ⟨R.cells[j].face, hj⟩ :=
    fun i j hij hi hj => hR.cells_face_disjoint hij hi hj
  obtain ⟨inv⟩ := diskRefineFold_spec hM₀ R.cells R.center hcells hdist R.cells.length le_rfl
  obtain ⟨ho_lt, ho_app⟩ := hR.outer_appears
  obtain ⟨_, _, _, hc_lt, hc_app⟩ := hR.cell_props (List.getElem_mem hCyl.1)
  have ho_unt : ∀ i : Fin R.cells.length, i.1 < R.cells.length → i.1 ≠ R.center →
      ∀ hcf : R.cells[i].face < M₀.F, ¬ M₀.SameFace ⟨R.cells[i].face, hcf⟩ ⟨R.outer, ho_lt⟩ :=
    fun i _ _ hcf => hR.cell_ne_outer (List.getElem_mem i.2) hcf ho_lt
  have hc_unt : ∀ i : Fin R.cells.length, i.1 < R.cells.length → i.1 ≠ R.center →
      ∀ hcf : R.cells[i].face < M₀.F, ¬ M₀.SameFace ⟨R.cells[i].face, hcf⟩ ⟨(R.cells[R.center]'hCyl.1).face, hc_lt⟩ :=
    fun i _ hi hcf => hR.cells_face_disjoint (show i ≠ ⟨R.center, hCyl.1⟩ from fun h => hi (congrArg Fin.val h)) hcf hc_lt
  let T : TracedMap S R := {
    map := M_fin
    valid := inv.valid.1
    sphere := inv.euler.trans hR.map_sphere
    hF := inv.hF
    lab_old := inv.lab_old
    isNode_iff := inv.isNode_iff
    outerFlag := ⟨R.outer, Nat.lt_of_lt_of_le ho_lt inv.hF⟩
    outer_appears := inv.untouched_appears ⟨R.outer, ho_lt⟩ ho_unt S.sites ho_app
    centerFlag := ⟨(R.cells[R.center]'hCyl.1).face, Nat.lt_of_lt_of_le hc_lt inv.hF⟩
    center_appears := fun _ =>
      inv.untouched_appears ⟨(R.cells[R.center]'hCyl.1).face, hc_lt⟩ hc_unt _ hc_app
    outer_ne_center := by
      rw [inv.untouched_sameFace ⟨R.outer, ho_lt⟩ ho_unt ⟨(R.cells[R.center]'hCyl.1).face, hc_lt⟩]
      exact fun h => hR.cell_ne_outer (List.getElem_mem hCyl.1) hc_lt ho_lt h.symm
    cellData := fun i hi => inv.refs i i.2 hi
    cell_ne_outer := fun i hi => inv.refs_ne_untouched i i.2 hi ⟨R.outer, ho_lt⟩ ho_unt
    cell_ne_center := fun i hi => inv.refs_ne_untouched i i.2 hi ⟨(R.cells[R.center]'hCyl.1).face, hc_lt⟩ hc_unt
    cells_face_disjoint := fun i j hi hj hij => inv.faces_disjoint i j i.2 hi j.2 hj hij
    chords_disjoint_cells := fun i j hi hj hij => inv.chords_disjoint i j i.2 hi j.2 hj hij }
  refine ⟨T, rfl, (diskRefineFold_F_le M₀ R.cells R.center R.cells.length).2,
    inv.lab_pred P hLabP, rfl, rfl, ?_, ?_⟩
  · intro i
    unfold TracedMap.shrunkFace
    by_cases hic : i.1 = R.center
    · simp only [hic, ↓reduceDIte]
      unfold diskRefineShrunk
      simp only [i.2, ↓reduceDIte, hic, ↓reduceIte, T, hCyl.1]
    · simp only [hic, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      exact inv.ref_faceA_val i i.2 hic
  · intro i hi a b ha hb hab
    exact inv.ref_chord_val i i.2 hi a ha b hb hab

end


end MinorDecomp
