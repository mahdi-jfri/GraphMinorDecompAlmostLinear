module

public import MinorDecomp.Nest.TracedMap
public import MinorDecomp.Wall.Lemma131MapTables
import Mathlib.Data.List.FinRange
import MinorDecomp.Wram.FastArithHook

/-!
# Pure Deterministic Non-Vortex Cell Refinement and Explicit `TracedMap`

This file provides the pure deterministic non-vortex cell refinement for Piece 2 of the word-RAM
program of Lemma 10.7 (`lem:band-step`), replacing the non-constructive choices
`exists_refine_ordinaryCells` (`TracedMap.lean`) and `exists_tracedMap`
(`TracedMap.lean`, `StripRect.lean`):

1. **Deterministic face-orbit corner scan (`facePeriodDet`, `scanFaceCornersDet`):**
   computes `M.faceLength f` by stepping `M.faceStep` until returning to `f`, and scans the
   orbit once to collect the first occurrence of each distinct terminal `p ∈ ports` in strictly
   increasing orbit order `0 ≤ k₀ < k₁ (< k₂) < M.faceLength f`.
2. **Deterministic single-cell and multi-cell refinement (`refineCellAtCorners`, `refineCellDet`,
   `refineCellsListDet`, `refineOrdCellsDet`):** applies `0` (`|ports| ≤ 1`), `1` (`|ports| = 2`),
   or `3` (`|ports| = 3`) `NodeMap.addEdge` calls per non-vortex cell, matching the word-RAM
   `pcAddEdge` sequence verbatim.
3. **Explicit `TracedMap` (`tracedMapDet`):** given any cylindrical rendition `R` of `S`,
   constructs an explicit `T : TracedMap S R` whose `T.map` equals
   `refineOrdCellsDet R.map R.cells R.center`.
-/

namespace MinorDecomp

/-! ## 1. Pure Deterministic Face-Orbit Corner Scan -/

@[expose] public section

/-- Compute the period `M.faceLength f` of `M.faceStep` starting at `f` using fuel `fuel`. -/
def facePeriodAux (M : Map) (f : Fin M.F) : ℕ → Fin M.F → ℕ → ℕ
  | 0, _, steps => steps
  | fuel + 1, cur, steps =>
    let nxt := M.faceStep cur
    if nxt = f then steps + 1 else facePeriodAux M f fuel nxt (steps + 1)

/-- Deterministic face length of `f` in `M`. -/
def facePeriodDet (M : Map) (f : Fin M.F) : ℕ :=
  facePeriodAux M f M.F f 0

/-- Walk `len` steps along `M.faceStep` from `f`, collecting `(pos, flag, port)` for the first
occurrence of each terminal in `ports`, in strictly increasing orbit order. -/
def scanFaceOrbitAux (M : NodeMap) (ports : List ℕ) :
    ℕ → Fin M.F → ℕ → List ℕ → List (ℕ × Fin M.F × ℕ) → List (ℕ × Fin M.F × ℕ)
  | 0, _, _, _, acc => acc.reverse
  | rem + 1, cur, k, seen, acc =>
    let nxt := M.faceStep cur
    match M.lab cur with
    | some p =>
      if p ∈ ports ∧ p ∉ seen then
        scanFaceOrbitAux M ports rem nxt (k + 1) (p :: seen) ((k, cur, p) :: acc)
      else
        scanFaceOrbitAux M ports rem nxt (k + 1) seen acc
    | none =>
      scanFaceOrbitAux M ports rem nxt (k + 1) seen acc

/-- Deterministic scan of the face orbit of `f` returning `(pos, flag, port)` triples in strictly
increasing position order `pos < facePeriodDet M.toMap f`. -/
def scanFaceCornersDet (M : NodeMap) (f : Fin M.F) (ports : List ℕ) : List (ℕ × Fin M.F × ℕ) :=
  scanFaceOrbitAux M ports (facePeriodDet M.toMap f) f 0 [] []

/-- Apply 0, 1, or 3 `NodeMap.addEdge` calls at the given corner flags `cs`. -/
def refineCellAtCorners (M : NodeMap) (cs : List (Fin M.F)) : NodeMap :=
  match cs with
  | [x₀, x₁] => M.addEdge x₀ x₁
  | [x₀, x₁, x₂] =>
    let M₁ := M.addEdge x₀ x₁
    let y₁ : Fin M₁.F := M.toMap.oldFlag x₁
    let y₂ : Fin M₁.F := M.toMap.oldFlag x₂
    let y₀ : Fin M₁.F := M.toMap.newFlag2
    let M₂ := M₁.addEdge y₁ y₂
    let z₂ : Fin M₂.F := M₁.toMap.oldFlag y₂
    let z₀ : Fin M₂.F := M₁.toMap.oldFlag y₀
    M₂.addEdge z₂ z₀
  | _ => M

/-- Pure deterministic single-cell refinement of an non-vortex cell `c` in `M`. -/
def refineCellDet (M : NodeMap) (c : Cell) : NodeMap :=
  if h : c.face < M.F ∧ (c.ports.length = 2 ∨ c.ports.length = 3) then
    let cs := (scanFaceCornersDet M ⟨c.face, h.1⟩ c.ports).map fun t => t.2.1
    refineCellAtCorners M cs
  else M

/-- Fold `refineCellDet` over a list `cs` of non-vortex cells. -/
def refineCellsListDet (M : NodeMap) : List Cell → NodeMap
  | [] => M
  | c :: rest => refineCellsListDet (refineCellDet M c) rest

/-- Pure deterministic refinement of all non-vortex cells `i ≠ center` of `cells`. -/
def refineOrdCellsDet (M : NodeMap) (cells : List Cell) (center : ℕ) : NodeMap :=
  let ordCells := ((List.finRange cells.length).filter fun i => decide (i.1 ≠ center)).map fun i => cells[i]
  refineCellsListDet M ordCells

end

/-! ## 2. Correctness of `facePeriodDet` and `scanFaceCornersDet` -/

public section

private lemma facePeriodAux_eq {M : Map} (f : Fin M.F) :
    ∀ (fuel steps : ℕ),
      steps < M.faceLength f →
      M.faceLength f ≤ steps + fuel →
      facePeriodAux M f fuel (M.faceStep^[steps] f) steps = M.faceLength f := by
  intro fuel
  induction fuel with
  | zero => intro steps hlt hle; wr_omega
  | succ fuel ih =>
    intro steps hlt hle
    unfold facePeriodAux
    have hnxt : M.faceStep (M.faceStep^[steps] f) = M.faceStep^[steps + 1] f :=
      (Function.iterate_succ_apply' M.faceStep steps f).symm
    rw [hnxt]
    by_cases heq : steps + 1 = M.faceLength f
    · rw [heq, M.faceStep_iterate_faceLength f, ite_eq_left rfl]
    · have hlt' : steps + 1 < M.faceLength f := by wr_omega
      have hne : M.faceStep^[steps + 1] f ≠ f := by
        intro h
        have hle_p : M.faceLength f ≤ steps + 1 :=
          Function.IsPeriodicPt.minimalPeriod_le (Nat.succ_pos steps) h
        wr_omega
      rw [ite_eq_right hne]
      exact ih (steps + 1) hlt' (by wr_omega)

/-- `facePeriodDet M f` equals `M.faceLength f` for every flag `f` of a closed map `M`. -/
theorem facePeriodDet_eq {M : Map} (hM : M.IsClosed) (f : Fin M.F) :
    facePeriodDet M f = M.faceLength f := by
  have hle : M.faceLength f ≤ M.F := by
    classical
    rw [← hM.card_faceOrbit_eq_faceLength f, Nat.card_eq_fintype_card]
    simpa [Fintype.card_fin] using Fintype.card_subtype_le (fun y : Fin M.F => M.SameFaceOrbit f y)
  exact facePeriodAux_eq f M.F 0 (hM.faceLength_pos f) (by wr_omega)

/-- Every label appearing anywhere in the face of `f` appears in the `f`-orbit
`{M.faceStep^[k] f | k < M.faceLength f}`. -/
lemma exists_orbit_lab_of_sameFace {M : NodeMap} (hM : M.IsValid) {f z : Fin M.F}
    (hsf : M.SameFace f z) :
    ∃ k < M.faceLength f, M.lab (M.faceStep^[k] f) = M.lab z := by
  have hC := hM.1
  rcases hC.sameFace_iff_orbits.mp hsf with horb | horb
  · obtain ⟨k, hk, hkeq⟩ := hC.exists_lt_faceLength_of_sameFaceOrbit horb
    exact ⟨k, hk, congrArg M.lab hkeq⟩
  · have horb' : M.SameFaceOrbit f (M.t0 z) := hC.sameFaceOrbit_t0_iff.mp horb
    obtain ⟨k, hk, hkeq⟩ := hC.exists_lt_faceLength_of_sameFaceOrbit horb'
    have hL := hC.faceLength_pos f
    refine ⟨(k + 1) % M.faceLength f, Nat.mod_lt _ hL, ?_⟩
    have hmod : M.toMap.faceStep^[(k + 1) % M.faceLength f] f = M.toMap.faceStep^[k + 1] f :=
      M.toMap.faceStep_iterate_mod_faceLength f (k + 1)
    change M.lab (M.toMap.faceStep^[(k + 1) % M.faceLength f] f) = M.lab z
    rw [hmod, Function.iterate_succ_apply', hkeq]
    show M.lab (M.t1 (M.t0 (M.t0 z))) = M.lab z
    rw [hC.t0_t0]
    exact (hM.lab_eq_of_sameVertex (M.toMap.sameVertex_t1 z)).symm

private lemma scanFaceOrbitAux_inv (M : NodeMap) (f : Fin M.F) (ports : List ℕ) :
    ∀ (rem k : ℕ) (seen : List ℕ) (acc : List (ℕ × Fin M.F × ℕ)),
      seen.Nodup →
      (∀ p ∈ seen, p ∈ ports) →
      (∀ t ∈ acc, t.1 < k ∧ t.2.1 = M.faceStep^[t.1] f ∧ M.lab t.2.1 = some t.2.2 ∧ t.2.2 ∈ seen) →
      (acc.map fun t => t.2.2) = seen →
      (acc.map fun t => t.1).Pairwise (· > ·) →
      let res := scanFaceOrbitAux M ports rem (M.faceStep^[k] f) k seen acc
      (∀ t ∈ res, t.1 < k + rem ∧ t.2.1 = M.faceStep^[t.1] f ∧ M.lab t.2.1 = some t.2.2 ∧ t.2.2 ∈ ports) ∧
      (res.map fun t => t.2.2).Nodup ∧
      (res.map fun t => t.1).Pairwise (· < ·) ∧
      ∀ p ∈ ports, (p ∈ seen ∨ ∃ j, k ≤ j ∧ j < k + rem ∧ M.lab (M.faceStep^[j] f) = some p) →
        p ∈ res.map fun t => t.2.2 := by
  intro rem
  induction rem with
  | zero =>
    intro k seen acc hnd hsub hacc hmap hpw
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      rw [scanFaceOrbitAux, List.mem_reverse] at ht
      obtain ⟨h1, h2, h3, h4⟩ := hacc t ht
      exact ⟨by wr_omega, h2, h3, hsub _ h4⟩
    · simp only [scanFaceOrbitAux, List.map_reverse, hmap]
      exact List.nodup_reverse.mpr hnd
    · simp only [scanFaceOrbitAux, List.map_reverse]
      exact List.pairwise_reverse.mpr hpw
    · intro p _ hp
      rcases hp with hseen | ⟨j, hkj, hjlt, _⟩
      · simp only [scanFaceOrbitAux, List.map_reverse, List.mem_reverse, hmap]; exact hseen
      · wr_omega
  | succ rem ih =>
    intro k seen acc hnd hsub hacc hmap hpw
    have hstep : M.faceStep (M.faceStep^[k] f) = M.faceStep^[k + 1] f :=
      (Function.iterate_succ_apply' M.faceStep k f).symm
    dsimp only [scanFaceOrbitAux]
    rw [hstep]
    cases hlab : M.lab (M.faceStep^[k] f) with
    | none =>
      have hrec := ih (k + 1) seen acc hnd hsub
        (fun t ht => let ⟨h1, h2, h3, h4⟩ := hacc t ht; ⟨by wr_omega, h2, h3, h4⟩) hmap hpw
      refine ⟨fun t ht => let ⟨h1, h2, h3, h4⟩ := hrec.1 t ht; ⟨by wr_omega, h2, h3, h4⟩,
        hrec.2.1, hrec.2.2.1, fun p hp hpre => hrec.2.2.2 p hp ?_⟩
      rcases hpre with hs | ⟨j, hkj, hjlt, hjlab⟩
      · exact Or.inl hs
      · by_cases hjk : j = k
        · subst hjk; rw [hlab] at hjlab; cases hjlab
        · exact Or.inr ⟨j, by wr_omega, by wr_omega, hjlab⟩
    | some q =>
      dsimp only
      by_cases hcond : q ∈ ports ∧ q ∉ seen
      · rw [ite_eq_left hcond]
        have hnd' : (q :: seen).Nodup := List.nodup_cons.mpr ⟨hcond.2, hnd⟩
        have hsub' : ∀ p ∈ q :: seen, p ∈ ports := fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hcond.1
          · exact hsub p hp'
        have hacc' : ∀ t ∈ (k, M.faceStep^[k] f, q) :: acc,
            t.1 < k + 1 ∧ t.2.1 = M.faceStep^[t.1] f ∧ M.lab t.2.1 = some t.2.2 ∧ t.2.2 ∈ q :: seen := by
          intro t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact ⟨Nat.lt_succ_self k, rfl, hlab, List.mem_cons_self ..⟩
          · obtain ⟨h1, h2, h3, h4⟩ := hacc t ht'
            exact ⟨by wr_omega, h2, h3, List.mem_cons_of_mem _ h4⟩
        have hmap' : (((k, M.faceStep^[k] f, q) :: acc).map fun t => t.2.2) = q :: seen := by
          simp [hmap]
        have hpw' : (((k, M.faceStep^[k] f, q) :: acc).map fun t => t.1).Pairwise (· > ·) := by
          simp only [List.map_cons, List.pairwise_cons]
          refine ⟨fun a ha => ?_, hpw⟩
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
          exact (hacc t ht).1
        have hrec := ih (k + 1) (q :: seen) ((k, M.faceStep^[k] f, q) :: acc) hnd' hsub' hacc' hmap' hpw'
        refine ⟨fun t ht => let ⟨h1, h2, h3, h4⟩ := hrec.1 t ht; ⟨by wr_omega, h2, h3, h4⟩,
          hrec.2.1, hrec.2.2.1, fun p hp hpre => hrec.2.2.2 p hp ?_⟩
        rcases hpre with hs | ⟨j, hkj, hjlt, hjlab⟩
        · exact Or.inl (List.mem_cons_of_mem _ hs)
        · by_cases hjk : j = k
          · subst hjk; rw [hlab] at hjlab; cases hjlab; exact Or.inl (List.mem_cons_self ..)
          · exact Or.inr ⟨j, by wr_omega, by wr_omega, hjlab⟩
      · rw [ite_eq_right hcond]
        have hrec := ih (k + 1) seen acc hnd hsub
          (fun t ht => let ⟨h1, h2, h3, h4⟩ := hacc t ht; ⟨by wr_omega, h2, h3, h4⟩) hmap hpw
        refine ⟨fun t ht => let ⟨h1, h2, h3, h4⟩ := hrec.1 t ht; ⟨by wr_omega, h2, h3, h4⟩,
          hrec.2.1, hrec.2.2.1, fun p hp hpre => hrec.2.2.2 p hp ?_⟩
        rcases hpre with hs | ⟨j, hkj, hjlt, hjlab⟩
        · exact Or.inl hs
        · by_cases hjk : j = k
          · subst hjk; rw [hlab] at hjlab; cases hjlab
            have hq_seen : q ∈ seen := by
              by_contra hns; exact hcond ⟨hp, hns⟩
            exact Or.inl hq_seen
          · exact Or.inr ⟨j, by wr_omega, by wr_omega, hjlab⟩

/-- **Specification of `scanFaceCornersDet`:** whenever `ports.Nodup` and `M.AppearsAround f ports`,
`scanFaceCornersDet M f ports` returns `ports.length` triples `(k, flag, port)` with strictly
increasing positions `k < M.faceLength f`, `flag = M.faceStep^[k] f`, `M.lab flag = some port`,
and terminal labels forming a `Nodup` permutation of `ports`. -/
theorem scanFaceCornersDet_spec {M : NodeMap} (hM : M.IsValid) {f : Fin M.F} {ports : List ℕ}
    (hnd : ports.Nodup) (happ : M.AppearsAround f ports) :
    let res := scanFaceCornersDet M f ports
    res.length = ports.length ∧
    (∀ t ∈ res, t.1 < M.faceLength f ∧ t.2.1 = M.faceStep^[t.1] f ∧
      M.lab t.2.1 = some t.2.2 ∧ t.2.2 ∈ ports) ∧
    (res.map fun t => t.2.2).Nodup ∧
    (∀ p, p ∈ res.map (fun t => t.2.2) ↔ p ∈ ports) ∧
    (res.map fun t => t.1).Pairwise (· < ·) := by
  intro res
  have hper : facePeriodDet M.toMap f = M.faceLength f := facePeriodDet_eq hM.1 f
  have hinv := scanFaceOrbitAux_inv M f ports (M.faceLength f) 0 [] []
    List.nodup_nil (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil) rfl List.Pairwise.nil
  have hres_eq : res = scanFaceOrbitAux M ports (M.faceLength f) (M.faceStep^[0] f) 0 [] [] := by
    simp [res, scanFaceCornersDet, hper]
  rw [hres_eq]
  have hmem_iff : ∀ p, p ∈ (scanFaceOrbitAux M ports (M.faceLength f) (M.faceStep^[0] f) 0 [] []).map (fun t => t.2.2) ↔
      p ∈ ports := by
    intro p
    constructor
    · intro hp
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
      exact (hinv.1 t ht).2.2.2
    · intro hp
      obtain ⟨x, hfx, pos, _, _, hlab⟩ := happ
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
      have hsf_p : M.SameFace f (M.faceStep^[pos ⟨idx, hidx⟩] x) :=
        hfx.trans (M.toMap.sameFace_faceStep_iterate x _)
      obtain ⟨k, hk, hklab⟩ := exists_orbit_lab_of_sameFace hM hsf_p
      have hlabp : M.lab (M.faceStep^[k] f) = some ports[idx] := hklab.trans (hlab ⟨idx, hidx⟩)
      exact hinv.2.2.2 ports[idx] (List.getElem_mem hidx) (Or.inr ⟨k, Nat.zero_le k, by wr_omega, hlabp⟩)
  have hlen : (scanFaceOrbitAux M ports (M.faceLength f) (M.faceStep^[0] f) 0 [] []).length = ports.length := by
    have hperm : ((scanFaceOrbitAux M ports (M.faceLength f) (M.faceStep^[0] f) 0 [] []).map (fun t => t.2.2)).Perm ports :=
      (List.perm_ext_iff_of_nodup hinv.2.1 hnd).mpr hmem_iff
    have := hperm.length_eq
    simpa using this
  refine ⟨hlen, fun t ht => ?_, hinv.2.1, hmem_iff, hinv.2.2.1⟩
  obtain ⟨h1, h2, h3, h4⟩ := hinv.1 t ht
  exact ⟨by wr_omega, h2, h3, h4⟩

end

/-! ## 3. Deterministic Single-Cell, Multi-Cell, and `TracedMap` Correctness -/

public section

private lemma nodeMap_addEdge_lab_old (M : NodeMap) (x y z : Fin M.F) :
    (M.addEdge x y).lab (M.toMap.oldFlag z) = M.lab z := by
  simp [Map.oldFlag, z.2]

private lemma nodeMap_addEdge_lab_new2 (M : NodeMap) (x y : Fin M.F) :
    (M.addEdge x y).lab M.toMap.newFlag2 = M.lab x := by
  simp [Map.newFlag2]

private lemma nodeMap_addEdge_lab_new3 (M : NodeMap) (x y : Fin M.F) :
    (M.addEdge x y).lab M.toMap.newFlag3 = M.lab y := by
  simp [Map.newFlag3]

set_option maxHeartbeats 800000 in
/-- **Deterministic single-cell refinement theorem:** `refineCellDet M c` produces a valid
`NodeMap` preserving `eulerChar`, `IsOrientable`, `IsNode`, old flags/labels/edges/vertices, and
all untouched faces, together with an explicit `CellRefinement (refineCellDet M c) c`. -/
theorem refineCellDet_closed {M : NodeMap} (hM : M.IsValid) {c : Cell}
    (hnd : c.ports.Nodup) (hle : c.ports.length ≤ 3)
    (hf : c.face < M.F) (happ : M.AppearsAround ⟨c.face, hf⟩ c.ports) :
    let M' := refineCellDet M c
    ∃ (hF : M.F ≤ M'.F) (ref : CellRefinement M' c),
      M'.IsValid ∧ M'.eulerChar = M.eulerChar ∧ (M'.IsOrientable ↔ M.IsOrientable) ∧
      (∀ v, M'.IsNode v ↔ M.IsNode v) ∧
      (∀ z : Fin M.F, M'.t0 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ = ⟨(M.t0 z).1, Nat.lt_of_lt_of_le (M.t0 z).2 hF⟩) ∧
      (∀ z : Fin M.F, M'.t2 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ = ⟨(M.t2 z).1, Nat.lt_of_lt_of_le (M.t2 z).2 hF⟩) ∧
      (∀ z : Fin M.F, M'.lab ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ = M.lab z) ∧
      (∀ u v : Fin M.F, M'.SameEdge ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 hF⟩ ↔ M.SameEdge u v) ∧
      (∀ u v : Fin M.F, M'.SameVertex ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 hF⟩ ↔ M.SameVertex u v) ∧
      (∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b → ∀ u : Fin M.F,
        ¬ M'.SameEdge (ref.chord a b) ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩) ∧
      (∀ u : Fin M.F, ¬ M.SameFace ⟨c.face, hf⟩ u →
        (∀ v : Fin M.F, M'.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 hF⟩ ↔ M.SameFace u v) ∧
        M'.faceStep ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ = ⟨(M.faceStep u).1, Nat.lt_of_lt_of_le (M.faceStep u).2 hF⟩ ∧
        (∀ z : Fin M'.F, M'.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ z →
          ∃ w : Fin M.F, z = ⟨w.1, Nat.lt_of_lt_of_le w.2 hF⟩ ∧ M.SameFace u w) ∧
        (∀ ω, M.AppearsAround u ω → M'.AppearsAround ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ω) ∧
        ¬ M'.SameFace ref.faceA ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ∧
        ¬ M'.SameFace ref.faceB ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩) ∧
      ((c.ports.length = 2 → ref.faceA.1 = M.F ∧ ref.faceB.1 = M.F + 2) ∧
       (c.ports.length = 3 → ref.faceA.1 = M.F + 2) ∧
       (c.ports.length ≠ 2 → c.ports.length ≠ 3 → ref.faceA.1 = c.face) ∧
       (∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b →
         (ref.chord a b).1 = diskRefineChord M' [c] (fun _ => M.F) 0 a b)) := by
  have hC := hM.1
  let f : Fin M.F := ⟨c.face, hf⟩
  let BM : BaseMap := ⟨M, fun _ => false⟩
  have hBM : BM.IsValid := ⟨hM, fun _ => ⟨rfl, rfl⟩,
    fun _ h => Bool.noConfusion h, fun _ _ h => Bool.noConfusion h⟩
  by_cases h23 : c.ports.length = 2 ∨ c.ports.length = 3
  · have hscan := scanFaceCornersDet_spec hM hnd happ
    rcases h23 with h2 | h3
    · -- 2-terminal cell: 1 `addEdge` call.
      have hres_len : (scanFaceCornersDet M f c.ports).length = 2 := hscan.1.trans h2
      rcases hres_eq : scanFaceCornersDet M f c.ports with _ | ⟨t0, _ | ⟨t1, _ | _⟩⟩
      · simp [hres_eq] at hres_len
      · simp [hres_eq] at hres_len
      · have hdef : refineCellDet M c = M.addEdge t0.2.1 t1.2.1 := by
          unfold refineCellDet
          rw [dite_eq_left ⟨hf, Or.inl h2⟩]
          change refineCellAtCorners M ((scanFaceCornersDet M f c.ports).map fun t => t.2.1) = _
          rw [hres_eq]; rfl
        have ht0 := hscan.2.1 t0 (hres_eq ▸ List.mem_cons_self ..)
        have ht1 := hscan.2.1 t1 (hres_eq ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hp01 : t0.1 < t1.1 := by
          have hpw := hscan.2.2.2.2; rw [hres_eq] at hpw; simpa using hpw
        have huv : t0.2.2 ≠ t1.2.2 := by
          have hnd' := hscan.2.2.1; rw [hres_eq] at hnd'; simpa using hnd'
        have hmem2 : ∀ p ∈ c.ports, p = t0.2.2 ∨ p = t1.2.2 := fun p hp => by
          have := (hscan.2.2.2.1 p).mpr hp; rw [hres_eq] at this; simpa using this
        let x₀ := t0.2.1
        let x₁ := t1.2.1
        have hx₀ : x₀ = M.faceStep^[t0.1] f := ht0.2.1
        have hx₁ : x₁ = M.faceStep^[t1.1] f := ht1.2.1
        have hlab₀ : M.lab x₀ = some t0.2.2 := ht0.2.2.1
        have hlab₁ : M.lab x₁ = some t1.2.2 := ht1.2.2.1
        have hfx₀ : M.SameFace f x₀ := by rw [hx₀]; exact M.toMap.sameFace_faceStep_iterate f t0.1
        have hx₀x₁ : M.SameFaceOrbit x₀ x₁ :=
          ⟨t1.1 - t0.1, by rw [hx₀, hx₁, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hp01)]⟩
        have hne₀₁ : x₀ ≠ x₁ := fun h => huv (Option.some.inj (hlab₀.symm.trans (h ▸ hlab₁)))
        let BM₁ := BM.addEdge x₀ x₁
        have hBM₁ : BM₁.IsValid := BaseMap.addEdge_isValid hBM hx₀x₁ hne₀₁
        let M₁ := BM₁.toNodeMap
        have hM₁_def : M₁ = M.addEdge x₀ x₁ := rfl
        have hV₁ : M₁.IsValid := hBM₁.1
        obtain ⟨hsf0, hsf2, hne02⟩ := map_addEdge_new_faces' hC hx₀x₁ hne₀₁
        have hlab0 : M₁.lab M.toMap.newFlag0 = some t0.2.2 := by simp [M₁, BM₁, BM, Map.newFlag0, hlab₀]
        have hlab1 : M₁.lab M.toMap.newFlag1 = some t1.2.2 := by simp [M₁, BM₁, BM, Map.newFlag1, hlab₁]
        have hlab2 : M₁.lab M.toMap.newFlag2 = some t0.2.2 := by simp [M₁, BM₁, BM, Map.newFlag2, hlab₀]
        have hlab3 : M₁.lab M.toMap.newFlag3 = some t1.2.2 := by simp [M₁, BM₁, BM, Map.newFlag3, hlab₁]
        let ch : ℕ → ℕ → Fin M₁.F := fun a _ => if a = t0.2.2 then M.toMap.newFlag0 else M.toMap.newFlag1
        let ref : CellRefinement M₁ c := {
          faceA := M.toMap.newFlag0, faceB := M.toMap.newFlag2, chord := ch
          faceB_eq_of_ne_two := fun h => (h h2).elim
          faceA_ne_faceB_of_two := fun _ => hne02
          port_in_faceA := fun p hp => by
            rcases hmem2 p hp with rfl | rfl
            · exact ⟨M.toMap.newFlag0, M₁.toMap.sameFace_refl _, hlab0⟩
            · exact ⟨M.toMap.newFlag1, (show M₁.t0 M.toMap.newFlag0 = M.toMap.newFlag1 from M.toMap.extT0_new0) ▸
                (M₁.toMap.sameFace_t0 _).symm, hlab1⟩
          port_in_faceB := fun p hp => by
            rcases hmem2 p hp with rfl | rfl
            · exact ⟨M.toMap.newFlag2, M₁.toMap.sameFace_refl _, hlab2⟩
            · exact ⟨M.toMap.newFlag3, (show M₁.t0 M.toMap.newFlag2 = M.toMap.newFlag3 from M.toMap.extT0_new2) ▸
                (M₁.toMap.sameFace_t0 _).symm, hlab3⟩
          chord_lab := fun a ha b hb hab => by
            rcases hmem2 a ha with rfl | rfl <;> rcases hmem2 b hb with rfl | rfl
            · exact (hab rfl).elim
            · simp [ch, hlab0, show M₁.t0 M.toMap.newFlag0 = M.toMap.newFlag1 from M.toMap.extT0_new0, hlab1]
            · simp [ch, huv.symm, hlab1, show M₁.t0 M.toMap.newFlag1 = M.toMap.newFlag0 from M.toMap.extT0_new1, hlab0]
            · exact (hab rfl).elim
          chord_t0 := fun a ha b hb hab => by
            rcases hmem2 a ha with rfl | rfl <;> rcases hmem2 b hb with rfl | rfl
            · exact (hab rfl).elim
            · simp [ch, huv.symm]; exact M.toMap.extT0_new0
            · simp [ch, huv.symm]; exact M.toMap.extT0_new1
            · exact (hab rfl).elim
          chord_sameFace_faceA := fun a ha b hb hab => by
            rcases hmem2 a ha with rfl | rfl <;> rcases hmem2 b hb with rfl | rfl
            · exact (hab rfl).elim
            · simp [ch]; exact M₁.toMap.sameFace_refl _
            · simp [ch, huv.symm]
              exact (show M₁.t0 M.toMap.newFlag0 = M.toMap.newFlag1 from M.toMap.extT0_new0) ▸
                (M₁.toMap.sameFace_t0 _).symm
            · exact (hab rfl).elim
          chord_t2_faceB_of_two := fun _ a ha b hb hab => by
            rcases hmem2 a ha with rfl | rfl <;> rcases hmem2 b hb with rfl | rfl
            · exact (hab rfl).elim
            · simp [ch]; rw [show M₁.t2 M.toMap.newFlag0 = M.toMap.newFlag2 from M.toMap.extT2_new0]
              exact M₁.toMap.sameFace_refl _
            · simp [ch, huv.symm]; rw [show M₁.t2 M.toMap.newFlag1 = M.toMap.newFlag3 from M.toMap.extT2_new1]
              exact (show M₁.t0 M.toMap.newFlag2 = M.toMap.newFlag3 from M.toMap.extT0_new2) ▸
                (M₁.toMap.sameFace_t0 _).symm
            · exact (hab rfl).elim
          chord_sameEdge_iff := fun a ha b hb hab a' ha' b' hb' hab' => by
            rcases hmem2 a ha with rfl | rfl <;> rcases hmem2 b hb with rfl | rfl <;>
              rcases hmem2 a' ha' with rfl | rfl <;> rcases hmem2 b' hb' with rfl | rfl
            all_goals try exact (hab rfl).elim
            all_goals try exact (hab' rfl).elim
            · simp [ch, M₁.toMap.sameEdge_refl]
            · simp [ch, huv.symm, show M.toMap.newFlag1 = M₁.t0 M.toMap.newFlag0 from M.toMap.extT0_new0.symm,
                M₁.toMap.sameEdge_t0]
            · simp only [ch, huv.symm, ↓reduceIte, true_and, or_true, iff_true]
              rw [show M.toMap.newFlag1 = M₁.t0 M.toMap.newFlag0 from M.toMap.extT0_new0.symm]
              exact (M₁.toMap.sameEdge_t0 _).symm
            · simp [ch, huv.symm, M₁.toMap.sameEdge_refl]
          tri_boundary := fun h => by wr_omega
          tri_t2_ne := fun h => by wr_omega }
        dsimp only
        rw [hdef, ← hM₁_def]
        refine ⟨by dsimp [M₁, BM₁, BM, BaseMap.addEdge, Map.addEdge]; wr_omega, ref,
          hV₁, Map.eulerChar_addEdge hC hx₀x₁ hne₀₁,
          Map.isOrientable_addEdge_iff hC hx₀x₁ hne₀₁,
          BaseMap.addEdge_isNode_iff BM x₀ x₁,
          fun z => M.toMap.extT0_old z, fun z => M.toMap.extT2_old z,
          fun z => by simp [M₁, BM₁, BM, z.2],
          fun u v => map_addEdge_sameEdge_old_iff' x₀ x₁ u v,
          fun _ _ => Map.sameVertex_addEdge_old_iff hC hx₀x₁ hne₀₁,
          fun a _ b _ _ u => map_addEdge_not_sameEdge_new_old' x₀ x₁
            (by dsimp [ref, ch]; split_ifs <;> simp [Map.newFlag0, Map.newFlag1]) u,
          fun u hu => ⟨fun v => Map.addEdge_sameFace_untouched_iff hC hx₀x₁ hne₀₁ (fun h => hu (hfx₀.trans h)) v,
            Map.addEdge_faceStep_untouched hC hx₀x₁ (fun h => hu (hfx₀.trans h)),
            fun z hz => map_addEdge_sameFace_untouched_mem' hC hx₀x₁ hne₀₁ (fun h => hu (hfx₀.trans h)) hz,
            fun ω hω => BaseMap.addEdge_appearsAround_untouched (M := BM) hC hx₀x₁ (fun h => hu (hfx₀.trans h)) hω,
            (map_addEdge_not_sameFace_new_untouched' hC hx₀x₁ hne₀₁ (fun h => hu (hfx₀.trans h))).1,
            (map_addEdge_not_sameFace_new_untouched' hC hx₀x₁ hne₀₁ (fun h => hu (hfx₀.trans h))).2⟩,
          ⟨fun _ => ⟨rfl, rfl⟩, fun h => by wr_omega, fun h _ => (h h2).elim, fun a _ b _ _ => by
            have htab0 : (nodeMapLabTable M₁).getD M.F 0 = t0.2.2 := by
              have h := nodeMapLabTable_getD M₁ M.toMap.newFlag0
              rw [hlab0] at h; exact h
            simp only [diskRefineChord, List.length_singleton, Nat.zero_lt_one, ↓reduceDIte,
              List.getElem_cons_zero, h2, ↓reduceIte, htab0, ref, ch]
            by_cases ha0 : a = t0.2.2
            · subst ha0; simp [Map.newFlag0]
            · simp [ha0, Ne.symm ha0, Map.newFlag1]⟩⟩
      · simp [hres_eq] at hres_len
    · -- 3-terminal cell: 3 sequential `addEdge` calls.
      have hres_len : (scanFaceCornersDet M f c.ports).length = 3 := hscan.1.trans h3
      rcases hres_eq : scanFaceCornersDet M f c.ports with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | _⟩⟩⟩
      · simp [hres_eq] at hres_len
      · simp [hres_eq] at hres_len
      · simp [hres_eq] at hres_len
      · have ht0 := hscan.2.1 t0 (hres_eq ▸ List.mem_cons_self ..)
        have ht1 := hscan.2.1 t1 (hres_eq ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have ht2 := hscan.2.1 t2 (hres_eq ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        have hp01 : t0.1 < t1.1 := by have h := hscan.2.2.2.2; rw [hres_eq] at h; simp at h; exact h.1.1
        have hp12 : t1.1 < t2.1 := by have h := hscan.2.2.2.2; rw [hres_eq] at h; simp at h; exact h.2
        have hp2L : t2.1 < M.faceLength f := ht2.1
        have hnd3 : t0.2.2 ≠ t1.2.2 ∧ t0.2.2 ≠ t2.2.2 ∧ t1.2.2 ≠ t2.2.2 := by
          have h := hscan.2.2.1; rw [hres_eq] at h; simp at h; exact ⟨h.1.1, h.1.2, h.2⟩
        rcases hnd3 with ⟨huv, huw, hvw⟩
        have hmem3 : ∀ p ∈ c.ports, p = t0.2.2 ∨ p = t1.2.2 ∨ p = t2.2.2 := fun p hp => by
          have := (hscan.2.2.2.1 p).mpr hp; rw [hres_eq] at this; simpa using this
        let x₀ := t0.2.1; let x₁ := t1.2.1; let x₂ := t2.2.1
        let u := t0.2.2; let v := t1.2.2; let w := t2.2.2
        have hx₀ : x₀ = M.faceStep^[t0.1] f := ht0.2.1
        have hx₁ : x₁ = M.faceStep^[t1.1] f := ht1.2.1
        have hx₂ : x₂ = M.faceStep^[t2.1] f := ht2.2.1
        have hlab₀ : M.lab x₀ = some u := ht0.2.2.1
        have hlab₁ : M.lab x₁ = some v := ht1.2.2.1
        have hlab₂ : M.lab x₂ = some w := ht2.2.2.1
        have hfx₀ : M.SameFace f x₀ := by rw [hx₀]; exact M.toMap.sameFace_faceStep_iterate f t0.1
        have hL₀ : M.faceLength x₀ = M.faceLength f := hC.faceLength_eq_of_sameFace hfx₀
        let k₁ := t1.1 - t0.1
        let k₂ := t2.1 - t1.1
        let k₃ := M.faceLength x₀ - (t2.1 - t0.1)
        have hk₁_lt : k₁ < M.faceLength x₀ := by dsimp only [k₁]; wr_omega
        have hk₁_eq : M.faceStep^[k₁] x₀ = x₁ := by
          dsimp only [k₁]; rw [hx₀, hx₁, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hp01)]
        have hk₁₂_eq : M.faceStep^[k₁ + k₂] x₀ = x₂ := by
          dsimp only [k₁, k₂]; rw [hx₀, hx₂, ← Function.iterate_add_apply]; congr 1; wr_omega
        have hx₀x₁ : M.SameFaceOrbit x₀ x₁ := ⟨k₁, hk₁_eq⟩
        have hne₀₁ : x₀ ≠ x₁ := fun h => huv (Option.some.inj (hlab₀.symm.trans (h ▸ hlab₁)))
        let BM₁ := BM.addEdge x₀ x₁
        have hBM₁ : BM₁.IsValid := BaseMap.addEdge_isValid hBM hx₀x₁ hne₀₁
        let M₁ := BM₁.toNodeMap
        have hC₁ : M₁.IsClosed := hBM₁.1.1
        obtain ⟨hsf1_n0, hsf1_n2, hne1_02⟩ := map_addEdge_new_faces' hC hx₀x₁ hne₀₁
        let y₁ : Fin M₁.F := M.toMap.oldFlag x₁
        let y₂ : Fin M₁.F := M.toMap.oldFlag x₂
        let y₀ : Fin M₁.F := M.toMap.newFlag2
        have hright1 := Map.addEdge_faceStep_right hC hx₀x₁ hne₀₁ hk₁_lt hk₁_eq
        have hfl1 : M₁.faceLength y₁ = M.faceLength x₀ - k₁ + 1 :=
          (Map.faceLength_addEdge hC hx₀x₁ hne₀₁ hk₁_lt hk₁_eq).2
        have hy₁_to_y₂ : M₁.faceStep^[k₂] y₁ = y₂ := by
          have h := hright1.1 k₂ (by dsimp only [k₁, k₂]; wr_omega); simpa only [M₁, BM₁, BM, y₁, y₂, hk₁₂_eq] using h
        have hy₁_to_y₀ : M₁.faceStep^[k₂ + k₃] y₁ = y₀ := by
          have heq : k₂ + k₃ = M.faceLength x₀ - k₁ := by dsimp only [k₁, k₂, k₃]; wr_omega
          rw [heq]; exact hright1.2
        have hlab1_y₁ : M₁.lab y₁ = some v := (nodeMap_addEdge_lab_old M x₀ x₁ x₁).trans hlab₁
        have hlab1_y₂ : M₁.lab y₂ = some w := (nodeMap_addEdge_lab_old M x₀ x₁ x₂).trans hlab₂
        have hlab1_y₀ : M₁.lab y₀ = some u := (nodeMap_addEdge_lab_new2 M x₀ x₁).trans hlab₀
        have hy₁y₂ : M₁.SameFaceOrbit y₁ y₂ := ⟨k₂, hy₁_to_y₂⟩
        have hne1_y₁y₂ : y₁ ≠ y₂ := fun h => hvw (Option.some.inj (hlab1_y₁.symm.trans (h ▸ hlab1_y₂)))
        have hk₂_lt1 : k₂ < M₁.faceLength y₁ := by rw [hfl1]; dsimp only [k₁, k₂]; wr_omega
        let BM₂ := BM₁.addEdge y₁ y₂
        have hBM₂ : BM₂.IsValid := BaseMap.addEdge_isValid hBM₁ hy₁y₂ hne1_y₁y₂
        let M₂ := BM₂.toNodeMap
        have hC₂ : M₂.IsClosed := hBM₂.1.1
        obtain ⟨hsf2_n0, hsf2_n2, hne2_02⟩ := map_addEdge_new_faces' hC₁ hy₁y₂ hne1_y₁y₂
        let z₂ : Fin M₂.F := M₁.toMap.oldFlag y₂
        let z₀ : Fin M₂.F := M₁.toMap.oldFlag y₀
        have hright2 := Map.addEdge_faceStep_right hC₁ hy₁y₂ hne1_y₁y₂ hk₂_lt1 hy₁_to_y₂
        have hfl2 : M₂.faceLength z₂ = M₁.faceLength y₁ - k₂ + 1 :=
          (Map.faceLength_addEdge hC₁ hy₁y₂ hne1_y₁y₂ hk₂_lt1 hy₁_to_y₂).2
        have hz₂_to_z₀ : M₂.faceStep^[k₃] z₂ = z₀ := by
          have h := hright2.1 k₃ (by rw [hfl1]; dsimp only [k₁, k₂, k₃]; wr_omega)
          simpa only [M₂, BM₂, z₂, z₀, hy₁_to_y₀] using h
        have hz₂_to_n2 : M₂.faceStep^[k₃ + 1] z₂ = M₁.toMap.newFlag2 := by
          have heq : k₃ + 1 = M₁.faceLength y₁ - k₂ := by rw [hfl1]; dsimp only [k₁, k₂, k₃]; wr_omega
          rw [heq]; exact hright2.2
        have hlab2_z₂ : M₂.lab z₂ = some w := (nodeMap_addEdge_lab_old M₁ y₁ y₂ y₂).trans hlab1_y₂
        have hlab2_z₀ : M₂.lab z₀ = some u := (nodeMap_addEdge_lab_old M₁ y₁ y₂ y₀).trans hlab1_y₀
        have hz₂z₀ : M₂.SameFaceOrbit z₂ z₀ := ⟨k₃, hz₂_to_z₀⟩
        have hne2_z₂z₀ : z₂ ≠ z₀ := fun h => huw.symm (Option.some.inj (hlab2_z₂.symm.trans (h ▸ hlab2_z₀)))
        have hk₃_lt2 : k₃ < M₂.faceLength z₂ := by rw [hfl2, hfl1]; dsimp only [k₁, k₂, k₃]; wr_omega
        let BM₃ := BM₂.addEdge z₂ z₀
        have hBM₃ : BM₃.IsValid := BaseMap.addEdge_isValid hBM₂ hz₂z₀ hne2_z₂z₀
        let M₃ := BM₃.toNodeMap
        have hC₃ : M₃.IsClosed := hBM₃.1.1
        have hdef : refineCellDet M c = M₃ := by
          unfold refineCellDet
          rw [dite_eq_left ⟨hf, Or.inr h3⟩]
          change refineCellAtCorners M ((scanFaceCornersDet M f c.ports).map fun t => t.2.1) = _
          rw [hres_eq]; rfl
        obtain ⟨hsf3_n0, hsf3_n2, hne3_02⟩ := map_addEdge_new_faces' hC₂ hz₂z₀ hne2_z₂z₀
        have hright3 := Map.addEdge_faceStep_right hC₂ hz₂z₀ hne2_z₂z₀ hk₃_lt2 hz₂_to_z₀
        have hfl3 : M₃.faceLength (M₂.toMap.oldFlag z₀) = 3 := by
          have h := (Map.faceLength_addEdge hC₂ hz₂z₀ hne2_z₂z₀ hk₃_lt2 hz₂_to_z₀).2
          change M₃.faceLength (M₂.toMap.oldFlag z₀) = M₂.faceLength z₂ - k₃ + 1 at h
          rw [hfl2, hfl1] at h; dsimp only [k₁, k₂, k₃] at h ⊢; wr_omega
        let t_uv : Fin M₃.F := M₂.toMap.oldFlag z₀
        let t_vw : Fin M₃.F := M₂.toMap.oldFlag M₁.toMap.newFlag2
        let t_wu : Fin M₃.F := M₂.toMap.newFlag2
        have htri_step1 : M₃.faceStep^[1] t_uv = t_vw := by
          have h := hright3.1 1 (by rw [hfl2, hfl1]; dsimp only [k₁, k₂, k₃]; wr_omega)
          simpa only [M₃, BM₃, t_uv, t_vw, hz₂_to_n2] using h
        have htri_step2 : M₃.faceStep^[2] t_uv = t_wu := by
          have heq : 2 = M₂.faceLength z₂ - k₃ := by rw [hfl2, hfl1]; dsimp only [k₁, k₂, k₃]; wr_omega
          rw [heq]; exact hright3.2
        have hsf_vw : M₃.SameFace t_vw t_uv := by rw [← htri_step1]; exact (M₃.toMap.sameFace_faceStep_iterate t_uv 1).symm
        have hsf_wu : M₃.SameFace t_wu t_uv := by rw [← htri_step2]; exact (M₃.toMap.sameFace_faceStep_iterate t_uv 2).symm
        have hlab_tuv : M₃.lab t_uv = some u := (nodeMap_addEdge_lab_old M₂ z₂ z₀ z₀).trans hlab2_z₀
        have hlab_tvw : M₃.lab t_vw = some v :=
          (nodeMap_addEdge_lab_old M₂ z₂ z₀ M₁.toMap.newFlag2).trans
            ((nodeMap_addEdge_lab_new2 M₁ y₁ y₂).trans hlab1_y₁)
        have hlab_twu : M₃.lab t_wu = some w := (nodeMap_addEdge_lab_new2 M₂ z₂ z₀).trans hlab2_z₂
        have hlab_tuv0 : M₃.lab (M₃.t0 t_uv) = some v := by
          have ht : M₃.t0 t_uv = M₂.toMap.oldFlag (M₁.toMap.oldFlag M.toMap.newFlag3) := by
            change M₂.toMap.extT0 (M₂.toMap.oldFlag (M₁.toMap.oldFlag M.toMap.newFlag2)) = _
            rw [Map.extT0_old]; congr 1
            change M₁.toMap.extT0 (M₁.toMap.oldFlag M.toMap.newFlag2) = _
            rw [Map.extT0_old]; congr 1; exact M.toMap.extT0_new2
          rw [ht]
          exact (nodeMap_addEdge_lab_old M₂ z₂ z₀ _).trans
            ((nodeMap_addEdge_lab_old M₁ y₁ y₂ _).trans ((nodeMap_addEdge_lab_new3 M x₀ x₁).trans hlab₁))
        have hlab_tvw0 : M₃.lab (M₃.t0 t_vw) = some w := by
          have ht : M₃.t0 t_vw = M₂.toMap.oldFlag M₁.toMap.newFlag3 := by
            change M₂.toMap.extT0 (M₂.toMap.oldFlag M₁.toMap.newFlag2) = _
            rw [Map.extT0_old]; congr 1; exact M₁.toMap.extT0_new2
          rw [ht]
          exact (nodeMap_addEdge_lab_old M₂ z₂ z₀ _).trans ((nodeMap_addEdge_lab_new3 M₁ y₁ y₂).trans hlab1_y₂)
        have hlab_twu0 : M₃.lab (M₃.t0 t_wu) = some u := by
          have ht : M₃.t0 t_wu = M₂.toMap.newFlag3 := M₂.toMap.extT0_new2
          rw [ht]
          exact (nodeMap_addEdge_lab_new3 M₂ z₂ z₀).trans hlab2_z₀
        have hne_uv_vw : ¬ M₃.SameEdge t_uv t_vw := by
          rw [show t_uv = M₂.toMap.oldFlag z₀ from rfl, show t_vw = M₂.toMap.oldFlag M₁.toMap.newFlag2 from rfl,
              map_addEdge_sameEdge_old_iff']
          intro h; exact map_addEdge_not_sameEdge_new_old' y₁ y₂ (by simp [Map.newFlag2]) y₀ h.symm
        have hne_uv_wu : ¬ M₃.SameEdge t_uv t_wu := fun h =>
          map_addEdge_not_sameEdge_new_old' z₂ z₀ (by dsimp only [t_wu]; simp [Map.newFlag2]) z₀ h.symm
        have hne_vw_wu : ¬ M₃.SameEdge t_vw t_wu := fun h =>
          map_addEdge_not_sameEdge_new_old' z₂ z₀ (by dsimp only [t_wu]; simp [Map.newFlag2]) M₁.toMap.newFlag2 h.symm
        have ht2_uv_ne : ¬ M₃.SameFace (M₃.t2 t_uv) t_uv := by
          have ht : M₃.t2 t_uv = M₂.toMap.oldFlag (M₁.toMap.oldFlag M.toMap.newFlag0) := by
            change M₂.toMap.extT2 (M₂.toMap.oldFlag (M₁.toMap.oldFlag M.toMap.newFlag2)) = _
            rw [Map.extT2_old]; congr 1
            change M₁.toMap.extT2 (M₁.toMap.oldFlag M.toMap.newFlag2) = _
            rw [Map.extT2_old]; congr 1; exact M.toMap.extT2_new2
          rw [ht]
          have h1 : ¬ M₁.SameFace y₁ M.toMap.newFlag0 := fun h => hne1_02 (hsf1_n2.trans h).symm
          have h2 : ¬ M₂.SameFace z₂ (M₁.toMap.oldFlag M.toMap.newFlag0) := fun h =>
            h1 ((Map.IsClosed.sameFace_of_sameFaceOrbit hy₁y₂).trans
              ((Map.addEdge_sameFace_untouched_iff hC₁ hy₁y₂ hne1_y₁y₂ h1 y₂).mp h.symm).symm)
          exact fun h =>
            h2 ((Map.IsClosed.sameFace_of_sameFaceOrbit hz₂z₀).trans
              ((Map.addEdge_sameFace_untouched_iff hC₂ hz₂z₀ hne2_z₂z₀ h2 z₀).mp h).symm)
        have ht2_vw_ne : ¬ M₃.SameFace (M₃.t2 t_vw) t_uv := by
          have ht : M₃.t2 t_vw = M₂.toMap.oldFlag M₁.toMap.newFlag0 := by
            change M₂.toMap.extT2 (M₂.toMap.oldFlag M₁.toMap.newFlag2) = _
            rw [Map.extT2_old]; congr 1; exact M₁.toMap.extT2_new2
          rw [ht]
          have h1 : ¬ M₂.SameFace z₂ M₁.toMap.newFlag0 := fun h => hne2_02 (hsf2_n2.trans h).symm
          exact fun h =>
            h1 ((Map.IsClosed.sameFace_of_sameFaceOrbit hz₂z₀).trans
              ((Map.addEdge_sameFace_untouched_iff hC₂ hz₂z₀ hne2_z₂z₀ h1 z₀).mp h).symm)
        have ht2_wu_ne : ¬ M₃.SameFace (M₃.t2 t_wu) t_uv := by
          have ht : M₃.t2 t_wu = M₂.toMap.newFlag0 := M₂.toMap.extT2_new2
          rw [ht]; exact fun h => hne3_02 (h.trans hsf3_n2.symm)
        have htri_bound : ∀ z : Fin M₃.F, M₃.SameFace z t_uv →
            M₃.SameEdge z t_uv ∨ M₃.SameEdge z t_vw ∨ M₃.SameEdge z t_wu := by
          intro z hz
          rcases hC₃.sameFace_iff_orbits.mp hz.symm with horb | horb
          · obtain ⟨r, hr, rfl⟩ := hC₃.exists_lt_faceLength_of_sameFaceOrbit horb
            rw [hfl3] at hr
            have : r = 0 ∨ r = 1 ∨ r = 2 := by wr_omega
            rcases this with rfl | rfl | rfl
            · exact Or.inl (M₃.toMap.sameEdge_refl _)
            · rw [htri_step1]; exact Or.inr (Or.inl (M₃.toMap.sameEdge_refl _))
            · rw [htri_step2]; exact Or.inr (Or.inr (M₃.toMap.sameEdge_refl _))
          · have horb' := hC₃.sameFaceOrbit_t0_iff.mp horb
            obtain ⟨r, hr, hreq⟩ := hC₃.exists_lt_faceLength_of_sameFaceOrbit horb'
            rw [hfl3] at hr
            have hzeq : z = M₃.t0 (M₃.faceStep^[r] t_uv) := by rw [hreq, hC₃.t0_t0]
            rw [hzeq]
            have : r = 0 ∨ r = 1 ∨ r = 2 := by wr_omega
            rcases this with rfl | rfl | rfl
            · exact Or.inl (M₃.toMap.sameEdge_t0 _).symm
            · rw [htri_step1]; exact Or.inr (Or.inl (M₃.toMap.sameEdge_t0 _).symm)
            · rw [htri_step2]; exact Or.inr (Or.inr (M₃.toMap.sameEdge_t0 _).symm)
        let ch : ℕ → ℕ → Fin M₃.F := fun a b =>
          if a = u then if b = v then t_uv else M₃.t0 t_wu
          else if a = v then if b = w then t_vw else M₃.t0 t_uv
          else if b = u then t_wu else M₃.t0 t_vw
        have hF3 : M.F ≤ M₃.F := by dsimp [M₃, M₂, M₁, BM₃, BM₂, BM₁, BM, BaseMap.addEdge, Map.addEdge]; wr_omega
        have hcast : ∀ z : Fin M.F, M₂.toMap.oldFlag (M₁.toMap.oldFlag (M.toMap.oldFlag z)) =
            ⟨z.1, Nat.lt_of_lt_of_le z.2 hF3⟩ := fun _ => rfl
        have hunt_step : ∀ z : Fin M.F, ¬ M.SameFace f z →
            ¬ M.SameFace x₀ z ∧ ¬ M₁.SameFace y₁ (M.toMap.oldFlag z) ∧
            ¬ M₂.SameFace z₂ (M₁.toMap.oldFlag (M.toMap.oldFlag z)) := by
          intro z hz
          have h0 : ¬ M.SameFace x₀ z := fun h => hz (hfx₀.trans h)
          have h1 : ¬ M₁.SameFace y₁ (M.toMap.oldFlag z) := fun h =>
            (Map.addEdge_not_sameFace_split_untouched hC hx₀x₁ hne₀₁ h0).2 h
          have h2 : ¬ M₂.SameFace z₂ (M₁.toMap.oldFlag (M.toMap.oldFlag z)) := fun h =>
            (Map.addEdge_not_sameFace_split_untouched hC₁ hy₁y₂ hne1_y₁y₂ h1).2 h
          exact ⟨h0, h1, h2⟩
        have hmem3' : ∀ p ∈ c.ports, p = u ∨ p = v ∨ p = w := hmem3
        have huv' : u ≠ v := huv; have huw' : u ≠ w := huw; have hvw' : v ≠ w := hvw
        let ref : CellRefinement M₃ c := {
          faceA := t_uv, faceB := t_uv, chord := ch
          faceB_eq_of_ne_two := fun _ => rfl
          faceA_ne_faceB_of_two := fun h => by wr_omega
          port_in_faceA := fun p hp => by
            rcases hmem3' p hp with rfl | rfl | rfl
            · exact ⟨t_uv, M₃.toMap.sameFace_refl _, hlab_tuv⟩
            · exact ⟨t_vw, hsf_vw, hlab_tvw⟩
            · exact ⟨t_wu, hsf_wu, hlab_twu⟩
          port_in_faceB := fun p hp => by
            rcases hmem3' p hp with rfl | rfl | rfl
            · exact ⟨t_uv, M₃.toMap.sameFace_refl _, hlab_tuv⟩
            · exact ⟨t_vw, hsf_vw, hlab_tvw⟩
            · exact ⟨t_wu, hsf_wu, hlab_twu⟩
          chord_lab := fun a ha b hb hab => by
            rcases hmem3' a ha with rfl | rfl | rfl <;> rcases hmem3' b hb with rfl | rfl | rfl
            all_goals try exact (hab rfl).elim
            · simp [ch, hlab_tuv, hlab_tuv0]
            · simp [ch, hvw'.symm, hlab_twu0, hC₃.t0_t0, hlab_twu]
            · simp [ch, huv'.symm, huw', hlab_tuv0, hC₃.t0_t0, hlab_tuv]
            · simp [ch, huv'.symm, hlab_tvw, hlab_tvw0]
            · simp [ch, huw'.symm, hvw'.symm, hlab_twu, hlab_twu0]
            · simp [ch, huw'.symm, hvw'.symm, huv'.symm, hlab_tvw0, hC₃.t0_t0, hlab_tvw]
          chord_t0 := fun a ha b hb hab => by
            rcases hmem3' a ha with rfl | rfl | rfl <;> rcases hmem3' b hb with rfl | rfl | rfl
            all_goals try exact (hab rfl).elim
            all_goals simp [ch, huv'.symm, huw', huw'.symm, hvw'.symm, hC₃.t0_t0]
          chord_sameFace_faceA := fun a ha b hb hab => by
            rcases hmem3' a ha with rfl | rfl | rfl <;> rcases hmem3' b hb with rfl | rfl | rfl
            all_goals try exact (hab rfl).elim
            · simp [ch, M₃.toMap.sameFace_refl]
            · simp [ch, hvw'.symm]; exact (M₃.toMap.sameFace_t0 t_wu).symm.trans hsf_wu
            · simp [ch, huv'.symm, huw']; exact (M₃.toMap.sameFace_t0 t_uv).symm
            · simp [ch, huv'.symm]; exact hsf_vw
            · simp [ch, huw'.symm, hvw'.symm]; exact hsf_wu
            · simp [ch, huw'.symm, hvw'.symm, huv'.symm]; exact (M₃.toMap.sameFace_t0 t_vw).symm.trans hsf_vw
          chord_t2_faceB_of_two := fun h => by wr_omega
          chord_sameEdge_iff := fun a ha b hb hab a' ha' b' hb' hab' =>
            threeChord_sameEdge_iff' t_uv t_vw t_wu hne_uv_vw hne_uv_wu hne_vw_wu
              huv' huw' hvw' (hmem3' a ha) (hmem3' b hb) hab (hmem3' a' ha') (hmem3' b' hb') hab'
          tri_boundary := fun _ z hz => by
            rcases htri_bound z hz with h | h | h
            · exact ⟨u, ht0.2.2.2, v, ht1.2.2.2, huv', by simpa [ch] using h⟩
            · exact ⟨v, ht1.2.2.2, w, ht2.2.2.2, hvw', by simpa [ch, huv'.symm] using h⟩
            · exact ⟨w, ht2.2.2.2, u, ht0.2.2.2, huw'.symm, by simpa [ch, huw'.symm, hvw'.symm] using h⟩
          tri_t2_ne := fun _ a ha b hb hab => by
            have ht2_t0 : ∀ q : Fin M₃.F, ¬ M₃.SameFace (M₃.t2 q) t_uv → ¬ M₃.SameFace (M₃.t2 (M₃.t0 q)) t_uv := by
              intro q hq h
              rw [← hC₃.t0_t2] at h
              exact hq ((M₃.toMap.sameFace_t0 (M₃.t2 q)).trans h)
            rcases hmem3' a ha with rfl | rfl | rfl <;> rcases hmem3' b hb with rfl | rfl | rfl
            all_goals try exact (hab rfl).elim
            · simp [ch]; exact ht2_uv_ne
            · simp [ch, hvw'.symm]; exact ht2_t0 t_wu ht2_wu_ne
            · simp [ch, huv'.symm, huw']; exact ht2_t0 t_uv ht2_uv_ne
            · simp [ch, huv'.symm]; exact ht2_vw_ne
            · simp [ch, huw'.symm, hvw'.symm]; exact ht2_wu_ne
            · simp [ch, huw'.symm, hvw'.symm, huv'.symm]; exact ht2_t0 t_vw ht2_vw_ne }
        dsimp only
        rw [hdef]
        refine ⟨hF3, ref, hBM₃.1,
          (Map.eulerChar_addEdge hC₂ hz₂z₀ hne2_z₂z₀).trans
            ((Map.eulerChar_addEdge hC₁ hy₁y₂ hne1_y₁y₂).trans (Map.eulerChar_addEdge hC hx₀x₁ hne₀₁)),
          (Map.isOrientable_addEdge_iff hC₂ hz₂z₀ hne2_z₂z₀).trans
            ((Map.isOrientable_addEdge_iff hC₁ hy₁y₂ hne1_y₁y₂).trans (Map.isOrientable_addEdge_iff hC hx₀x₁ hne₀₁)),
          fun val => (BaseMap.addEdge_isNode_iff BM₂ z₂ z₀ val).trans
            ((BaseMap.addEdge_isNode_iff BM₁ y₁ y₂ val).trans (BaseMap.addEdge_isNode_iff BM x₀ x₁ val)),
          fun z => by rw [← hcast z, ← hcast (M.t0 z)]; change M₂.toMap.extT0 _ = _; rw [Map.extT0_old]; congr 1; change M₁.toMap.extT0 _ = _; rw [Map.extT0_old]; congr 1; exact M.toMap.extT0_old z,
          fun z => by rw [← hcast z, ← hcast (M.t2 z)]; change M₂.toMap.extT2 _ = _; rw [Map.extT2_old]; congr 1; change M₁.toMap.extT2 _ = _; rw [Map.extT2_old]; congr 1; exact M.toMap.extT2_old z,
          fun z => by
            rw [← hcast z]
            exact (nodeMap_addEdge_lab_old M₂ z₂ z₀ _).trans
              ((nodeMap_addEdge_lab_old M₁ y₁ y₂ _).trans (nodeMap_addEdge_lab_old M x₀ x₁ z)),
          fun a b => by rw [← hcast a, ← hcast b, map_addEdge_sameEdge_old_iff', map_addEdge_sameEdge_old_iff', map_addEdge_sameEdge_old_iff'],
          fun a b => by rw [← hcast a, ← hcast b, Map.sameVertex_addEdge_old_iff hC₂ hz₂z₀ hne2_z₂z₀, Map.sameVertex_addEdge_old_iff hC₁ hy₁y₂ hne1_y₁y₂, Map.sameVertex_addEdge_old_iff hC hx₀x₁ hne₀₁],
          fun a ha b hb hab z => by
            have hse_t0 : ∀ q : Fin M₃.F, (¬ M₃.SameEdge q (M₂.toMap.oldFlag (M₁.toMap.oldFlag (M.toMap.oldFlag z)))) →
                ¬ M₃.SameEdge (M₃.t0 q) (M₂.toMap.oldFlag (M₁.toMap.oldFlag (M.toMap.oldFlag z))) :=
              fun q hq h => hq ((M₃.toMap.sameEdge_t0 q).trans h)
            have h_uv_old : ¬ M₃.SameEdge t_uv (M₂.toMap.oldFlag (M₁.toMap.oldFlag (M.toMap.oldFlag z))) := by
              rw [show t_uv = M₂.toMap.oldFlag z₀ from rfl, map_addEdge_sameEdge_old_iff',
                  show z₀ = M₁.toMap.oldFlag y₀ from rfl, map_addEdge_sameEdge_old_iff']
              exact map_addEdge_not_sameEdge_new_old' x₀ x₁ (by simp [y₀, Map.newFlag2]) z
            have h_vw_old : ¬ M₃.SameEdge t_vw (M₂.toMap.oldFlag (M₁.toMap.oldFlag (M.toMap.oldFlag z))) := by
              rw [show t_vw = M₂.toMap.oldFlag M₁.toMap.newFlag2 from rfl, map_addEdge_sameEdge_old_iff']
              exact map_addEdge_not_sameEdge_new_old' y₁ y₂ (by simp [Map.newFlag2]) (M.toMap.oldFlag z)
            have h_wu_old : ¬ M₃.SameEdge t_wu (M₂.toMap.oldFlag (M₁.toMap.oldFlag (M.toMap.oldFlag z))) :=
              map_addEdge_not_sameEdge_new_old' z₂ z₀ (by simp [t_wu, Map.newFlag2]) (M₁.toMap.oldFlag (M.toMap.oldFlag z))
            rw [← hcast z]
            rcases hmem3' a ha with rfl | rfl | rfl <;> rcases hmem3' b hb with rfl | rfl | rfl
            all_goals try exact (hab rfl).elim
            · simp [ref, ch]; exact h_uv_old
            · simp [ref, ch, hvw'.symm]; exact hse_t0 t_wu h_wu_old
            · simp [ref, ch, huv'.symm, huw']; exact hse_t0 t_uv h_uv_old
            · simp [ref, ch, huv'.symm]; exact h_vw_old
            · simp [ref, ch, huw'.symm, hvw'.symm]; exact h_wu_old
            · simp [ref, ch, huw'.symm, hvw'.symm, huv'.symm]; exact hse_t0 t_vw h_vw_old,
          fun z hz => by
            obtain ⟨h0, h1, h2⟩ := hunt_step z hz
            have hne_unt : ¬ M₃.SameFace t_uv ⟨z.1, Nat.lt_of_lt_of_le z.2 hF3⟩ := by
              rw [← hcast z]
              exact fun h => (Map.addEdge_not_sameFace_split_untouched hC₂ hz₂z₀ hne2_z₂z₀ h2).2 h
            refine ⟨fun q => by
                rw [← hcast z, ← hcast q,
                  Map.addEdge_sameFace_untouched_iff hC₂ hz₂z₀ hne2_z₂z₀ h2,
                  Map.addEdge_sameFace_untouched_iff hC₁ hy₁y₂ hne1_y₁y₂ h1,
                  Map.addEdge_sameFace_untouched_iff hC hx₀x₁ hne₀₁ h0],
              by
                rw [← hcast z, ← hcast (M.faceStep z),
                  Map.addEdge_faceStep_untouched hC₂ hz₂z₀ h2,
                  Map.addEdge_faceStep_untouched hC₁ hy₁y₂ h1,
                  Map.addEdge_faceStep_untouched hC hx₀x₁ h0],
              fun q hq => by
                rw [← hcast z] at hq
                obtain ⟨q₂, rfl, hq₂⟩ := map_addEdge_sameFace_untouched_mem' hC₂ hz₂z₀ hne2_z₂z₀ h2 hq
                obtain ⟨q₁, rfl, hq₁⟩ := map_addEdge_sameFace_untouched_mem' hC₁ hy₁y₂ hne1_y₁y₂ h1 hq₂
                obtain ⟨q₀, rfl, hq₀⟩ := map_addEdge_sameFace_untouched_mem' hC hx₀x₁ hne₀₁ h0 hq₁
                exact ⟨q₀, hcast q₀, hq₀⟩,
              fun ω hω => by
                rw [← hcast z]
                exact BaseMap.addEdge_appearsAround_untouched (M := BM₂) hC₂ hz₂z₀ h2
                  (BaseMap.addEdge_appearsAround_untouched (M := BM₁) hC₁ hy₁y₂ h1
                    (BaseMap.addEdge_appearsAround_untouched (M := BM) hC hx₀x₁ h0 hω)),
              hne_unt, hne_unt⟩,
          ⟨fun h => by wr_omega, fun _ => rfl, fun _ h => (h h3).elim, fun a _ b _ _ => by
            have htuv_val : t_uv.1 = M.F + 2 := rfl
            have htvw_val : t_vw.1 = M.F + 6 := rfl
            have htwu_val : t_wu.1 = M.F + 10 := rfl
            have htab2 : (nodeMapLabTable M₃).getD (M.F + 2) 0 = u := by
              have h := nodeMapLabTable_getD M₃ t_uv
              rw [htuv_val, hlab_tuv] at h; exact h
            have htab6 : (nodeMapLabTable M₃).getD (M.F + 6) 0 = v := by
              have h := nodeMapLabTable_getD M₃ t_vw
              rw [htvw_val, hlab_tvw] at h; exact h
            have htab10 : (nodeMapLabTable M₃).getD (M.F + 10) 0 = w := by
              have h := nodeMapLabTable_getD M₃ t_wu
              rw [htwu_val, hlab_twu] at h; exact h
            have htuv0_val : (M₃.t0 t_uv).1 = M.F + 3 := by
              have ht : M₃.t0 t_uv = M₂.toMap.oldFlag (M₁.toMap.oldFlag M.toMap.newFlag3) := by
                change M₂.toMap.extT0 (M₂.toMap.oldFlag (M₁.toMap.oldFlag M.toMap.newFlag2)) = _
                rw [Map.extT0_old]; congr 1
                change M₁.toMap.extT0 (M₁.toMap.oldFlag M.toMap.newFlag2) = _
                rw [Map.extT0_old]; congr 1; exact M.toMap.extT0_new2
              rw [ht]; rfl
            have htvw0_val : (M₃.t0 t_vw).1 = M.F + 7 := by
              have ht : M₃.t0 t_vw = M₂.toMap.oldFlag M₁.toMap.newFlag3 := by
                change M₂.toMap.extT0 (M₂.toMap.oldFlag M₁.toMap.newFlag2) = _
                rw [Map.extT0_old]; congr 1; exact M₁.toMap.extT0_new2
              rw [ht]; rfl
            have htwu0_val : (M₃.t0 t_wu).1 = M.F + 11 := by
              have ht : M₃.t0 t_wu = M₂.toMap.newFlag3 := M₂.toMap.extT0_new2
              rw [ht]; rfl
            have h32 : (3 = 2) = False := by decide
            simp only [diskRefineChord, List.length_singleton, Nat.zero_lt_one, ↓reduceDIte,
              List.getElem_cons_zero, h3, h32, ↓reduceIte, htab2, htab6, htab10, ref, ch]
            split_ifs <;> simp only [htuv_val, htvw_val, htwu_val, htuv0_val, htvw0_val, htwu0_val]⟩⟩
      · simp [hres_eq] at hres_len
  · -- 0 or 1 terminal: unchanged map.
    have hle1 : c.ports.length ≤ 1 := by wr_omega
    have hdef : refineCellDet M c = M := by
      unfold refineCellDet
      rw [dite_eq_right (fun h => h23 h.2)]
    let ref : CellRefinement M c := {
      faceA := f, faceB := f, chord := fun _ _ => f
      faceB_eq_of_ne_two := fun _ => rfl
      faceA_ne_faceB_of_two := fun h => by wr_omega
      port_in_faceA := fun p hp => by
        obtain ⟨x, hfx, pos, _, _, hlab⟩ := happ
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
        exact ⟨M.faceStep^[pos ⟨k, hk⟩] x, (hfx.trans (M.toMap.sameFace_faceStep_iterate x _)).symm, hlab ⟨k, hk⟩⟩
      port_in_faceB := fun p hp => by
        obtain ⟨x, hfx, pos, _, _, hlab⟩ := happ
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
        exact ⟨M.faceStep^[pos ⟨k, hk⟩] x, (hfx.trans (M.toMap.sameFace_faceStep_iterate x _)).symm, hlab ⟨k, hk⟩⟩
      chord_lab := fun a ha b hb hab => by
        rcases hc : c.ports with _ | ⟨x, _ | _⟩
        · simp [hc] at ha
        · simp [hc] at ha hb; exact (hab (ha.trans hb.symm)).elim
        · simp [hc] at hle1
      chord_t0 := fun a ha b hb hab => by
        rcases hc : c.ports with _ | ⟨x, _ | _⟩
        · simp [hc] at ha
        · simp [hc] at ha hb; exact (hab (ha.trans hb.symm)).elim
        · simp [hc] at hle1
      chord_sameFace_faceA := fun _ _ _ _ _ => M.toMap.sameFace_refl f
      chord_t2_faceB_of_two := fun h => by wr_omega
      chord_sameEdge_iff := fun a ha b hb hab => by
        rcases hc : c.ports with _ | ⟨x, _ | _⟩
        · simp [hc] at ha
        · simp [hc] at ha hb; exact (hab (ha.trans hb.symm)).elim
        · simp [hc] at hle1
      tri_boundary := fun h => by wr_omega
      tri_t2_ne := fun h => by wr_omega }
    dsimp only
    rw [hdef]
    refine ⟨le_rfl, ref, hM, rfl, Iff.rfl, fun _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
      fun a ha b hb hab => by
        rcases hc : c.ports with _ | ⟨x, _ | _⟩
        · simp [hc] at ha
        · simp [hc] at ha hb; exact (hab (ha.trans hb.symm)).elim
        · simp [hc] at hle1,
      fun u hu => ⟨fun _ => Iff.rfl, rfl, fun z hz => ⟨z, rfl, hz⟩, fun _ h => h, hu, hu⟩,
      ⟨fun h => by wr_omega, fun h => by wr_omega, fun _ _ => rfl, fun a ha b hb hab => by
        rcases hc : c.ports with _ | ⟨x, _ | _⟩
        · simp [hc] at ha
        · simp [hc] at ha hb; exact (hab (ha.trans hb.symm)).elim
        · simp [hc] at hle1⟩⟩

private def liftCellRefinement {M M' : NodeMap} {c : Cell} (cr : CellRefinement M c)
    (hF : M.F ≤ M'.F)
    (hmap_t0 : ∀ z : Fin M.F, M'.t0 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ = ⟨(M.t0 z).1, Nat.lt_of_lt_of_le (M.t0 z).2 hF⟩)
    (hmap_t2 : ∀ z : Fin M.F, M'.t2 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ = ⟨(M.t2 z).1, Nat.lt_of_lt_of_le (M.t2 z).2 hF⟩)
    (hmap_lab : ∀ z : Fin M.F, M'.lab ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ = M.lab z)
    (hse_old : ∀ u v : Fin M.F, M'.SameEdge ⟨u.1, Nat.lt_of_lt_of_le u.2 hF⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 hF⟩ ↔ M.SameEdge u v)
    (hsf_A : ∀ v : Fin M.F, M'.SameFace ⟨cr.faceA.1, Nat.lt_of_lt_of_le cr.faceA.2 hF⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 hF⟩ ↔ M.SameFace cr.faceA v)
    (hsf_B : ∀ v : Fin M.F, M'.SameFace ⟨cr.faceB.1, Nat.lt_of_lt_of_le cr.faceB.2 hF⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 hF⟩ ↔ M.SameFace cr.faceB v)
    (hmem_A : ∀ z : Fin M'.F, M'.SameFace ⟨cr.faceA.1, Nat.lt_of_lt_of_le cr.faceA.2 hF⟩ z →
      ∃ w : Fin M.F, z = ⟨w.1, Nat.lt_of_lt_of_le w.2 hF⟩ ∧ M.SameFace cr.faceA w) :
    CellRefinement M' c where
  faceA := ⟨cr.faceA.1, Nat.lt_of_lt_of_le cr.faceA.2 hF⟩
  faceB := ⟨cr.faceB.1, Nat.lt_of_lt_of_le cr.faceB.2 hF⟩
  chord a b := ⟨(cr.chord a b).1, Nat.lt_of_lt_of_le (cr.chord a b).2 hF⟩
  faceB_eq_of_ne_two h := Fin.ext (show cr.faceB.1 = cr.faceA.1 from congrArg Fin.val (cr.faceB_eq_of_ne_two h))
  faceA_ne_faceB_of_two h := (hsf_A cr.faceB).not.mpr (cr.faceA_ne_faceB_of_two h)
  port_in_faceA p hp := by
    obtain ⟨z, hzf, hlz⟩ := cr.port_in_faceA p hp
    exact ⟨⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩, ((hsf_A z).mpr hzf.symm).symm, (hmap_lab z).trans hlz⟩
  port_in_faceB p hp := by
    obtain ⟨z, hzf, hlz⟩ := cr.port_in_faceB p hp
    exact ⟨⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩, ((hsf_B z).mpr hzf.symm).symm, (hmap_lab z).trans hlz⟩
  chord_lab a ha b hb hab := by
    obtain ⟨h1, h2⟩ := cr.chord_lab a ha b hb hab
    exact ⟨(hmap_lab _).trans h1, by rw [hmap_t0]; exact (hmap_lab _).trans h2⟩
  chord_t0 a ha b hb hab := by
    rw [hmap_t0]
    exact Fin.ext (show (M.t0 (cr.chord a b)).1 = (cr.chord b a).1 from congrArg Fin.val (cr.chord_t0 a ha b hb hab))
  chord_sameFace_faceA a ha b hb hab := ((hsf_A _).mpr (cr.chord_sameFace_faceA a ha b hb hab).symm).symm
  chord_t2_faceB_of_two h2 a ha b hb hab := by
    rw [hmap_t2]; exact ((hsf_B _).mpr (cr.chord_t2_faceB_of_two h2 a ha b hb hab).symm).symm
  chord_sameEdge_iff a ha b hb hab a' ha' b' hb' hab' :=
    (hse_old _ _).trans (cr.chord_sameEdge_iff a ha b hb hab a' ha' b' hb' hab')
  tri_boundary h3 z hz := by
    obtain ⟨w, rfl, hwf⟩ := hmem_A z hz.symm
    obtain ⟨a, ha, b, hb, hab, hse⟩ := cr.tri_boundary h3 w hwf.symm
    exact ⟨a, ha, b, hb, hab, (hse_old w (cr.chord a b)).mpr hse⟩
  tri_t2_ne h3 a ha b hb hab := by
    rw [hmap_t2]
    exact fun h => cr.tri_t2_ne h3 a ha b hb hab ((hsf_A _).mp h.symm).symm

private lemma diskRefineChord_congr_lab {M₁ M₂ : NodeMap} (hF : M₁.F ≤ M₂.F)
    (hlab : ∀ z : Fin M₁.F, M₂.lab ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ = M₁.lab z)
    (c : Cell) (b a b' : ℕ)
    (h2 : c.ports.length = 2 → b < M₁.F)
    (h3 : c.ports.length = 3 → b + 10 < M₁.F) :
    diskRefineChord M₁ [c] (fun _ => b) 0 a b' =
      diskRefineChord M₂ [c] (fun _ => b) 0 a b' := by
  have hget : ∀ k (hk : k < M₁.F),
      (nodeMapLabTable M₂).getD k 0 = (nodeMapLabTable M₁).getD k 0 := by
    intro k hk
    have h1 := nodeMapLabTable_getD M₁ ⟨k, hk⟩
    have h2' := nodeMapLabTable_getD M₂ ⟨k, Nat.lt_of_lt_of_le hk hF⟩
    dsimp only at h1 h2'
    rw [h2', h1, hlab ⟨k, hk⟩]
  unfold diskRefineChord
  simp only [List.length_singleton, Nat.zero_lt_one, ↓reduceDIte, List.getElem_cons_zero]
  by_cases hc2 : c.ports.length = 2
  · simp only [hc2, ↓reduceIte, hget b (h2 hc2)]
  · by_cases hc3 : c.ports.length = 3
    · have hlt := h3 hc3
      have h32 : (3 = 2) = False := by decide
      simp only [hc3, h32, ↓reduceIte,
        hget (b + 2) (by wr_omega), hget (b + 6) (by wr_omega), hget (b + 10) (by wr_omega)]
    · simp only [hc2, hc3, ↓reduceIte]

private lemma refineCellDet_F_ge {M : NodeMap} (hM : M.IsValid) {c : Cell}
    (hnd : c.ports.Nodup) (hf : c.face < M.F) (happ : M.AppearsAround ⟨c.face, hf⟩ c.ports) :
    (c.ports.length = 2 → M.F + 4 ≤ (refineCellDet M c).F) ∧
    (c.ports.length = 3 → M.F + 12 ≤ (refineCellDet M c).F) := by
  have hscan := (scanFaceCornersDet_spec hM hnd happ).1
  constructor
  · intro h2
    have hlen : ((scanFaceCornersDet M ⟨c.face, hf⟩ c.ports).map fun t => t.2.1).length = 2 := by
      rw [List.length_map, hscan, h2]
    unfold refineCellDet
    rw [dite_eq_left ⟨hf, Or.inl h2⟩]
    change M.F + 4 ≤ (refineCellAtCorners M ((scanFaceCornersDet M ⟨c.face, hf⟩ c.ports).map fun t => t.2.1)).F
    generalize ((scanFaceCornersDet M ⟨c.face, hf⟩ c.ports).map fun t => t.2.1) = cs at hlen ⊢
    rcases cs with _ | ⟨x₀, _ | ⟨x₁, _ | _⟩⟩
    · simp at hlen
    · simp at hlen
    · exact le_rfl
    · simp at hlen
  · intro h3
    have hlen : ((scanFaceCornersDet M ⟨c.face, hf⟩ c.ports).map fun t => t.2.1).length = 3 := by
      rw [List.length_map, hscan, h3]
    unfold refineCellDet
    rw [dite_eq_left ⟨hf, Or.inr h3⟩]
    change M.F + 12 ≤ (refineCellAtCorners M ((scanFaceCornersDet M ⟨c.face, hf⟩ c.ports).map fun t => t.2.1)).F
    generalize ((scanFaceCornersDet M ⟨c.face, hf⟩ c.ports).map fun t => t.2.1) = cs at hlen ⊢
    rcases cs with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · exact le_rfl
    · simp at hlen

set_option maxHeartbeats 600000 in
/-- **Deterministic multi-cell refinement theorem with closed forms:** folding `refineCellDet`
over `cs` produces a `MultiCellStep` whose underlying `NodeMap` is literally
`refineCellsListDet M cs`, and whose per-cell shrunk faces and chords match their closed forms. -/
theorem refineCellsListDet_closed {M : NodeMap} (hM : M.IsValid) (cs : List Cell)
    (hcs : ∀ c ∈ cs, c.ports.Nodup ∧ c.ports.length ≤ 3 ∧
      ∃ h : c.face < M.F, M.AppearsAround ⟨c.face, h⟩ c.ports)
    (hdist : ∀ i j : Fin cs.length, i ≠ j →
      ∀ (hi : cs[i].face < M.F) (hj : cs[j].face < M.F),
        ¬ M.SameFace ⟨cs[i].face, hi⟩ ⟨cs[j].face, hj⟩) :
    ∃ (ms : MultiCellStep ⟨M, fun _ => false⟩ cs),
      ms.M'.toNodeMap = refineCellsListDet M cs ∧
      ∀ k : Fin cs.length,
        let M_k := refineCellsListDet M (cs.take k.1)
        (cs[k].ports.length = 2 → (ms.refs k).faceA.1 = M_k.F ∧ (ms.refs k).faceB.1 = M_k.F + 2) ∧
        (cs[k].ports.length = 3 → (ms.refs k).faceA.1 = M_k.F + 2) ∧
        (cs[k].ports.length ≠ 2 → cs[k].ports.length ≠ 3 → (ms.refs k).faceA.1 = cs[k].face) ∧
        (∀ a ∈ cs[k].ports, ∀ b ∈ cs[k].ports, a ≠ b →
          ((ms.refs k).chord a b).1 =
            diskRefineChord (refineCellsListDet M cs) [cs[k]] (fun _ => M_k.F) 0 a b) := by
  induction cs generalizing M with
  | nil =>
    refine ⟨{
      M' := ⟨M, fun _ => false⟩, hF := le_rfl
      valid := ⟨hM, fun _ => ⟨rfl, rfl⟩, fun _ h => Bool.noConfusion h, fun _ _ h => Bool.noConfusion h⟩
      euler := rfl, orient := Iff.rfl, isNode_iff := fun _ => Iff.rfl
      t0_old := fun _ => rfl, t2_old := fun _ => rfl, lab_old := fun _ => rfl
      sameEdge_old := fun _ _ => Iff.rfl, sameVertex_old := fun _ _ => Iff.rfl
      refs := fun k => Fin.elim0 k, chord_not_sameEdge_old := fun k => Fin.elim0 k
      chords_disjoint := fun i => Fin.elim0 i, faces_disjoint := fun i => Fin.elim0 i
      untouched_sameFace := fun _ _ _ => Iff.rfl, untouched_faceStep := fun _ _ => rfl
      untouched_mem := fun _ _ z hz => ⟨z, rfl, hz⟩, untouched_appears := fun _ _ _ h => h
      refs_ne_untouched := fun k => Fin.elim0 k }, rfl, fun k => Fin.elim0 k⟩
  | cons c rest ih =>
    obtain ⟨hnd, hle, hf, happ⟩ := hcs c (List.mem_cons_self ..)
    obtain ⟨hF1, ref1, hV1, hχ1, hori1, hnode1, ht0_1, ht2_1, hlab1, hse1, hsv1, hch_old1, hunt1,
      hclosed1⟩ := refineCellDet_closed hM hnd hle hf happ
    let M₁ := refineCellDet M c
    have hM₁_F := refineCellDet_F_ge hM hnd hf happ
    have hrest_unt : ∀ c' ∈ rest, ∀ hcf' : c'.face < M.F, ¬ M.SameFace ⟨c.face, hf⟩ ⟨c'.face, hcf'⟩ := by
      intro c' hc' hcf'
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc'
      exact hdist ⟨0, by simp⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩ (by simp) hf hcf'
    have hcs1 : ∀ c' ∈ rest, c'.ports.Nodup ∧ c'.ports.length ≤ 3 ∧
        ∃ h : c'.face < M₁.F, M₁.AppearsAround ⟨c'.face, h⟩ c'.ports := by
      intro c' hc'
      obtain ⟨hn', hl', hcf', happ'⟩ := hcs c' (List.mem_cons_of_mem _ hc')
      exact ⟨hn', hl', Nat.lt_of_lt_of_le hcf' hF1, (hunt1 ⟨c'.face, hcf'⟩ (hrest_unt c' hc' hcf')).2.2.2.1 _ happ'⟩
    have hdist1 : ∀ i j : Fin rest.length, i ≠ j →
        ∀ (hi : rest[i].face < M₁.F) (hj : rest[j].face < M₁.F),
          ¬ M₁.SameFace ⟨rest[i].face, hi⟩ ⟨rest[j].face, hj⟩ := by
      intro i j hij hi hj
      obtain ⟨_, _, hi0, _⟩ := hcs rest[i] (List.mem_cons_of_mem _ (List.getElem_mem i.2))
      obtain ⟨_, _, hj0, _⟩ := hcs rest[j] (List.mem_cons_of_mem _ (List.getElem_mem j.2))
      have hne0 : ¬ M.SameFace ⟨rest[i].face, hi0⟩ ⟨rest[j].face, hj0⟩ :=
        hdist ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
          (fun h => hij (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))) hi0 hj0
      exact ((hunt1 ⟨rest[i].face, hi0⟩ (hrest_unt rest[i] (List.getElem_mem i.2) hi0)).1 ⟨rest[j].face, hj0⟩).not.mpr hne0
    obtain ⟨s2, hs2_eq, hs2_closed⟩ := ih hV1 hcs1 hdist1
    have hF : M.F ≤ s2.M'.F := le_trans hF1 s2.hF
    have hlift : ∀ z : Fin M.F,
        (⟨(⟨z.1, Nat.lt_of_lt_of_le z.2 hF1⟩ : Fin M₁.F).1, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le z.2 hF1) s2.hF⟩ : Fin s2.M'.F) =
        ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ := fun _ => rfl
    have hhead_unt : ∀ c' ∈ rest, ∀ hcf' : c'.face < M₁.F,
        ¬ M₁.SameFace ⟨c'.face, hcf'⟩ ref1.faceA ∧ ¬ M₁.SameFace ⟨c'.face, hcf'⟩ ref1.faceB := by
      intro c' hc' hcf'
      obtain ⟨_, _, hcf0, _⟩ := hcs c' (List.mem_cons_of_mem _ hc')
      have hu := hunt1 ⟨c'.face, hcf0⟩ (hrest_unt c' hc' hcf0)
      exact ⟨fun h => hu.2.2.2.2.1 h.symm, fun h => hu.2.2.2.2.2 h.symm⟩
    have hA_unt : ∀ c' ∈ rest, ∀ hcf' : c'.face < M₁.F, ¬ M₁.SameFace ⟨c'.face, hcf'⟩ ref1.faceA :=
      fun c' hc' hcf' => (hhead_unt c' hc' hcf').1
    have hB_unt : ∀ c' ∈ rest, ∀ hcf' : c'.face < M₁.F, ¬ M₁.SameFace ⟨c'.face, hcf'⟩ ref1.faceB :=
      fun c' hc' hcf' => (hhead_unt c' hc' hcf').2
    let ref0 : CellRefinement s2.M'.toNodeMap c :=
      liftCellRefinement ref1 s2.hF s2.t0_old s2.t2_old s2.lab_old s2.sameEdge_old
        (s2.untouched_sameFace ref1.faceA hA_unt) (s2.untouched_sameFace ref1.faceB hB_unt)
        (s2.untouched_mem ref1.faceA hA_unt)
    let refs : ∀ k : Fin (c :: rest).length, CellRefinement s2.M'.toNodeMap (c :: rest)[k] :=
      fun k => Fin.cases ref0 s2.refs k
    have hu_rest : ∀ u : Fin M.F, (∀ c' ∈ c :: rest, ∀ hcf : c'.face < M.F, ¬ M.SameFace ⟨c'.face, hcf⟩ u) →
        ∀ c' ∈ rest, ∀ hcf : c'.face < M₁.F, ¬ M₁.SameFace ⟨c'.face, hcf⟩ ⟨u.1, Nat.lt_of_lt_of_le u.2 hF1⟩ := by
      intro u hu c' hc' hcf
      obtain ⟨_, _, hcf0, _⟩ := hcs c' (List.mem_cons_of_mem _ hc')
      exact ((hunt1 ⟨c'.face, hcf0⟩ (hrest_unt c' hc' hcf0)).1 u).not.mpr (hu c' (List.mem_cons_of_mem _ hc') hcf0)
    refine ⟨{
      M' := s2.M', hF := hF, valid := s2.valid, euler := s2.euler.trans hχ1
      orient := s2.orient.trans hori1, isNode_iff := fun v => (s2.isNode_iff v).trans (hnode1 v)
      t0_old := fun z => by rw [← hlift z, ← hlift (M.t0 z), s2.t0_old, ht0_1]
      t2_old := fun z => by rw [← hlift z, ← hlift (M.t2 z), s2.t2_old, ht2_1]
      lab_old := fun z => by rw [← hlift z, s2.lab_old, hlab1]
      sameEdge_old := fun u v => by rw [← hlift u, ← hlift v, s2.sameEdge_old, hse1]
      sameVertex_old := fun u v => by rw [← hlift u, ← hlift v, s2.sameVertex_old, hsv1]
      refs := refs
      chord_not_sameEdge_old := fun k => Fin.cases
        (fun a ha b hb hab u => by
          rw [← hlift u]; change ¬ s2.M'.SameEdge ⟨(ref1.chord a b).1, _⟩ _
          rw [s2.sameEdge_old]; exact hch_old1 a ha b hb hab u)
        (fun k' a ha b hb hab u => by
          rw [← hlift u]; exact s2.chord_not_sameEdge_old k' a ha b hb hab ⟨u.1, Nat.lt_of_lt_of_le u.2 hF1⟩) k
      chords_disjoint := fun i j => by
        refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
        · intro hij; exact (hij rfl).elim
        · intro j' _ a _ b _ _ a' ha' b' hb' hab' hse
          exact s2.chord_not_sameEdge_old j' a' ha' b' hb' hab' (ref1.chord a b) hse.symm
        · intro i' _ a ha b hb hab a' _ b' _ _ hse
          exact s2.chord_not_sameEdge_old i' a ha b hb hab (ref1.chord a' b') hse
        · intro j' i' hij
          exact s2.chords_disjoint i' j' (fun h => hij (congrArg Fin.succ h))
      faces_disjoint := fun i j => by
        refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
        · intro hij; exact (hij rfl).elim
        · intro j' _
          have hA := s2.refs_ne_untouched j' ref1.faceA hA_unt
          have hB := s2.refs_ne_untouched j' ref1.faceB hB_unt
          exact ⟨fun h => hA.1 h.symm, fun h => hA.2 h.symm, fun h => hB.1 h.symm, fun h => hB.2 h.symm⟩
        · intro i' _
          have hA := s2.refs_ne_untouched i' ref1.faceA hA_unt
          have hB := s2.refs_ne_untouched i' ref1.faceB hB_unt
          exact ⟨hA.1, hB.1, hA.2, hB.2⟩
        · intro j' i' hij
          exact s2.faces_disjoint i' j' (fun h => hij (congrArg Fin.succ h))
      untouched_sameFace := fun u hu v => by
        rw [← hlift u, ← hlift v, s2.untouched_sameFace _ (hu_rest u hu),
          (hunt1 u (hu c (List.mem_cons_self ..) hf)).1 v]
      untouched_faceStep := fun u hu => by
        rw [← hlift u, ← hlift (M.faceStep u), s2.untouched_faceStep _ (hu_rest u hu),
          (hunt1 u (hu c (List.mem_cons_self ..) hf)).2.1]
      untouched_mem := fun u hu z hz => by
        rw [← hlift u] at hz
        obtain ⟨w₁, rfl, hw₁⟩ := s2.untouched_mem _ (hu_rest u hu) z hz
        obtain ⟨w₀, rfl, hw₀⟩ := (hunt1 u (hu c (List.mem_cons_self ..) hf)).2.2.1 w₁ hw₁
        exact ⟨w₀, hlift w₀, hw₀⟩
      untouched_appears := fun u hu ω hω => by
        rw [← hlift u]
        exact s2.untouched_appears _ (hu_rest u hu) ω
          ((hunt1 u (hu c (List.mem_cons_self ..) hf)).2.2.2.1 ω hω)
      refs_ne_untouched := fun k u hu => by
        refine Fin.cases ?_ ?_ k
        · change ¬ s2.M'.SameFace ⟨ref1.faceA.1, _⟩ _ ∧ ¬ s2.M'.SameFace ⟨ref1.faceB.1, _⟩ _
          rw [← hlift u, s2.untouched_sameFace ref1.faceA hA_unt, s2.untouched_sameFace ref1.faceB hB_unt]
          exact ⟨(hunt1 u (hu c (List.mem_cons_self ..) hf)).2.2.2.2.1,
                 (hunt1 u (hu c (List.mem_cons_self ..) hf)).2.2.2.2.2⟩
        · intro k'
          rw [← hlift u]
          exact s2.refs_ne_untouched k' ⟨u.1, Nat.lt_of_lt_of_le u.2 hF1⟩ (hu_rest u hu) },
      by simpa [refineCellsListDet, M₁] using hs2_eq,
      fun k => Fin.cases (by
        refine ⟨hclosed1.1, hclosed1.2.1, hclosed1.2.2.1, fun a ha b hb hab => ?_⟩
        change (ref1.chord a b).1 =
          diskRefineChord (refineCellsListDet M₁ rest) [c] (fun _ => M.F) 0 a b
        rw [hclosed1.2.2.2 a ha b hb hab, ← hs2_eq]
        exact diskRefineChord_congr_lab (M₁ := M₁) s2.hF s2.lab_old c M.F a b
          (fun h2 => by have := hM₁_F.1 h2; dsimp only [M₁]; wr_omega)
          (fun h3 => by have := hM₁_F.2 h3; dsimp only [M₁]; wr_omega))
        (fun k' => hs2_closed k') k⟩

/-- **Deterministic multi-cell refinement theorem:** folding `refineCellDet` over `cs` produces
a `MultiCellStep` whose underlying `NodeMap` is literally `refineCellsListDet M cs`. -/
theorem refineCellsListDet_spec {M : NodeMap} (hM : M.IsValid) (cs : List Cell)
    (hcs : ∀ c ∈ cs, c.ports.Nodup ∧ c.ports.length ≤ 3 ∧
      ∃ h : c.face < M.F, M.AppearsAround ⟨c.face, h⟩ c.ports)
    (hdist : ∀ i j : Fin cs.length, i ≠ j →
      ∀ (hi : cs[i].face < M.F) (hj : cs[j].face < M.F),
        ¬ M.SameFace ⟨cs[i].face, hi⟩ ⟨cs[j].face, hj⟩) :
    ∃ (ms : MultiCellStep ⟨M, fun _ => false⟩ cs), ms.M'.toNodeMap = refineCellsListDet M cs := by
  obtain ⟨ms, hEq, _⟩ := refineCellsListDet_closed hM cs hcs hdist
  exact ⟨ms, hEq⟩

end

end MinorDecomp
