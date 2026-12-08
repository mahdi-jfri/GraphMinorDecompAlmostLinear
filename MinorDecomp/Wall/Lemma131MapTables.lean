module

public import MinorDecomp.Wall.Lemma131Math
import MinorDecomp.Wram.FastArithHook

/-!
# NodeMap array tables and concrete `IsDiskMap` chord-refinement definitions

Defines the flat-array views (`mapT0Table`, `mapT1Table`, `mapT2Table`, `nodeMapLabTable`) of a
`NodeMap`, `addEdge` preservation lemmas on untouched faces, and the concrete chord-refinement
fold (`diskRefineCell`, `diskRefineFold`, `diskRefineBase`, `diskRefineShrunk`, `diskRefineChord`)
used by the word-RAM implementation of Lemma 13.1 (`lem:wall-state`, Section 13).
-/

namespace MinorDecomp

/-! ## Section 1: NodeMap array tables and `addEdge` helpers -/

@[expose] public section

/-- Flag involution table `t0` as a list of length `M.F`. -/
def mapT0Table (M : Map) : List ℕ :=
  (List.finRange M.F).map fun z => (M.t0 z).1

/-- Flag involution table `t1` as a list of length `M.F`. -/
def mapT1Table (M : Map) : List ℕ :=
  (List.finRange M.F).map fun z => (M.t1 z).1

/-- Flag involution table `t2` as a list of length `M.F`. -/
def mapT2Table (M : Map) : List ℕ :=
  (List.finRange M.F).map fun z => (M.t2 z).1

/-- Flag label table as a list of length `M.F` (decoding `some v` as `v` and `none` as `0`). -/
def nodeMapLabTable (M : NodeMap) : List ℕ :=
  (List.finRange M.F).map fun z => (M.lab z).getD 0

end

public section

lemma mapT0Table_length (M : Map) : (mapT0Table M).length = M.F := by
  simp [mapT0Table]

lemma mapT1Table_length (M : Map) : (mapT1Table M).length = M.F := by
  simp [mapT1Table]

lemma mapT2Table_length (M : Map) : (mapT2Table M).length = M.F := by
  simp [mapT2Table]

lemma nodeMapLabTable_length (M : NodeMap) : (nodeMapLabTable M).length = M.F := by
  simp [nodeMapLabTable]

lemma mapT0Table_getD (M : Map) (z : Fin M.F) : (mapT0Table M).getD z.1 0 = (M.t0 z).1 := by
  rw [List.getD_eq_getElem _ _ (by simp [mapT0Table, z.2])]
  simp [mapT0Table]

lemma mapT1Table_getD (M : Map) (z : Fin M.F) : (mapT1Table M).getD z.1 0 = (M.t1 z).1 := by
  rw [List.getD_eq_getElem _ _ (by simp [mapT1Table, z.2])]
  simp [mapT1Table]

lemma mapT2Table_getD (M : Map) (z : Fin M.F) : (mapT2Table M).getD z.1 0 = (M.t2 z).1 := by
  rw [List.getD_eq_getElem _ _ (by simp [mapT2Table, z.2])]
  simp [mapT2Table]

lemma nodeMapLabTable_getD (M : NodeMap) (z : Fin M.F) :
    (nodeMapLabTable M).getD z.1 0 = (M.lab z).getD 0 := by
  rw [List.getD_eq_getElem _ _ (by simp [nodeMapLabTable, z.2])]
  simp [nodeMapLabTable]

lemma map_addEdge_faceStep_untouched {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) {u : Fin M.F} (hu : ¬ M.SameFace x u) :
    ∀ n : ℕ, (M.addEdge x y).faceStep^[n] (M.oldFlag u) = M.oldFlag (M.faceStep^[n] u) := by
  have hsfxy : M.SameFace x y := Map.IsClosed.sameFace_of_sameFaceOrbit hxy
  have hstep1 : ∀ w : Fin M.F, M.SameFace u w →
      (M.addEdge x y).faceStep (M.oldFlag w) = M.oldFlag (M.faceStep w) := by
    intro w hwu
    have hsf_t0 : M.SameFace u (M.t0 w) := hwu.trans (M.sameFace_t0 w)
    have hnot_corner : ∀ q : Fin M.F, M.SameFace u q →
        q ≠ x ∧ q ≠ M.t1 x ∧ q ≠ y ∧ q ≠ M.t1 y := by
      intro q huq
      refine ⟨fun h => hu (h ▸ huq.symm),
        fun h => hu ((M.sameFace_t1 x).trans (h ▸ huq.symm)),
        fun h => hu (hsfxy.trans (h ▸ huq.symm)),
        fun h => hu ((hsfxy.trans (M.sameFace_t1 y)).trans (h ▸ huq.symm))⟩
    obtain ⟨h1, h2, h3, h4⟩ := hnot_corner (M.t0 w) hsf_t0
    change (M.addEdge x y).t1 ((M.addEdge x y).t0 (M.oldFlag w)) = M.oldFlag (M.t1 (M.t0 w))
    rw [show (M.addEdge x y).t0 (M.oldFlag w) = M.oldFlag (M.t0 w) from M.extT0_old w]
    simp [Map.addEdge, Map.oldFlag, (M.t0 w).2, h1, h2, h3, h4]
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact hstep1 (M.faceStep^[k] u) (M.sameFace_faceStep_iterate u k)

lemma map_addEdge_faceLength_untouched {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) {u : Fin M.F} (hu : ¬ M.SameFace x u) :
    (M.addEdge x y).faceLength (M.oldFlag u) = M.faceLength u := by
  have hM' := Map.addEdge_isClosed hM hxy hne
  have hiter := map_addEdge_faceStep_untouched hM hxy hne hu
  have hret_eq : ∀ k : ℕ, (M.addEdge x y).faceStep^[k] (M.oldFlag u) = M.oldFlag u ↔ M.faceStep^[k] u = u := by
    intro k
    rw [hiter k]
    constructor
    · intro h; exact Fin.ext (by simpa [Map.oldFlag] using congrArg Fin.val h)
    · intro h; exact congrArg M.oldFlag h
  have hpos1 : 0 < (M.addEdge x y).faceLength (M.oldFlag u) := hM'.faceLength_pos _
  have hpos2 : 0 < M.faceLength u := hM.faceLength_pos u
  have hle1 : (M.addEdge x y).faceLength (M.oldFlag u) ≤ M.faceLength u :=
    Function.IsPeriodicPt.minimalPeriod_le hpos2 ((hret_eq (M.faceLength u)).mpr (M.faceStep_iterate_faceLength u))
  have hle2 : M.faceLength u ≤ (M.addEdge x y).faceLength (M.oldFlag u) :=
    Function.IsPeriodicPt.minimalPeriod_le hpos1 ((hret_eq ((M.addEdge x y).faceLength (M.oldFlag u))).mp ((M.addEdge x y).faceStep_iterate_faceLength _))
  wr_omega

lemma baseMap_addEdge_lab_in_set {M : BaseMap} (x y : Fin M.F) (P : ℕ → Prop)
    (h : ∀ z : Fin M.F, ∃ v, P v ∧ M.lab z = some v) :
    ∀ z : Fin (M.addEdge x y).F, ∃ v, P v ∧ (M.addEdge x y).lab z = some v := by
  intro z
  rcases M.toMap.cases_add4 z with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
  · simpa [BaseMap.addEdge, Map.oldFlag, w.2] using h w
  · simpa [BaseMap.addEdge, Map.newFlag0] using h x
  · simpa [BaseMap.addEdge, Map.newFlag1] using h y
  · simpa [BaseMap.addEdge, Map.newFlag2] using h x
  · simpa [BaseMap.addEdge, Map.newFlag3] using h y

end

/-! ## Section 2: Concrete `IsDiskMap` chord-refinement → explicit `TracedMap` -/

public lemma nodeMap_faceStep_lab_t0_orbit {M : NodeMap} (hM : M.IsValid) (f : Fin M.F) (k : ℕ) :
    M.lab (M.faceStep^[k + 1] f) = M.lab (M.t0 (M.faceStep^[k] f)) := by
  rw [Function.iterate_succ_apply']
  exact (hM.2.1 _).1

public lemma map_t0_faceStep_eq_inv {M : Map} (hM : M.IsClosed) (x : Fin M.F) :
    M.faceStep (M.t0 (M.faceStep x)) = M.t0 x := by
  change M.t1 (M.t0 (M.t0 (M.t1 (M.t0 x)))) = M.t0 x
  rw [hM.t0_t0, hM.t1_t1]

public lemma map_t0_faceStep_iterate {M : Map} (hM : M.IsClosed) (f : Fin M.F) :
    ∀ k : ℕ, M.faceStep^[k] (M.t0 (M.faceStep^[k] f)) = M.t0 f := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
    have h1 : M.faceStep (M.t0 (M.faceStep (M.faceStep^[k] f))) = M.t0 (M.faceStep^[k] f) :=
      map_t0_faceStep_eq_inv hM (M.faceStep^[k] f)
    rw [h1, ih]

/-- In a face of length `L` on which a `Nodup` list `ports` of length `L` appears, the `L` flags
`f, faceStep f, …, faceStep^[L-1] f` carry pairwise distinct labels whose set equals `ports`. -/
public lemma faceOrbit_exact_ports {M : NodeMap} (hM : M.IsValid) {f : Fin M.F} {ports : List ℕ}
    (hnd : ports.Nodup) (hfl : M.faceLength f = ports.length) (happ : M.AppearsAround f ports) :
    (∀ k : Fin ports.length, ∃ v ∈ ports, M.lab (M.faceStep^[k.1] f) = some v) ∧
    (∀ i j : Fin ports.length, i ≠ j → M.lab (M.faceStep^[i.1] f) ≠ M.lab (M.faceStep^[j.1] f)) ∧
    (∀ v ∈ ports, ∃ k : Fin ports.length, M.lab (M.faceStep^[k.1] f) = some v) := by
  have hC := hM.1
  obtain ⟨x, hfx, pos, hmono, hlt, hlab⟩ := happ
  have hflx : M.faceLength x = ports.length :=
    (hC.faceLength_eq_of_sameFace hfx).trans hfl
  have hpos_eq : ∀ i : Fin ports.length, pos i = i.1 := by
    have hge : ∀ i (hi : i < ports.length), i ≤ pos ⟨i, hi⟩ := by
      intro i
      induction i with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hi
        have hk : k < ports.length := by wr_omega
        have h1 := ih hk
        have hlt' : pos ⟨k, hk⟩ < pos ⟨k + 1, hi⟩ := hmono (Fin.mk_lt_mk.mpr (by wr_omega))
        wr_omega
    have hle : ∀ i (hi : i < ports.length), pos ⟨i, hi⟩ ≤ i := by
      intro i hi
      have hdesc : ∀ d, (hd : i + d < ports.length) → pos ⟨i, hi⟩ + d ≤ pos ⟨i + d, hd⟩ := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have h1 := ih (by wr_omega)
          have h2 : pos ⟨i + d, by wr_omega⟩ < pos ⟨i + (d + 1), hd⟩ :=
            hmono (Fin.mk_lt_mk.mpr (by wr_omega))
          wr_omega
      have hlast := hdesc (ports.length - 1 - i) (by wr_omega)
      have htop : pos ⟨i + (ports.length - 1 - i), by wr_omega⟩ < ports.length :=
        lt_of_lt_of_eq (hlt _) hflx
      wr_omega
    intro ⟨i, hi⟩; exact Nat.le_antisymm (hle i hi) (hge i hi)
  have hxlab : ∀ k : Fin ports.length, M.lab (M.faceStep^[k.1] x) = some ports[k] := by
    intro k
    have := hlab k
    rwa [hpos_eq k] at this
  have hL_pos : 0 < ports.length := by rw [← hfl]; exact hC.faceLength_pos f
  have hlab_shift : ∃ σ : Fin ports.length ≃ Fin ports.length,
      ∀ k : Fin ports.length, M.lab (M.faceStep^[k.1] f) = some ports[σ k] := by
    rcases hC.sameFace_iff_orbits.mp hfx.symm with horb | horb
    · obtain ⟨r, hr, hrf⟩ := hC.exists_lt_faceLength_of_sameFaceOrbit horb
      rw [hflx] at hr
      let σ : Fin ports.length ≃ Fin ports.length :=
        { toFun := fun k => ⟨(r + k.1) % ports.length, Nat.mod_lt _ hL_pos⟩
          invFun := fun j => ⟨(j.1 + ports.length - r) % ports.length, Nat.mod_lt _ hL_pos⟩
          left_inv := fun k => Fin.ext (by
            dsimp only
            have hk := k.2
            by_cases h : r + k.1 < ports.length
            · rw [Nat.mod_eq_of_lt h, show r + k.1 + ports.length - r = k.1 + ports.length by wr_omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hk]
            · have hm1 : (r + k.1) % ports.length = r + k.1 - ports.length :=
                calc (r + k.1) % ports.length
                    = ((r + k.1 - ports.length) + ports.length) % ports.length := by congr 1; wr_omega
                  _ = (r + k.1 - ports.length) % ports.length := Nat.add_mod_right _ _
                  _ = r + k.1 - ports.length := Nat.mod_eq_of_lt (by wr_omega)
              rw [hm1, show r + k.1 - ports.length + ports.length - r = k.1 by wr_omega,
                Nat.mod_eq_of_lt hk])
          right_inv := fun j => Fin.ext (by
            dsimp only
            have hj := j.2
            by_cases h : r ≤ j.1
            · have hm1 : (j.1 + ports.length - r) % ports.length = j.1 - r := by
                rw [show j.1 + ports.length - r = (j.1 - r) + ports.length by wr_omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
              rw [hm1, show r + (j.1 - r) = j.1 by wr_omega, Nat.mod_eq_of_lt hj]
            · have hm1 : (j.1 + ports.length - r) % ports.length = j.1 + ports.length - r :=
                Nat.mod_eq_of_lt (by wr_omega)
              rw [hm1, show r + (j.1 + ports.length - r) = j.1 + ports.length by wr_omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hj]) }
      refine ⟨σ, fun k => ?_⟩
      rw [← hrf, ← Function.iterate_add_apply, add_comm k.1 r,
        ← M.toMap.faceStep_iterate_mod_faceLength x (r + k.1), hflx]
      exact hxlab (σ k)
    · have horb' : M.SameFaceOrbit x (M.t0 f) := hC.sameFaceOrbit_t0_iff.mp horb
      obtain ⟨r, hr, hrf⟩ := hC.exists_lt_faceLength_of_sameFaceOrbit horb'
      rw [hflx] at hr
      have ht0_eq : ∀ m : ℕ, m < ports.length →
          M.t0 (M.faceStep^[m] f) = M.faceStep^[(r + ports.length - m) % ports.length] x := by
        intro m hm
        have hinv := map_t0_faceStep_iterate hC f m
        have hrhs : M.faceStep^[m] (M.faceStep^[(r + ports.length - m) % ports.length] x) = M.t0 f := by
          rw [← Function.iterate_add_apply, ← hrf,
            ← M.toMap.faceStep_iterate_mod_faceLength x (m + (r + ports.length - m) % ports.length), hflx]
          have hmod : (m + (r + ports.length - m) % ports.length) % ports.length = r := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show m + (r + ports.length - m) = r + ports.length by wr_omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hr]
          rw [hmod]
        have hinj : Function.Injective (M.faceStep^[m]) :=
          (hC.faceStep_bijective.injective).iterate m
        exact hinj (hinv.trans hrhs.symm)
      let σ : Fin ports.length ≃ Fin ports.length :=
        { toFun := fun k => ⟨(r + 1 + ports.length - k.1) % ports.length, Nat.mod_lt _ hL_pos⟩
          invFun := fun j => ⟨(r + 1 + ports.length - j.1) % ports.length, Nat.mod_lt _ hL_pos⟩
          left_inv := fun k => Fin.ext (by
            dsimp only
            have hk := k.2
            by_cases h1 : r + 1 < k.1
            · rw [Nat.mod_eq_of_lt (by wr_omega : r + 1 + ports.length - k.1 < ports.length),
                show r + 1 + ports.length - (r + 1 + ports.length - k.1) = k.1 by wr_omega,
                Nat.mod_eq_of_lt hk]
            · by_cases h2 : r + 1 = k.1
              · rw [show r + 1 + ports.length - k.1 = ports.length by wr_omega, Nat.mod_self,
                  Nat.sub_zero, show r + 1 + ports.length = (r + 1) + ports.length by wr_omega,
                  Nat.add_mod_right, h2, Nat.mod_eq_of_lt hk]
              · by_cases h3 : r + 1 - k.1 = ports.length
                · have hk0 : k.1 = 0 := by wr_omega
                  have hr1 : r + 1 = ports.length := by wr_omega
                  rw [hk0, hr1, Nat.sub_zero, Nat.add_mod_right, Nat.mod_self, Nat.sub_zero,
                    Nat.add_mod_right, Nat.mod_self]
                · have hm1 : (r + 1 + ports.length - k.1) % ports.length = r + 1 - k.1 := by
                    calc (r + 1 + ports.length - k.1) % ports.length
                        = ((r + 1 - k.1) + ports.length) % ports.length := by congr 1; wr_omega
                      _ = (r + 1 - k.1) % ports.length := Nat.add_mod_right _ _
                      _ = r + 1 - k.1 := Nat.mod_eq_of_lt (by wr_omega)
                  rw [hm1, show r + 1 + ports.length - (r + 1 - k.1) = k.1 + ports.length by wr_omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt hk])
          right_inv := fun j => Fin.ext (by
            dsimp only
            have hj := j.2
            by_cases h1 : r + 1 < j.1
            · rw [Nat.mod_eq_of_lt (by wr_omega : r + 1 + ports.length - j.1 < ports.length),
                show r + 1 + ports.length - (r + 1 + ports.length - j.1) = j.1 by wr_omega,
                Nat.mod_eq_of_lt hj]
            · by_cases h2 : r + 1 = j.1
              · rw [show r + 1 + ports.length - j.1 = ports.length by wr_omega, Nat.mod_self,
                  Nat.sub_zero, show r + 1 + ports.length = (r + 1) + ports.length by wr_omega,
                  Nat.add_mod_right, h2, Nat.mod_eq_of_lt hj]
              · by_cases h3 : r + 1 - j.1 = ports.length
                · have hj0 : j.1 = 0 := by wr_omega
                  have hr1 : r + 1 = ports.length := by wr_omega
                  rw [hj0, hr1, Nat.sub_zero, Nat.add_mod_right, Nat.mod_self, Nat.sub_zero,
                    Nat.add_mod_right, Nat.mod_self]
                · have hm1 : (r + 1 + ports.length - j.1) % ports.length = r + 1 - j.1 := by
                    calc (r + 1 + ports.length - j.1) % ports.length
                        = ((r + 1 - j.1) + ports.length) % ports.length := by congr 1; wr_omega
                      _ = (r + 1 - j.1) % ports.length := Nat.add_mod_right _ _
                      _ = r + 1 - j.1 := Nat.mod_eq_of_lt (by wr_omega)
                  rw [hm1, show r + 1 + ports.length - (r + 1 - j.1) = j.1 + ports.length by wr_omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt hj]) }
      refine ⟨σ, fun k => ?_⟩
      cases hk0 : k.1 with
      | zero =>
        simp only [Function.iterate_zero, id_eq]
        have hret : M.faceStep^[ports.length] f = f := by rw [← hfl]; exact M.toMap.faceStep_iterate_faceLength f
        have hstep : M.lab f = M.lab (M.t0 (M.faceStep^[ports.length - 1] f)) := by
          conv_lhs => rw [← hret]
          rw [show ports.length = (ports.length - 1) + 1 by wr_omega]
          exact nodeMap_faceStep_lab_t0_orbit hM f (ports.length - 1)
        rw [hstep, ht0_eq (ports.length - 1) (by wr_omega)]
        have hidx : (r + ports.length - (ports.length - 1)) % ports.length = (σ k).1 := by
          simp only [σ, Equiv.coe_fn_mk, hk0, Nat.sub_zero]
          have : r + ports.length - (ports.length - 1) = r + 1 := by wr_omega
          rw [this, show r + 1 + ports.length = (r + 1) + ports.length by wr_omega, Nat.add_mod_right]
        rw [hidx]
        exact hxlab (σ k)
      | succ m =>
        rw [nodeMap_faceStep_lab_t0_orbit hM f m, ht0_eq m (by wr_omega)]
        have hidx : (r + ports.length - m) % ports.length = (σ k).1 := by
          simp only [σ, Equiv.coe_fn_mk, hk0]
          congr 1; wr_omega
        rw [hidx]
        exact hxlab (σ k)
  obtain ⟨σ, hσ⟩ := hlab_shift
  refine ⟨fun k => ⟨ports[σ k], List.getElem_mem _, hσ k⟩, ?_, ?_⟩
  · intro i j hij heq
    rw [hσ i, hσ j] at heq
    have hpeq : ports[σ i] = ports[σ j] := Option.some.inj heq
    have hσeq : σ i = σ j := Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hpeq)
    exact hij (σ.injective hσeq)
  · intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    exact ⟨σ.symm ⟨j, hj⟩, (hσ _).trans (congrArg some (congrArg (fun idx : Fin ports.length => ports[idx]) (σ.apply_symm_apply ⟨j, hj⟩)))⟩

public lemma map_addEdge_sameEdge_old_iff' {M : Map} (x y u v : Fin M.F) :
    (M.addEdge x y).SameEdge (M.oldFlag u) (M.oldFlag v) ↔ M.SameEdge u v := by
  let M' := M.addEdge x y
  constructor
  · intro h
    let cls : Fin M'.F → Option (Quot M.eStep) := fun a =>
      if ha : a.1 < M.F then some (Quot.mk M.eStep ⟨a.1, ha⟩) else none
    have hinv : ∀ a b : Fin M'.F, M'.eStep a b → cls a = cls b := by
      intro a b hab
      rcases hab with rfl | rfl
      · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · change cls (M.oldFlag w) = cls (M.extT0 (M.oldFlag w))
          rw [Map.extT0_old]
          simp only [cls, Map.oldFlag, w.2, (M.t0 w).2, ↓reduceDIte]
          exact congrArg some (M.sameEdge_t0 w)
        · change cls M.newFlag0 = cls (M.extT0 M.newFlag0); rw [Map.extT0_new0]; simp [cls, Map.newFlag0, Map.newFlag1]
        · change cls M.newFlag1 = cls (M.extT0 M.newFlag1); rw [Map.extT0_new1]; simp [cls, Map.newFlag0, Map.newFlag1]
        · change cls M.newFlag2 = cls (M.extT0 M.newFlag2); rw [Map.extT0_new2]; simp [cls, Map.newFlag2, Map.newFlag3]
        · change cls M.newFlag3 = cls (M.extT0 M.newFlag3); rw [Map.extT0_new3]; simp [cls, Map.newFlag2, Map.newFlag3]
      · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · change cls (M.oldFlag w) = cls (M.extT2 (M.oldFlag w))
          rw [Map.extT2_old]
          simp only [cls, Map.oldFlag, w.2, (M.t2 w).2, ↓reduceDIte]
          exact congrArg some (M.sameEdge_t2 w)
        · change cls M.newFlag0 = cls (M.extT2 M.newFlag0); rw [Map.extT2_new0]; simp [cls, Map.newFlag0, Map.newFlag2]
        · change cls M.newFlag1 = cls (M.extT2 M.newFlag1); rw [Map.extT2_new1]; simp [cls, Map.newFlag1, Map.newFlag3]
        · change cls M.newFlag2 = cls (M.extT2 M.newFlag2); rw [Map.extT2_new2]; simp [cls, Map.newFlag0, Map.newFlag2]
        · change cls M.newFlag3 = cls (M.extT2 M.newFlag3); rw [Map.extT2_new3]; simp [cls, Map.newFlag1, Map.newFlag3]
    have heq := eqvGen_cls_eq cls hinv (Map.sameEdge_iff_eqvGen.mp h)
    simp only [cls, Map.oldFlag, u.2, v.2, ↓reduceDIte, Option.some.injEq] at heq
    exact heq
  · intro h
    exact Map.sameEdge_iff_eqvGen.mpr (eqvGen_map M.oldFlag (fun a b hab => by
      rcases hab with rfl | rfl
      · exact Or.inl (M.extT0_old a).symm
      · exact Or.inr (M.extT2_old a).symm) (Map.sameEdge_iff_eqvGen.mp h))

public lemma map_addEdge_not_sameEdge_new_old' {M : Map} (x y : Fin M.F)
    {z : Fin (M.addEdge x y).F} (hz : M.F ≤ z.1) (u : Fin M.F) :
    ¬ (M.addEdge x y).SameEdge z (M.oldFlag u) := by
  let M' := M.addEdge x y
  intro h
  have hinv : ∀ a b : Fin M'.F, M'.eStep a b → decide (a.1 < M.F) = decide (b.1 < M.F) := by
    intro a b hab
    rcases hab with rfl | rfl
    · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [show M'.t0 (M.oldFlag w) = M.oldFlag (M.t0 w) from M.extT0_old w]
        simp [Map.oldFlag, w.2, (M.t0 w).2]
      · rw [show M'.t0 M.newFlag0 = M.newFlag1 from M.extT0_new0]; simp [Map.newFlag0, Map.newFlag1]
      · rw [show M'.t0 M.newFlag1 = M.newFlag0 from M.extT0_new1]; simp [Map.newFlag0, Map.newFlag1]
      · rw [show M'.t0 M.newFlag2 = M.newFlag3 from M.extT0_new2]; simp [Map.newFlag2, Map.newFlag3]
      · rw [show M'.t0 M.newFlag3 = M.newFlag2 from M.extT0_new3]; simp [Map.newFlag2, Map.newFlag3]
    · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [show M'.t2 (M.oldFlag w) = M.oldFlag (M.t2 w) from M.extT2_old w]
        simp [Map.oldFlag, w.2, (M.t2 w).2]
      · rw [show M'.t2 M.newFlag0 = M.newFlag2 from M.extT2_new0]; simp [Map.newFlag0, Map.newFlag2]
      · rw [show M'.t2 M.newFlag1 = M.newFlag3 from M.extT2_new1]; simp [Map.newFlag1, Map.newFlag3]
      · rw [show M'.t2 M.newFlag2 = M.newFlag0 from M.extT2_new2]; simp [Map.newFlag0, Map.newFlag2]
      · rw [show M'.t2 M.newFlag3 = M.newFlag1 from M.extT2_new3]; simp [Map.newFlag1, Map.newFlag3]
  have heq := eqvGen_cls_eq (fun a : Fin M'.F => decide (a.1 < M.F)) hinv (Map.sameEdge_iff_eqvGen.mp h)
  have hz' : ¬ z.1 < M.F := by wr_omega
  simp [hz', Map.oldFlag, u.2] at heq

public lemma map_addEdge_sameFace_untouched_mem' {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) {u : Fin M.F} (hu : ¬ M.SameFace x u)
    {z : Fin (M.addEdge x y).F} (hz : (M.addEdge x y).SameFace (M.oldFlag u) z) :
    ∃ w : Fin M.F, z = M.oldFlag w ∧ M.SameFace u w := by
  have hM' := Map.addEdge_isClosed hM hxy hne
  have hsfxy : M.SameFace x y := Map.IsClosed.sameFace_of_sameFaceOrbit hxy
  have hnot_corner : ∀ w : Fin M.F, M.SameFace u w →
      w ≠ x ∧ w ≠ M.t1 x ∧ w ≠ y ∧ w ≠ M.t1 y := by
    intro w hwu
    refine ⟨fun h => hu (h ▸ hwu.symm),
      fun h => hu ((M.sameFace_t1 x).trans (h ▸ hwu.symm)),
      fun h => hu (hsfxy.trans (h ▸ hwu.symm)),
      fun h => hu ((hsfxy.trans (M.sameFace_t1 y)).trans (h ▸ hwu.symm))⟩
  let inU (a : Fin (M.addEdge x y).F) : Prop :=
    ∃ w : Fin M.F, a = M.oldFlag w ∧ M.SameFace u w
  have hinU_t0 : ∀ a, inU a → inU ((M.addEdge x y).t0 a) := by
    rintro a ⟨w, rfl, hwu⟩
    exact ⟨M.t0 w, M.extT0_old w, hwu.trans (M.sameFace_t0 w)⟩
  have hinU_t1 : ∀ a, inU a → inU ((M.addEdge x y).t1 a) := by
    rintro a ⟨w, rfl, hwu⟩
    obtain ⟨h1, h2, h3, h4⟩ := hnot_corner w hwu
    exact ⟨M.t1 w, by simp [Map.addEdge, Map.oldFlag, w.2, h1, h2, h3, h4], hwu.trans (M.sameFace_t1 w)⟩
  have hinU_eqv : ∀ a b, Relation.EqvGen (M.addEdge x y).fStep a b → (inU a ↔ inU b) := by
    intro a b hab
    induction hab with
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel c d hcd =>
      rcases hcd with rfl | rfl
      · exact ⟨hinU_t0 c, fun h => by have := hinU_t0 _ h; rwa [hM'.t0_t0] at this⟩
      · exact ⟨hinU_t1 c, fun h => by have := hinU_t1 _ h; rwa [hM'.t1_t1] at this⟩
  exact (hinU_eqv _ _ (Map.sameFace_iff_eqvGen.mp hz)).mp ⟨u, rfl, M.sameFace_refl u⟩

public lemma map_addEdge_new_faces' {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) :
    (M.addEdge x y).SameFace M.newFlag0 (M.oldFlag x) ∧
    (M.addEdge x y).SameFace M.newFlag2 (M.oldFlag y) ∧
    ¬ (M.addEdge x y).SameFace M.newFlag0 M.newFlag2 := by
  have h0 : (M.addEdge x y).SameFace M.newFlag0 (M.oldFlag x) := by
    rw [← Map.addEdge_t1_new0 M x y]; exact (M.addEdge x y).sameFace_t1 M.newFlag0
  have h2 : (M.addEdge x y).SameFace M.newFlag2 (M.oldFlag y) := by
    have h23 : (M.addEdge x y).SameFace M.newFlag2 M.newFlag3 := by
      rw [← M.extT0_new2]; exact (M.addEdge x y).sameFace_t0 M.newFlag2
    have h3y : (M.addEdge x y).SameFace M.newFlag3 (M.oldFlag y) := by
      rw [← Map.addEdge_t1_new3 M x y]; exact (M.addEdge x y).sameFace_t1 M.newFlag3
    exact h23.trans h3y
  have hne_xy := (Map.card_fStep_addEdge hM hxy hne).2
  exact ⟨h0, h2, fun h => hne_xy ((h0.symm.trans h).trans h2)⟩

public lemma map_addEdge_not_sameFace_new_untouched' {M : Map} (hM : M.IsClosed) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) {u : Fin M.F} (hu : ¬ M.SameFace x u) :
    ¬ (M.addEdge x y).SameFace M.newFlag0 (M.oldFlag u) ∧
    ¬ (M.addEdge x y).SameFace M.newFlag2 (M.oldFlag u) := by
  obtain ⟨h0, h2, _⟩ := map_addEdge_new_faces' hM hxy hne
  obtain ⟨hux, huy⟩ := Map.addEdge_not_sameFace_split_untouched hM hxy hne hu
  exact ⟨fun h => hux (h0.symm.trans h), fun h => huy (h2.symm.trans h)⟩

public lemma threeChord_sameEdge_iff' {M : Map} (t_uv t_vw t_wu : Fin M.F)
    (hne1 : ¬ M.SameEdge t_uv t_vw) (hne2 : ¬ M.SameEdge t_uv t_wu) (hne3 : ¬ M.SameEdge t_vw t_wu)
    {u v w : ℕ} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    {a b a' b' : ℕ} (ha : a = u ∨ a = v ∨ a = w) (hb : b = u ∨ b = v ∨ b = w) (hab : a ≠ b)
    (ha' : a' = u ∨ a' = v ∨ a' = w) (hb' : b' = u ∨ b' = v ∨ b' = w) (hab' : a' ≠ b') :
    let ch : ℕ → ℕ → Fin M.F := fun x y =>
      if x = u then if y = v then t_uv else M.t0 t_wu
      else if x = v then if y = w then t_vw else M.t0 t_uv
      else if y = u then t_wu else M.t0 t_vw
    M.SameEdge (ch a b) (ch a' b') ↔ (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  intro ch
  have hse_t0_l : ∀ p q : Fin M.F, M.SameEdge (M.t0 p) q ↔ M.SameEdge p q := fun p q =>
    ⟨fun h => (M.sameEdge_t0 p).trans h, fun h => (M.sameEdge_t0 p).symm.trans h⟩
  have hse_t0_r : ∀ p q : Fin M.F, M.SameEdge p (M.t0 q) ↔ M.SameEdge p q := fun p q =>
    ⟨fun h => h.trans (M.sameEdge_t0 q).symm, fun h => h.trans (M.sameEdge_t0 q)⟩
  have hne1' : ¬ M.SameEdge t_vw t_uv := fun h => hne1 h.symm
  have hne2' : ¬ M.SameEdge t_wu t_uv := fun h => hne2 h.symm
  have hne3' : ¬ M.SameEdge t_wu t_vw := fun h => hne3 h.symm
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
  all_goals try exact (hab rfl).elim
  all_goals try exact (hab' rfl).elim
  all_goals simp only [ch, huv, huv.symm, huw, huw.symm, hvw, hvw.symm,
    ↓reduceIte, hse_t0_l, hse_t0_r, M.sameEdge_refl,
    hne1, hne2, hne3, hne1', hne2', hne3',
    and_true, and_false, or_false, or_true, iff_self]

@[expose] public section

/-- Concrete single-cell refinement step for a cell `c` whose face has exact length `2` (for
2-terminal cells) or `3` (for 3-terminal cells), matching the word-RAM `addEdge` sequence verbatim.
-/
def diskRefineCell (M : BaseMap) (c : Cell) : BaseMap :=
  if h2 : c.ports.length = 2 ∧ c.face < M.F then
    let x₀ : Fin M.F := ⟨c.face, h2.2⟩
    let x₁ : Fin M.F := M.faceStep x₀
    M.addEdge x₀ x₁
  else if h3 : c.ports.length = 3 ∧ c.face < M.F then
    let x₀ : Fin M.F := ⟨c.face, h3.2⟩
    let x₁ : Fin M.F := M.faceStep x₀
    let x₂ : Fin M.F := M.faceStep x₁
    let M₁ := M.addEdge x₀ x₁
    let y₁ : Fin M₁.F := M.toMap.oldFlag x₁
    let y₂ : Fin M₁.F := M.toMap.oldFlag x₂
    let y₀ : Fin M₁.F := M.toMap.newFlag2
    let M₂ := M₁.addEdge y₁ y₂
    let z₂ : Fin M₂.F := M₁.toMap.oldFlag y₂
    let z₀ : Fin M₂.F := M₁.toMap.oldFlag y₀
    M₂.addEdge z₂ z₀
  else M

/-- Fold `diskRefineCell` over the first `k` cells of `cells`, skipping index `center`. -/
def diskRefineFold (M₀ : BaseMap) (cells : List Cell) (center : ℕ) : ℕ → BaseMap
  | 0 => M₀
  | k + 1 =>
    let M := diskRefineFold M₀ cells center k
    if hk : k < cells.length then
      if k = center then M else diskRefineCell M (cells[k]'hk)
    else M

/-- Flag offset `F` immediately before cell `i` is refined during `diskRefineFold`. -/
def diskRefineBase (M₀ : BaseMap) (cells : List Cell) (center : ℕ) (i : ℕ) : ℕ :=
  (diskRefineFold M₀ cells center i).F

/-- Closed-form shrunk-face flag index for cell `i` under `diskRefineFold` (`arcChoice = false`). -/
def diskRefineShrunk (M₀ : BaseMap) (cells : List Cell) (center : ℕ) (i : ℕ) : ℕ :=
  if hi : i < cells.length then
    if i = center then (cells[i]'hi).face
    else if (cells[i]'hi).ports.length = 2 then diskRefineBase M₀ cells center i
    else if (cells[i]'hi).ports.length = 3 then diskRefineBase M₀ cells center i + 2
    else (cells[i]'hi).face
  else 0

/-- Closed-form directed chord flag index between distinct terminals `a, b` of an non-vortex cell
`i` in `M_final = (diskRefineFold M₀ cells center cells.length).toNodeMap`. -/
def diskRefineChord (M_final : NodeMap) (cells : List Cell) (base : ℕ → ℕ) (i a b : ℕ) : ℕ :=
  if hi : i < cells.length then
    let c := cells[i]'hi
    let f₀ := base i
    if c.ports.length = 2 then
      if (nodeMapLabTable M_final).getD f₀ 0 = a then f₀ else f₀ + 1
    else if c.ports.length = 3 then
      let u₀ := (nodeMapLabTable M_final).getD (f₀ + 2) 0
      let u₁ := (nodeMapLabTable M_final).getD (f₀ + 6) 0
      if a = u₀ then (if b = u₁ then f₀ + 2 else f₀ + 11)
      else if a = u₁ then (if b = (nodeMapLabTable M_final).getD (f₀ + 10) 0 then f₀ + 6 else f₀ + 3)
      else (if b = u₀ then f₀ + 10 else f₀ + 7)
    else c.face
  else 0

end

public lemma diskRefineCell_F_le (M : BaseMap) (c : Cell) :
    M.F ≤ (diskRefineCell M c).F ∧ (diskRefineCell M c).F ≤ M.F + 12 := by
  unfold diskRefineCell
  split_ifs
  · dsimp [BaseMap.addEdge, Map.addEdge]; wr_omega
  · dsimp [BaseMap.addEdge, Map.addEdge]; wr_omega
  · wr_omega

public lemma diskRefineFold_F_le (M₀ : BaseMap) (cells : List Cell) (center k : ℕ) :
    M₀.F ≤ (diskRefineFold M₀ cells center k).F ∧
    (diskRefineFold M₀ cells center k).F ≤ M₀.F + 12 * k := by
  induction k with
  | zero => simp [diskRefineFold]
  | succ k ih =>
    unfold diskRefineFold
    dsimp only
    split_ifs
    · exact ⟨ih.1, by wr_omega⟩
    · have h := diskRefineCell_F_le (diskRefineFold M₀ cells center k) (cells[k]'(by assumption))
      exact ⟨le_trans ih.1 h.1, by wr_omega⟩
    · exact ⟨ih.1, by wr_omega⟩

public lemma diskRefineFold_F_mono (M₀ : BaseMap) (cells : List Cell) (center : ℕ)
    {a b : ℕ} (hab : a ≤ b) :
    (diskRefineFold M₀ cells center a).F ≤ (diskRefineFold M₀ cells center b).F := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih =>
    rename_i m _
    change (diskRefineFold M₀ cells center a).F ≤
      (if hk : m < cells.length then
        if m = center then diskRefineFold M₀ cells center m
        else diskRefineCell (diskRefineFold M₀ cells center m) (cells[m]'hk)
      else diskRefineFold M₀ cells center m).F
    split_ifs
    · exact ih
    · exact le_trans ih (diskRefineCell_F_le _ _).1
    · exact ih

end MinorDecomp
