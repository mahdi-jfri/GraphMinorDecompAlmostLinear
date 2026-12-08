module

public import MinorDecomp.Nest.Lemma107Layers
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Mixed-Band Nested Face Cycles in the Original Graph (`AA^R`, Lemma 10.7)

Builds the path middles (`railMiddleAtRing_mixed`) and the nested face cycles
(`buildPlanarFaceCycles_mixed`) of the planar band in the exact setting of
`cropOrthogonalRadialAtRing`, where a
restricted radial prefix `(radX k).subpath 0 (bx k)` (or `(radY k).subpath 0 (by_ k)`) may dip into
`E_rect` between its first and last `rc.Ω_g` contacts on `C_g`, while keeping every edge in
`O(Γ_g).edges ∪ E_rect` and every `rc.Ω_g`-vertex in the corresponding boundary (`inX'` or `inY'`).

Produces the bundled `PlanarMixedCyclesOut` structure (two stacks `D1, D2 : Fin (3 * n + 2) → Cycle`,
trimmed gap radial paths, mixed two-piece decompositions `Pout1, Pout2` with `O(Γ_g)` anchor edges
`t_O` separating `inX'` from `inY'`, and exact ring/rail/gap containment properties) ready for
`PlanarMixedTrace.traceMixed_abstract_aux`.
-/

namespace MinorDecomp

/-! ## 1. Mixed-band path middle extraction and outer-arc splitting -/

private lemma path_first_eq_zero' {P : Path} (h : 0 < P.verts.length) :
    P.first = P.verts[0]'h := by
  unfold Path.first
  rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem h]; rfl

private lemma path_last_eq_end' {P : Path} (h : 0 < P.verts.length) :
    P.last = P.verts[P.verts.length - 1]'(Nat.sub_lt h Nat.zero_lt_one) := by
  unfold Path.last
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (Nat.sub_lt h Nat.zero_lt_one)]; rfl

private lemma path_first_mem' {P : Path} (hne : P.verts ≠ []) : P.first ∈ P.verts := by
  have h := List.length_pos_of_ne_nil hne
  rw [path_first_eq_zero' h]; exact List.getElem_mem h

private lemma path_last_mem' {P : Path} (hne : P.verts ≠ []) : P.last ∈ P.verts := by
  have h := List.length_pos_of_ne_nil hne
  rw [path_last_eq_end' h]; exact List.getElem_mem _

private lemma posTrace_inner_to_fullTrace_inner_m {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) {g : Fin s}
    (rc : RingCropData T hR arcChoice hN g) {v : ℕ}
    (hv : v ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts) :
    v ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))).verts := by
  rw [rc.hΓ_eq] at hv
  rcases hv with (⟨c, hc, hlc⟩ | ⟨idx, hd, hv'⟩) | ⟨z, hlz, hd⟩
  · obtain ⟨d, hd, hse⟩ := (T.posTrace_onCycle_iff _ c).mp ⟨c, hc, T.map.toMap.sameEdge_refl c⟩
    have hF := T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g)
    left; left
    rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hse with h | h | h | h
    · exact ⟨d, hd, h ▸ hlc⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hd
      exact ⟨_, List.getElem_mem _, (T.valid.lab_eq_of_sameVertex (hF.2.2.2 ⟨q, hq⟩)).symm.trans (h ▸ hlc)⟩
    · exact ⟨d, hd, (T.valid.lab_eq_of_sameVertex (T.map.toMap.sameVertex_t2 d)).trans (h ▸ hlc)⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hd
      have h1 : T.map.lab (T.map.t0 (T.map.t2 _)) = some v := h ▸ hlc
      rw [T.valid.1.t0_t2] at h1
      exact ⟨_, List.getElem_mem _, (T.valid.lab_eq_of_sameVertex (hF.2.2.2 ⟨q, hq⟩)).symm.trans
        ((T.valid.lab_eq_of_sameVertex (T.map.toMap.sameVertex_t2 _)).trans h1)⟩
  · exact Or.inl (Or.inr ⟨idx, (T.posTrace_sameFaceSide_iff _ _ _).mp hd, hv'⟩)
  · exact Or.inr ⟨z, hlz, (T.posTrace_sameFaceSide_iff _ _ _).mp hd⟩

private lemma pushRail_inter_outer_m {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) {g : Fin s}
    (rc : RingCropData T hR arcChoice hN g) {P : Path}
    (hP : P.IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n} {e | e < rc.S_g.graph.m})
    (hproper : ∀ v ∈ P.inner, v ∉ rc.S_g.sites) {v : ℕ}
    (hvP : v ∈ (rc.emb.pushPath P).verts) (hvO : v ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts) :
    v = rc.emb.vEmb P.first ∨ v = rc.emb.vEmb P.last := by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hvP
  have hvI : rc.emb.vEmb u ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts :=
    (rc.emb.hv_img _).mpr ⟨u, hP.2.2.2.1 u hu, rfl⟩
  have hΓg_cyc : T.map.IsCycle rc.Γ_g :=
    rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
  have hΓg_sep : T.SeparatesCenter rc.Γ_g := fun h =>
    hN.separates g ((T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ h))
  obtain ⟨_, _, hIO, _, _, _, _, _, _⟩ := T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep
  have hu_Ω : rc.emb.vEmb u ∈ rc.Ω_g := (rc.hΩ_track _).mpr (hIO ▸ ⟨hvI, hvO⟩)
  have hu_site : u ∈ rc.S_g.sites := by
    have hu_map : rc.emb.vEmb u ∈ rc.S_g.sites.map rc.emb.vEmb := by rwa [rc.emb.hsites]
    obtain ⟨u', hu', heq⟩ := List.mem_map.mp hu_map
    exact (rc.emb.hv_inj (rc.hS_g.2.2 u' hu') (hP.2.2.2.1 u hu) heq) ▸ hu'
  by_cases hf : u = P.first
  · exact Or.inl (congrArg rc.emb.vEmb hf)
  · by_cases hl : u = P.last
    · exact Or.inr (congrArg rc.emb.vEmb hl)
    · exact (hproper u ((Path.mem_inner_iff hP.2.1 hP.1 u).mpr ⟨hu, hf, hl⟩) hu_site).elim

private lemma glueArcMidToCycle_m {G : Graph} {V_C : Set ℕ} {arc Pmid' : Path}
    (ha_path : arc.IsPathIn G {v | v < G.n} {e | e < G.m})
    (ha_len2 : 2 ≤ arc.verts.length)
    (hp_path : Pmid'.IsPathIn G {v | v < G.n} {e | e < G.m})
    (hp_len2 : 2 ≤ Pmid'.verts.length)
    (hjoin0 : arc.last = Pmid'.first) (hjoin1 : Pmid'.last = arc.first)
    (ha_inC : ∀ v ∈ arc.verts, v ∈ V_C)
    (hp_Conly : ∀ v, v ∈ Pmid'.verts → v ∈ V_C → v = Pmid'.first ∨ v = Pmid'.last)
    (he_disj : Disjoint {e | e ∈ arc.edges} {e | e ∈ Pmid'.edges}) :
    let D := gluePathsToCycle [arc, Pmid']
    D.IsCycleIn G ∧
    (∀ v, v ∈ D.verts ↔ v ∈ arc.verts ∨ v ∈ Pmid'.verts) ∧
    (∀ e, e ∈ D.edges ↔ e ∈ arc.edges ∨ e ∈ Pmid'.edges) := by
  intro D
  have hdl_disj : Disjoint {v | v ∈ arc.verts.dropLast} {v | v ∈ Pmid'.verts.dropLast} := by
    rw [Set.disjoint_left]; intro v hv1 hv2
    have hv1_arc : v ∈ arc.verts := (List.dropLast_sublist _).subset hv1
    have hv1_ne_l : v ≠ arc.last := by
      obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.mp hv1
      rw [List.getElem_dropLast]
      have hdl_len : d < arc.verts.length - 1 := by simpa [List.length_dropLast] using hd
      intro heq; rw [path_last_eq_end' (by omega)] at heq
      have := (List.Nodup.getElem_inj_iff ha_path.2.1).mp heq; omega
    have hv2_m : v ∈ Pmid'.verts := (List.dropLast_sublist _).subset hv2
    have hv2_ne_l : v ≠ Pmid'.last := by
      obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.mp hv2
      rw [List.getElem_dropLast]
      have hdl_len : d < Pmid'.verts.length - 1 := by simpa [List.length_dropLast] using hd
      intro heq; rw [path_last_eq_end' (by omega)] at heq
      have := (List.Nodup.getElem_inj_iff hp_path.2.1).mp heq; omega
    rcases hp_Conly v hv2_m (ha_inC v hv1_arc) with hf | hl
    · exact hv1_ne_l (hf.trans hjoin0.symm)
    · exact hv2_ne_l hl
  obtain ⟨hcyc, hv_iff, he_iff⟩ := gluePathsToCycle_isCycleIn (segs := [arc, Pmid'])
    (by simp)
    (fun idx => by fin_cases idx; exact ha_path; exact hp_path)
    (fun idx => by fin_cases idx; exact ha_len2; exact hp_len2)
    (fun idx => by fin_cases idx; exact hjoin0; simpa using hjoin1)
    (fun a b hab => by fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | exact hdl_disj | exact hdl_disj.symm)
    (fun a b hab => by fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | exact he_disj | exact he_disj.symm)
  exact ⟨hcyc, fun v => by rw [hv_iff]; simp, fun e => by rw [he_iff]; simp⟩

private lemma sublist_of_strictMono_getElem_m {m : ℕ} {l : List ℕ} (f : Fin m → Fin l.length)
    (hf : StrictMono f) : (List.ofFn fun j => l[(f j).1]'(f j).2).Sublist l := by
  have hgen : ∀ (n : ℕ) (g : Fin n → Fin l.length), StrictMono g → ∀ (a : ℕ),
      (∀ j : Fin n, a ≤ (g j).1) → (List.ofFn g).Sublist ((List.finRange l.length).drop a) := by
    intro n; induction n with
    | zero => intro _ _ _ _; simp
    | succ n ih =>
      intro g hg a ha
      have h0 : a ≤ (g ⟨0, Nat.zero_lt_succ n⟩).1 := ha ⟨0, Nat.zero_lt_succ n⟩
      have hdrop1 := List.drop_sublist_drop_left (List.finRange l.length) h0
      have hcons : (List.finRange l.length).drop (g ⟨0, Nat.zero_lt_succ n⟩).1 =
          g ⟨0, Nat.zero_lt_succ n⟩ :: (List.finRange l.length).drop ((g ⟨0, Nat.zero_lt_succ n⟩).1 + 1) := by
        rw [List.drop_eq_getElem_cons (by simp)]; simp
      have htail := ih (fun j : Fin n => g j.succ) (fun x y hxy => hg (Fin.succ_lt_succ_iff.mpr hxy))
        ((g ⟨0, Nat.zero_lt_succ n⟩).1 + 1) (fun j => hg (Fin.mk_lt_mk.mpr (Nat.zero_lt_succ j.1)))
      rw [List.ofFn_succ]
      exact (List.Sublist.cons_cons _ htail).trans (hcons ▸ hdrop1)
  have hfin : (List.ofFn f).Sublist (List.finRange l.length) := by
    simpa using hgen m f hf 0 (fun _ => Nat.zero_le _)
  have hmap := hfin.map (fun idx : Fin l.length => l[idx.1]'idx.2)
  have hfl : (List.finRange l.length).map (fun idx : Fin l.length => l[idx.1]'idx.2) = l :=
    List.ext_getElem (by simp) (fun i _ _ => by simp)
  rw [hfl] at hmap
  simpa [List.map_ofFn, Function.comp_def] using hmap

private lemma gap_sublist_arcFwd_m {G : Graph} {Cori C : Cycle} (hCori : Cori.IsCycleIn G)
    (rot : ℕ) {qX qY : ℕ} (hqXY : qX < qY) (hqY : qY < Cori.verts.length)
    {K g1 : ℕ} (R_all : Fin K → Path) (lo hi : Fin K → ℕ)
    (hhi_lt : ∀ t₁ t₂ : Fin K, t₁ < t₂ → hi t₁ < lo t₂)
    (hcontact_iff : ∀ t : Fin K, ∀ v : ℕ, (v ∈ (R_all t).verts ∧ v ∈ C.verts) ↔
      ∃ q, lo t ≤ q ∧ q ≤ hi t ∧ ∃ hq : q < (Cori.verts.rotate rot).length,
        (Cori.verts.rotate rot)[q]'hq = v)
    (idxG1 : Fin g1 → Fin K) (hG1_mono : StrictMono idxG1)
    (hG1_lo : ∀ j, qX < lo (idxG1 j)) (hG1_hi : ∀ j, hi (idxG1 j) < qY)
    (w : Fin g1 → ℕ) (hw : ∀ j, w j ∈ (R_all (idxG1 j)).verts ∧ w j ∈ C.verts) :
    (List.ofFn w).Sublist (cycleArcPath Cori ((rot + qX) % Cori.verts.length) ((rot + qY) % Cori.verts.length)).verts := by
  classical
  let arc := cycleArcPath Cori ((rot + qX) % Cori.verts.length) ((rot + qY) % Cori.verts.length)
  have hL : 0 < Cori.verts.length := hCori.1
  obtain ⟨_, hsteps, hmod⟩ := rotArc_mod_fwd hL rot hqXY hqY
  have hlen : arc.verts.length = qY - qX + 1 := by simp [arc, cycleArcPath, hsteps]
  have hpos : ∀ j : Fin g1, ∃ d : Fin arc.verts.length,
      lo (idxG1 j) ≤ qX + d.1 ∧ qX + d.1 ≤ hi (idxG1 j) ∧ arc.verts[d.1]'d.2 = w j := by
    intro j
    obtain ⟨q, hq_lo, hq_hi, hq_lt, hq_eq⟩ := (hcontact_iff (idxG1 j) (w j)).mp (hw j)
    have h1 := hG1_lo j; have h2 := hG1_hi j
    refine ⟨⟨q - qX, by omega⟩, by dsimp only; omega, by dsimp only; omega, ?_⟩
    simp only [arc, cycleArcPath, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hL)]
    have hidx : ((rot + qX) % Cori.verts.length + (q - qX)) % Cori.verts.length = (rot + q) % Cori.verts.length := by
      rw [hmod (q - qX) (by omega), show qX + (q - qX) = q by omega]
    have hget : Cori.verts[((rot + qX) % Cori.verts.length + (q - qX)) % Cori.verts.length]'(Nat.mod_lt _ hL) =
        Cori.verts[(rot + q) % Cori.verts.length]'(Nat.mod_lt _ hL) := by congr 1
    rw [hget, ← hq_eq, List.getElem_rotate, Nat.add_comm q rot]
  let f : Fin g1 → Fin arc.verts.length := fun j => (hpos j).choose
  have hf_mono : StrictMono f := fun j₁ j₂ hj => by
    have h1 := (hpos j₁).choose_spec.2.1; have h2 := (hpos j₂).choose_spec.1
    have hlt := hhi_lt _ _ (hG1_mono hj)
    change (hpos j₁).choose.1 < (hpos j₂).choose.1; omega
  have heq : List.ofFn w = List.ofFn fun j => arc.verts[(f j).1]'(f j).2 :=
    List.ext_getElem (by simp) fun j hj1 _ => by
      simp only [List.getElem_ofFn]; exact (hpos ⟨j, by simpa using hj1⟩).choose_spec.2.2.symm
  exact heq ▸ sublist_of_strictMono_getElem_m f hf_mono

private lemma gap_sublist_arcWrap_m {G : Graph} {Cori C : Cycle} (hCori : Cori.IsCycleIn G)
    (rot : ℕ) {qX qY : ℕ} (hqXY : qX < qY) (hqY : qY < Cori.verts.length)
    {K g2 : ℕ} (R_all : Fin K → Path) (lo hi : Fin K → ℕ)
    (hhi_lt : ∀ t₁ t₂ : Fin K, t₁ < t₂ → hi t₁ < lo t₂)
    (hcontact_iff : ∀ t : Fin K, ∀ v : ℕ, (v ∈ (R_all t).verts ∧ v ∈ C.verts) ↔
      ∃ q, lo t ≤ q ∧ q ≤ hi t ∧ ∃ hq : q < (Cori.verts.rotate rot).length,
        (Cori.verts.rotate rot)[q]'hq = v)
    (idxG2 : Fin g2 → Fin K) (hG2_mono : StrictMono idxG2)
    (hG2_lo : ∀ j, qY < lo (idxG2 j))
    (w : Fin g2 → ℕ) (hw : ∀ j, w j ∈ (R_all (idxG2 j)).verts ∧ w j ∈ C.verts) :
    (List.ofFn w).Sublist (cycleArcPath Cori ((rot + qY) % Cori.verts.length) ((rot + qX) % Cori.verts.length)).verts := by
  classical
  let arc := cycleArcPath Cori ((rot + qY) % Cori.verts.length) ((rot + qX) % Cori.verts.length)
  have hL : 0 < Cori.verts.length := hCori.1
  obtain ⟨_, hsteps, hmod⟩ := rotArc_mod_wrap hL rot hqXY hqY
  have hlen : arc.verts.length = Cori.verts.length - (qY - qX) + 1 := by simp [arc, cycleArcPath, hsteps]
  have hpos : ∀ j : Fin g2, ∃ d : Fin arc.verts.length,
      lo (idxG2 j) ≤ qY + d.1 ∧ qY + d.1 ≤ hi (idxG2 j) ∧ arc.verts[d.1]'d.2 = w j := by
    intro j
    obtain ⟨q, hq_lo, hq_hi, hq_lt, hq_eq⟩ := (hcontact_iff (idxG2 j) (w j)).mp (hw j)
    have hq_ltL : q < Cori.verts.length := by rwa [List.length_rotate] at hq_lt
    have h1 := hG2_lo j
    refine ⟨⟨q - qY, by omega⟩, by dsimp only; omega, by dsimp only; omega, ?_⟩
    simp only [arc, cycleArcPath, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hL)]
    have hidx : ((rot + qY) % Cori.verts.length + (q - qY)) % Cori.verts.length = (rot + q) % Cori.verts.length := by
      rw [hmod (q - qY) (by omega), show qY + (q - qY) = q by omega, Nat.mod_eq_of_lt hq_ltL]
    have hget : Cori.verts[((rot + qY) % Cori.verts.length + (q - qY)) % Cori.verts.length]'(Nat.mod_lt _ hL) =
        Cori.verts[(rot + q) % Cori.verts.length]'(Nat.mod_lt _ hL) := by congr 1
    rw [hget, ← hq_eq, List.getElem_rotate, Nat.add_comm q rot]
  let f : Fin g2 → Fin arc.verts.length := fun j => (hpos j).choose
  have hf_mono : StrictMono f := fun j₁ j₂ hj => by
    have h1 := (hpos j₁).choose_spec.2.1; have h2 := (hpos j₂).choose_spec.1
    have hlt := hhi_lt _ _ (hG2_mono hj)
    change (hpos j₁).choose.1 < (hpos j₂).choose.1; omega
  have heq : List.ofFn w = List.ofFn fun j => arc.verts[(f j).1]'(f j).2 :=
    List.ext_getElem (by simp) fun j hj1 _ => by
      simp only [List.getElem_ofFn]; exact (hpos ⟨j, by simpa using hj1⟩).choose_spec.2.2.symm
  exact heq ▸ sublist_of_strictMono_getElem_m f hf_mono

public section

/-- **The middle of a path at cycle `r`** for the mixed band: the restricted radial prefixes need
only edge containment in `O(Γ_g).edges ∪ E_rect` and simple-path disjointness from
`rc.emb.pushPath P_sub`. -/
theorem railMiddleAtRing_mixed {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {g r : Fin s} (hgr : g < r) (rc : RingCropData T hR arcChoice hN g)
    (E_rect : Set ℕ)
    {Ra Rb : Path}
    (hRa : T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C Ra)
    (hRb : T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C Rb)
    (hdisj_ab : Disjoint {v | v ∈ Ra.verts} {v | v ∈ Rb.verts})
    {ba bb : ℕ} (hba : ba + 1 < Ra.verts.length) (hbb : bb + 1 < Rb.verts.length)
    (hba_Cg : Ra.verts[ba]'(Nat.lt_of_succ_lt hba) ∈ (C g).verts)
    (hbb_Cg : Rb.verts[bb]'(Nat.lt_of_succ_lt hbb) ∈ (C g).verts)
    (hba_E : ∀ e ∈ (Ra.subpath 0 ba).edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ E_rect)
    (hbb_E : ∀ e ∈ (Rb.subpath 0 bb).edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ E_rect)
    {P_sub : Path}
    (hP_path : P_sub.IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n} {e | e < rc.S_g.graph.m})
    (hP_first : rc.emb.vEmb P_sub.first = Ra.verts[ba]'(Nat.lt_of_succ_lt hba))
    (hP_last : rc.emb.vEmb P_sub.last = Rb.verts[bb]'(Nat.lt_of_succ_lt hbb))
    (hba_disj_Pm : ∀ v ∈ (Ra.subpath 0 ba).verts, v ∈ (rc.emb.pushPath P_sub).verts →
      v = Ra.verts[ba]'(Nat.lt_of_succ_lt hba))
    (hbb_disj_Pm : ∀ v ∈ (Rb.subpath 0 bb).verts, v ∈ (rc.emb.pushPath P_sub).verts →
      v = Rb.verts[bb]'(Nat.lt_of_succ_lt hbb)) :
    let Γ_r := T.fullTrace hR (hN.grounded r) (hN.avoids_center r)
    let Pm := rc.emb.pushPath P_sub
    ∃ (a1 b1 : ℕ) (ha1 : a1 < ba) (hb1 : b1 < bb),
      let P_mid := ((Ra.subpath a1 ba).append Pm).append (Rb.subpath b1 bb).reverse
      Ra.verts[a1]'(Nat.lt_trans ha1 (Nat.lt_of_succ_lt hba)) ∈ (C r).verts ∧
      Rb.verts[b1]'(Nat.lt_trans hb1 (Nat.lt_of_succ_lt hbb)) ∈ (C r).verts ∧
      P_mid.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      2 ≤ P_mid.verts.length ∧
      P_mid.first = Ra.verts[a1]'(Nat.lt_trans ha1 (Nat.lt_of_succ_lt hba)) ∧
      P_mid.last = Rb.verts[b1]'(Nat.lt_trans hb1 (Nat.lt_of_succ_lt hbb)) ∧
      (∀ v, v ∈ P_mid.verts ↔
        v ∈ (Ra.subpath a1 ba).verts ∨ v ∈ Pm.verts ∨ v ∈ (Rb.subpath b1 bb).verts) ∧
      (∀ v ∈ P_mid.verts, v ∈ (T.innerSubgraph arcChoice Γ_r).verts) ∧
      (∀ v ∈ P_mid.inner, v ∉ (C r).verts ∧ v ∉ (T.outerSubgraph arcChoice Γ_r).verts) ∧
      (∀ e ∈ P_mid.edges, e ∈ (T.innerSubgraph arcChoice Γ_r).edges ∧
        e ∉ (C r).edges ∧
        (e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ E_rect ∨ e ∈ Pm.edges)) := by
  intro Γ_r Pm
  have hΓr_cyc := T.fullTrace_isCycle hR (hN.grounded r) (hN.avoids_center r)
  have hΓr_sep := hN.separates r
  have hΓr_tr : T.trackNodes Γ_r ⊆ {v | v ∈ (C r).verts} :=
    T.trackNodes_fullTrace_subset hR (hN.grounded r) (hN.avoids_center r)
  have hmono_gr := hN.fullTrace_inner_mono arcChoice (le_of_lt hgr)
  have hpart_gr := T.lemma_10_3_part1 hR hCyl arcChoice hN hgr
  have hΓg_cyc : T.map.IsCycle rc.Γ_g :=
    rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
  have hΓg_sep : T.SeparatesCenter rc.Γ_g := fun h =>
    hN.separates g ((T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ h))
  have hlast_a : Ra.last ∈ (T.innerSubgraph arcChoice Γ_r).verts :=
    (hN.fullTrace_inner_mono arcChoice (show (⟨0, hs⟩ : Fin s) ≤ r from Nat.zero_le r.1)).1 hRa.1.2.2.1
  have hlast_b : Rb.last ∈ (T.innerSubgraph arcChoice Γ_r).verts :=
    (hN.fullTrace_inner_mono arcChoice (show (⟨0, hs⟩ : Fin s) ≤ r from Nat.zero_le r.1)).1 hRb.1.2.2.1
  obtain ⟨a0, a1, ha01, ha1_lt, ha_V, ha_E, _, _, _, ha_ge_I, ha_ge_Ie, ha_gt_notO, _, _⟩ :=
    T.orthogonal_ray_decomp hR hCyl arcChoice hΓr_cyc hΓr_sep hΓr_tr hRa.1.1 hRa.1.2.1 hlast_a (hRa.2 r)
  obtain ⟨b0, b1, hb01, hb1_lt, hb_V, hb_E, _, _, _, hb_ge_I, hb_ge_Ie, hb_gt_notO, _, _⟩ :=
    T.orthogonal_ray_decomp hR hCyl arcChoice hΓr_cyc hΓr_sep hΓr_tr hRb.1.1 hRb.1.2.1 hlast_b (hRb.2 r)
  have ha1_C : Ra.verts[a1]'ha1_lt ∈ (C r).verts := (ha_V ⟨a1, ha1_lt⟩).mpr ⟨ha01, le_rfl⟩
  have hb1_C : Rb.verts[b1]'hb1_lt ∈ (C r).verts := (hb_V ⟨b1, hb1_lt⟩).mpr ⟨hb01, le_rfl⟩
  have ha1_lt_ba : a1 < ba := by
    obtain ⟨g0, _, _, r1, hr01, hlt_rg, _, _, hg_V, hr_V, _, _⟩ :=
      T.lemma_10_3_part2_prefix hR hCyl arcChoice hs hN hRa hgr
    have hr1_lt : r1 < Ra.verts.length := by omega
    have ha1_eq : a1 = r1 := by
      have h1 := ((hr_V ⟨a1, ha1_lt⟩).mp ha1_C).2
      have h2 := ((ha_V ⟨r1, hr1_lt⟩).mp ((hr_V ⟨r1, hr1_lt⟩).mpr ⟨hr01, le_rfl⟩)).2
      dsimp only at h1 h2; omega
    have hba_ge : g0 ≤ ba := ((hg_V ⟨ba, Nat.lt_of_succ_lt hba⟩).mp hba_Cg).1
    omega
  have hb1_lt_bb : b1 < bb := by
    obtain ⟨g0, _, _, r1, hr01, hlt_rg, _, _, hg_V, hr_V, _, _⟩ :=
      T.lemma_10_3_part2_prefix hR hCyl arcChoice hs hN hRb hgr
    have hr1_lt : r1 < Rb.verts.length := by omega
    have hb1_eq : b1 = r1 := by
      have h1 := ((hr_V ⟨b1, hb1_lt⟩).mp hb1_C).2
      have h2 := ((hb_V ⟨r1, hr1_lt⟩).mp ((hr_V ⟨r1, hr1_lt⟩).mpr ⟨hr01, le_rfl⟩)).2
      dsimp only at h1 h2; omega
    have hbb_ge : g0 ≤ bb := ((hg_V ⟨bb, Nat.lt_of_succ_lt hbb⟩).mp hbb_Cg).1
    omega
  let Pa := Ra.subpath a1 ba
  let Pb0 := Rb.subpath b1 bb
  let Pb := Pb0.reverse
  let P_mid := (Pa.append Pm).append Pb
  have hPa := Path.subpath_isPathIn hRa.1.1 (le_of_lt ha1_lt_ba) (Nat.lt_of_succ_lt hba)
  have hPb0 := Path.subpath_isPathIn hRb.1.1 (le_of_lt hb1_lt_bb) (Nat.lt_of_succ_lt hbb)
  have hPb := Path.reverse_isPathIn hPb0
  have hPm_I := rc.emb.pushPath_isPathIn hP_path
  have hPm : Pm.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    ⟨hPm_I.1, hPm_I.2.1, hPm_I.2.2.1,
      fun v hv => (T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep).1.1 v (hPm_I.2.2.2.1 v hv),
      fun i => let ⟨hlt, _, hJ⟩ := hPm_I.2.2.2.2 i; ⟨hlt, hlt, hJ⟩⟩
  have hPa_f : Pa.first = Ra.verts[a1]'ha1_lt := Path.subpath_first (le_of_lt ha1_lt_ba) (Nat.lt_of_succ_lt hba)
  have hPa_l : Pa.last = Ra.verts[ba]'(Nat.lt_of_succ_lt hba) := Path.subpath_last (le_of_lt ha1_lt_ba) (Nat.lt_of_succ_lt hba)
  have hPb_f : Pb.first = Rb.verts[bb]'(Nat.lt_of_succ_lt hbb) :=
    (Path.reverse_first hPb0.1).trans (Path.subpath_last (le_of_lt hb1_lt_bb) (Nat.lt_of_succ_lt hbb))
  have hPb_l : Pb.last = Rb.verts[b1]'hb1_lt :=
    (Path.reverse_last hPb0.1).trans (Path.subpath_first (le_of_lt hb1_lt_bb) (Nat.lt_of_succ_lt hbb))
  have hPm_f : Pm.first = Ra.verts[ba]'(Nat.lt_of_succ_lt hba) := by
    cases hv : P_sub.verts with
    | nil => exact (hP_path.1 hv).elim
    | cons x xs => simpa [Pm, SocietyEmbed.pushPath, Path.first, hv] using hP_first
  have hPm_l : Pm.last = Rb.verts[bb]'(Nat.lt_of_succ_lt hbb) := by
    have hpos := List.length_pos_of_ne_nil hP_path.1
    have h1 : Pm.last = rc.emb.vEmb P_sub.last := by
      rw [path_last_eq_end' (by simp [Pm, SocietyEmbed.pushPath]; exact hpos), path_last_eq_end' hpos]
      simp [Pm, SocietyEmbed.pushPath]
    exact h1.trans hP_last
  have hPa_sub_pref : ∀ v ∈ Pa.verts, v ∈ (Ra.subpath 0 ba).verts := fun v hv => by
    obtain ⟨q, _, hq2, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (le_of_lt ha1_lt_ba) (Nat.lt_of_succ_lt hba) v).mp hv
    exact (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt hba) _).mpr ⟨q, Nat.zero_le q, hq2, hqlt, rfl⟩
  have hPb_sub_pref : ∀ v ∈ Pb.verts, v ∈ (Rb.subpath 0 bb).verts := fun v hv => by
    obtain ⟨q, _, hq2, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (le_of_lt hb1_lt_bb) (Nat.lt_of_succ_lt hbb) v).mp (List.mem_reverse.mp hv)
    exact (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt hbb) _).mpr ⟨q, Nat.zero_le q, hq2, hqlt, rfl⟩
  have hPa_sub_Ra : ∀ v ∈ Pa.verts, v ∈ Ra.verts := fun v hv => by
    obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (le_of_lt ha1_lt_ba) (Nat.lt_of_succ_lt hba) v).mp hv
    exact List.getElem_mem hqlt
  have hPb_sub_Rb : ∀ v ∈ Pb.verts, v ∈ Rb.verts := fun v hv => by
    obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (le_of_lt hb1_lt_bb) (Nat.lt_of_succ_lt hbb) v).mp (List.mem_reverse.mp hv)
    exact List.getElem_mem hqlt
  have hPaPm : (Pa.append Pm).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    Path.append_isPathIn hPa hPm (hPa_l.trans hPm_f.symm) fun v hva hvm =>
      (hba_disj_Pm v (hPa_sub_pref v hva) hvm).trans hPa_l.symm
  have hPaPm_l : (Pa.append Pm).last = Rb.verts[bb]'(Nat.lt_of_succ_lt hbb) :=
    (Path.append_last hPa.1 hPm.1 (hPa_l.trans hPm_f.symm)).trans hPm_l
  have hPmid : P_mid.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    Path.append_isPathIn hPaPm hPb (hPaPm_l.trans hPb_f.symm) fun v hv1 hv2 => by
      rcases (Path.mem_append_verts_iff hPa.1 hPm.1 (hPa_l.trans hPm_f.symm) v).mp hv1 with hva | hvm
      · exact (Set.disjoint_left.mp hdisj_ab (hPa_sub_Ra v hva) (hPb_sub_Rb v hv2)).elim
      · exact (hbb_disj_Pm v (hPb_sub_pref v hv2) hvm).trans hPaPm_l.symm
  have hPmid_f : P_mid.first = Ra.verts[a1]'ha1_lt :=
    (Path.append_first hPaPm.1).trans ((Path.append_first hPa.1).trans hPa_f)
  have hPmid_l : P_mid.last = Rb.verts[b1]'hb1_lt :=
    (Path.append_last hPaPm.1 hPb.1 (hPaPm_l.trans hPb_f.symm)).trans hPb_l
  have hPmid_v : ∀ v, v ∈ P_mid.verts ↔ v ∈ Pa.verts ∨ v ∈ Pm.verts ∨ v ∈ Pb0.verts := fun v => by
    rw [Path.mem_append_verts_iff hPaPm.1 hPb.1 (hPaPm_l.trans hPb_f.symm),
        Path.mem_append_verts_iff hPa.1 hPm.1 (hPa_l.trans hPm_f.symm)]
    simp only [Path.reverse, List.mem_reverse, or_assoc]
    exact Iff.rfl
  have hPmid_len2 : 2 ≤ P_mid.verts.length := by
    have hne : P_mid.first ≠ P_mid.last := fun heq =>
      Set.disjoint_left.mp hdisj_ab (List.getElem_mem ha1_lt) ((hPmid_f.symm.trans (heq.trans hPmid_l)) ▸ List.getElem_mem hb1_lt)
    by_contra hlt
    have hpos := List.length_pos_of_ne_nil hPmid.1
    apply hne; rw [path_first_eq_zero' hpos, path_last_eq_end' hpos]; congr 1; omega
  have hPmid_I : ∀ v ∈ P_mid.verts, v ∈ (T.innerSubgraph arcChoice Γ_r).verts := by
    intro v hv
    rcases (hPmid_v v).mp hv with h1 | h2 | h3
    · obtain ⟨q, hq1, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (le_of_lt ha1_lt_ba) (Nat.lt_of_succ_lt hba) v).mp h1
      exact ha_ge_I q hqlt hq1
    · exact hmono_gr.1 (posTrace_inner_to_fullTrace_inner_m T hR arcChoice hN rc (hPm_I.2.2.2.1 v h2))
    · obtain ⟨q, hq1, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (le_of_lt hb1_lt_bb) (Nat.lt_of_succ_lt hbb) v).mp h3
      exact hb_ge_I q hqlt hq1
  have hPmid_in : ∀ v ∈ P_mid.inner, v ∉ (C r).verts ∧ v ∉ (T.outerSubgraph arcChoice Γ_r).verts := by
    intro v hv
    obtain ⟨hv_m, hne_f, hne_l⟩ := (Path.mem_inner_iff hPmid.2.1 hPmid.1 v).mp hv
    rcases (hPmid_v v).mp hv_m with h1 | h2 | h3
    · obtain ⟨q, hq1, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (le_of_lt ha1_lt_ba) (Nat.lt_of_succ_lt hba) v).mp h1
      have hgt : a1 < q := lt_of_le_of_ne hq1 fun heq => hne_f (by rw [hPmid_f]; congr 1; exact heq.symm)
      exact ⟨fun hC => by have := ((ha_V ⟨q, hqlt⟩).mp hC).2; dsimp only at this; omega,
             ha_gt_notO q hqlt hgt⟩
    · have hIg : v ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))).verts :=
        posTrace_inner_to_fullTrace_inner_m T hR arcChoice hN rc (hPm_I.2.2.2.1 v h2)
      exact ⟨fun hC => Set.disjoint_left.mp hpart_gr.1 (Or.inl hIg) (Or.inr hC),
             fun hO => Set.disjoint_left.mp hpart_gr.1 (Or.inl hIg) (Or.inl hO)⟩
    · obtain ⟨q, hq1, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (le_of_lt hb1_lt_bb) (Nat.lt_of_succ_lt hbb) v).mp h3
      have hgt : b1 < q := lt_of_le_of_ne hq1 fun heq => hne_l (by rw [hPmid_l]; congr 1; exact heq.symm)
      exact ⟨fun hC => by have := ((hb_V ⟨q, hqlt⟩).mp hC).2; dsimp only at this; omega,
             hb_gt_notO q hqlt hgt⟩
  have hPmid_e : ∀ e ∈ P_mid.edges, e ∈ (T.innerSubgraph arcChoice Γ_r).edges ∧
      e ∉ (C r).edges ∧ (e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ E_rect ∨ e ∈ Pm.edges) := by
    intro e he
    simp only [P_mid, Pa, Pb, Pb0, Path.append, Path.reverse, List.mem_append, List.mem_reverse] at he
    have hELa := hRa.1.1.2.2.1
    have hELb := hRb.1.1.2.2.1
    rcases he with (he1 | he2) | he3
    · obtain ⟨q, hq1, hq2, hqlt, rfl⟩ := (Path.mem_subpath_edges_iff (le_of_lt ha1_lt_ba) (by omega) e).mp he1
      have he_pref : Ra.edges[q]'hqlt ∈ (Ra.subpath 0 ba).edges :=
        (Path.mem_subpath_edges_iff (Nat.zero_le _) (by omega) _).mpr ⟨q, Nat.zero_le q, hq2, hqlt, rfl⟩
      refine ⟨ha_ge_Ie q hqlt hq1, fun hCe => by have := ((ha_E ⟨q, hqlt⟩).mp hCe).2; dsimp only at this; omega, ?_⟩
      rcases hba_E _ he_pref with hO | hR'
      · exact Or.inl hO
      · exact Or.inr (Or.inl hR')
    · have he_Ig : e ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))).edges := by
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he2
        have hI := (hPm_I.2.2.2.2 ⟨idx, hidx⟩).2.1
        rcases hI with ⟨c, hd, hm⟩
        exact ⟨c, (T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ hd), hm⟩
      exact ⟨hmono_gr.2 he_Ig, fun hCe => Set.disjoint_left.mp hpart_gr.2 (Or.inl he_Ig) (Or.inr hCe), Or.inr (Or.inr he2)⟩
    · obtain ⟨q, hq1, hq2, hqlt, rfl⟩ := (Path.mem_subpath_edges_iff (le_of_lt hb1_lt_bb) (by omega) e).mp he3
      have he_pref : Rb.edges[q]'hqlt ∈ (Rb.subpath 0 bb).edges :=
        (Path.mem_subpath_edges_iff (Nat.zero_le _) (by omega) _).mpr ⟨q, Nat.zero_le q, hq2, hqlt, rfl⟩
      refine ⟨hb_ge_Ie q hqlt hq1, fun hCe => by have := ((hb_E ⟨q, hqlt⟩).mp hCe).2; dsimp only at this; omega, ?_⟩
      rcases hbb_E _ he_pref with hO | hR'
      · exact Or.inl hO
      · exact Or.inr (Or.inl hR')
  exact ⟨a1, b1, ha1_lt_ba, hb1_lt_bb, ha1_C, hb1_C, hPmid, hPmid_len2, hPmid_f, hPmid_l,
    hPmid_v, hPmid_I, hPmid_in, hPmid_e⟩

/-- Glues `segX.reverse ++ arc ++ segY` into a mixed-edge simple path `Pout` from `segX.last` to
`segY.last`, recording the `E_O` anchor edge `t_O := segX.edges.length` (the first edge of `arc`)
and the exact pre/post `Ω_set` split (`inX'` before/at `t_O`, `inY'` strictly after `t_O`). -/
theorem planarOuterSplit_mixed {G : Graph} {E_O E_R V_C Ω_set inX' inY' : Set ℕ}
    {D : Cycle} {Pmid segX arc segY pushR : Path}
    (hX : segX.IsPathIn G {v | v < G.n} {e | e < G.m})
    (hA : arc.IsPathIn G {v | v < G.n} {e | e < G.m})
    (hY : segY.IsPathIn G {v | v < G.n} {e | e < G.m})
    (hA_len2 : 2 ≤ arc.verts.length)
    (hX_E : ∀ e ∈ segX.edges, e ∈ E_O ∨ e ∈ E_R)
    (hA_E : ∀ e ∈ arc.edges, e ∈ E_O)
    (hY_E : ∀ e ∈ segY.edges, e ∈ E_O ∨ e ∈ E_R)
    (hX_Ω : ∀ v ∈ segX.verts, v ∈ Ω_set → v ∈ inX')
    (hY_Ω : ∀ v ∈ segY.verts, v ∈ Ω_set → v ∈ inY')
    (hA_miss_Ω : ∀ v ∈ arc.verts, v ∉ Ω_set)
    (hX_f : segX.first = arc.first) (hY_f : segY.first = arc.last)
    (hXY_disj : Disjoint {v | v ∈ segX.verts} {v | v ∈ segY.verts})
    (hA_in_C : ∀ v ∈ arc.verts, v ∈ V_C)
    (hPmid_f : Pmid.first = arc.first) (hPmid_l : Pmid.last = arc.last)
    (hPmid_v : ∀ v, v ∈ Pmid.verts ↔ v ∈ segX.verts ∨ v ∈ pushR.verts ∨ v ∈ segY.verts)
    (hPmid_e : ∀ e, e ∈ Pmid.edges ↔ e ∈ segX.edges ∨ e ∈ pushR.edges ∨ e ∈ segY.edges)
    (hPmid_C_only : ∀ v, v ∈ Pmid.verts → v ∈ V_C → v = Pmid.first ∨ v = Pmid.last)
    (hD_v : ∀ v, v ∈ D.verts ↔ v ∈ arc.verts ∨ v ∈ Pmid.verts)
    (hD_e : ∀ e, e ∈ D.edges ↔ e ∈ arc.edges ∨ e ∈ Pmid.edges)
    (hX_push : ∀ v ∈ segX.verts, v ∈ pushR.verts → v = segX.last)
    (hY_push : ∀ v ∈ segY.verts, v ∈ pushR.verts → v = segY.last)
    (hA_push : ∀ v ∈ arc.verts, v ∉ pushR.verts) :
    let Pout := segX.reverse.append (arc.append segY)
    Pout.IsPathIn G {v | v < G.n} {e | e < G.m} ∧
    2 ≤ Pout.verts.length ∧
    Pout.first = segX.last ∧
    Pout.last = segY.last ∧
    (∀ e ∈ Pout.edges, e ∈ E_O ∨ e ∈ E_R) ∧
    (∀ v, v ∈ D.verts ↔ v ∈ Pout.verts ∨ v ∈ pushR.verts) ∧
    (∀ e, e ∈ D.edges ↔ e ∈ Pout.edges ∨ e ∈ pushR.edges) ∧
    (∀ v, v ∈ Pout.verts → v ∈ pushR.verts → v = Pout.first ∨ v = Pout.last) ∧
    arc.verts.Sublist Pout.verts ∧
    ∃ t_O : Fin Pout.edges.length,
      Pout.edges[t_O] ∈ E_O ∧
      (∀ j, j ≤ t_O.1 → ∀ hj : j < Pout.verts.length, Pout.verts[j]'hj ∈ Ω_set → Pout.verts[j]'hj ∈ inX') ∧
      (∀ j, t_O.1 < j → ∀ hj : j < Pout.verts.length, Pout.verts[j]'hj ∈ Ω_set → Pout.verts[j]'hj ∈ inY') := by
  intro Pout
  have hXA_inter : ∀ v, v ∈ segX.verts → v ∈ arc.verts → v = arc.first := fun v hvX hvA => by
    rcases hPmid_C_only v ((hPmid_v v).mpr (Or.inl hvX)) (hA_in_C v hvA) with hf | hl
    · exact hf.trans hPmid_f
    · exact (Set.disjoint_left.mp hXY_disj hvX (hl.symm ▸ hPmid_l.symm ▸ hY_f ▸ path_first_mem' hY.1)).elim
  have hYA_inter : ∀ v, v ∈ segY.verts → v ∈ arc.verts → v = arc.last := fun v hvY hvA => by
    rcases hPmid_C_only v ((hPmid_v v).mpr (Or.inr (Or.inr hvY))) (hA_in_C v hvA) with hf | hl
    · exact (Set.disjoint_left.mp hXY_disj (hf.symm ▸ hPmid_f.symm ▸ hX_f ▸ path_first_mem' hX.1) hvY).elim
    · exact hl.trans hPmid_l
  have hAY := Path.append_isPathIn hA hY hY_f.symm (fun v hvA hvY => hYA_inter v hvY hvA)
  have hAY_f : (arc.append segY).first = arc.first := Path.append_first hA.1
  have hAY_l : (arc.append segY).last = segY.last := Path.append_last hA.1 hY.1 hY_f.symm
  have hAY_v := Path.mem_append_verts_iff hA.1 hY.1 hY_f.symm
  have hXr := Path.reverse_isPathIn hX
  have hXr_f : segX.reverse.first = segX.last := Path.reverse_first hX.1
  have hXr_l : segX.reverse.last = arc.first := (Path.reverse_last hX.1).trans hX_f
  have hPout : Pout.IsPathIn G {v | v < G.n} {e | e < G.m} :=
    Path.append_isPathIn hXr hAY (hXr_l.trans hAY_f.symm) fun v hvXr hvAY => by
      have hvX : v ∈ segX.verts := List.mem_reverse.mp hvXr
      rcases (hAY_v v).mp hvAY with hvA | hvY
      · exact (hXA_inter v hvX hvA).trans hXr_l.symm
      · exact (Set.disjoint_left.mp hXY_disj hvX hvY).elim
  have hPout_f : Pout.first = segX.last := (Path.append_first hXr.1).trans hXr_f
  have hPout_l : Pout.last = segY.last := (Path.append_last hXr.1 hAY.1 (hXr_l.trans hAY_f.symm)).trans hAY_l
  have hPout_v : ∀ v, v ∈ Pout.verts ↔ v ∈ segX.verts ∨ v ∈ arc.verts ∨ v ∈ segY.verts := fun v => by
    rw [Path.mem_append_verts_iff hXr.1 hAY.1 (hXr_l.trans hAY_f.symm), hAY_v v]; simp [Path.reverse]
  have hPout_e : ∀ e, e ∈ Pout.edges ↔ e ∈ segX.edges ∨ e ∈ arc.edges ∨ e ∈ segY.edges := fun e => by
    simp only [Pout, Path.append, Path.reverse, List.mem_append, List.mem_reverse]
  have hPout_len2 : 2 ≤ Pout.verts.length := by
    have hne : Pout.first ≠ Pout.last := by
      rw [hPout_f, hPout_l]
      exact fun heq => Set.disjoint_left.mp hXY_disj (path_last_mem' hX.1) (heq ▸ path_last_mem' hY.1)
    by_contra hlt
    have hpos := List.length_pos_of_ne_nil hPout.1
    apply hne; rw [path_first_eq_zero' hpos, path_last_eq_end' hpos]; congr 1; omega
  have harc_sub : arc.verts.Sublist Pout.verts := by
    have hsub1 : arc.verts.Sublist (arc.append segY).verts := List.sublist_append_left _ _
    have hsub2 : (arc.append segY).verts.Sublist Pout.verts := by
      have hxr_eq : segX.reverse.verts = segX.reverse.verts.dropLast ++ [segX.reverse.last] := by
        have h1 := List.dropLast_append_getLast hXr.1
        have h2 : segX.reverse.verts.getLast hXr.1 = segX.reverse.last := by
          unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hXr.1]; rfl
        rw [← h2]; exact h1.symm
      have hay_eq : (arc.append segY).verts = (arc.append segY).first :: (arc.append segY).verts.tail := by
        cases h : (arc.append segY).verts with
        | nil => exact (hAY.1 h).elim
        | cons x xs => simp [Path.first, h]
      change (arc.append segY).verts.Sublist (segX.reverse.verts ++ (arc.append segY).verts.tail)
      rw [hxr_eq, List.append_assoc, List.singleton_append, hXr_l.trans hAY_f.symm, ← hay_eq]
      exact List.sublist_append_right _ _
    exact hsub1.trans hsub2
  have hA_epos : 0 < arc.edges.length := by have := hA.2.2.1; omega
  have htO_lt : segX.edges.length < Pout.edges.length := by
    simp only [Pout, Path.append, Path.reverse, List.length_append, List.length_reverse]; omega
  refine ⟨hPout, hPout_len2, hPout_f, hPout_l,
    fun e he => by
      rcases (hPout_e e).mp he with h1 | h2 | h3
      · exact hX_E e h1
      · exact Or.inl (hA_E e h2)
      · exact hY_E e h3,
    fun v => by
      rw [hD_v v, hPmid_v v, hPout_v v]
      exact ⟨fun h => by rcases h with hA | hX | hR | hY; exact Or.inl (Or.inr (Or.inl hA)); exact Or.inl (Or.inl hX); exact Or.inr hR; exact Or.inl (Or.inr (Or.inr hY)),
             fun h => by rcases h with (hX | hA | hY) | hR; exact Or.inr (Or.inl hX); exact Or.inl hA; exact Or.inr (Or.inr (Or.inr hY)); exact Or.inr (Or.inr (Or.inl hR))⟩,
    fun e => by
      rw [hD_e e, hPmid_e e, hPout_e e]
      exact ⟨fun h => by rcases h with hA | hX | hR | hY; exact Or.inl (Or.inr (Or.inl hA)); exact Or.inl (Or.inl hX); exact Or.inr hR; exact Or.inl (Or.inr (Or.inr hY)),
             fun h => by rcases h with (hX | hA | hY) | hR; exact Or.inr (Or.inl hX); exact Or.inl hA; exact Or.inr (Or.inr (Or.inr hY)); exact Or.inr (Or.inr (Or.inl hR))⟩,
    fun v hv1 hv2 => by
      rw [hPout_f, hPout_l]
      rcases (hPout_v v).mp hv1 with h1 | h2 | h3
      · exact Or.inl (hX_push v h1 hv2)
      · exact (hA_push v h2 hv2).elim
      · exact Or.inr (hY_push v h3 hv2),
    harc_sub, ⟨segX.edges.length, htO_lt⟩, ?_, ?_, ?_⟩
  · have htO_lt' : segX.edges.length < (segX.edges.reverse ++ (arc.edges ++ segY.edges)).length := htO_lt
    change (segX.edges.reverse ++ (arc.edges ++ segY.edges))[segX.edges.length]'htO_lt' ∈ E_O
    rw [List.getElem_append_right (by rw [List.length_reverse]),
        List.getElem_append_left (by rw [List.length_reverse]; omega)]
    exact hA_E _ (List.getElem_mem _)
  · intro j hj hj_lt hvΩ
    dsimp only at hj
    have hj_Xr : j < segX.reverse.verts.length := by
      have := hX.2.2.1; simp only [Path.reverse, List.length_reverse]; omega
    have hget : Pout.verts[j]'hj_lt = segX.reverse.verts[j]'hj_Xr := by
      change (segX.reverse.verts ++ (arc.append segY).verts.tail)[j]'hj_lt = _
      exact List.getElem_append_left hj_Xr
    have hvX : Pout.verts[j]'hj_lt ∈ segX.verts :=
      List.mem_reverse.mp (hget ▸ List.getElem_mem hj_Xr)
    exact hX_Ω _ hvX hvΩ
  · intro j hj hj_lt hvΩ
    dsimp only at hj
    have hge_Xr : segX.reverse.verts.length ≤ j := by
      have := hX.2.2.1; simp only [Path.reverse, List.length_reverse]; omega
    have hget : Pout.verts[j]'hj_lt = (arc.append segY).verts.tail[j - segX.reverse.verts.length]'(by
        have hlen_p : Pout.verts.length = segX.reverse.verts.length + (arc.append segY).verts.tail.length :=
          List.length_append
        omega) := by
      change (segX.reverse.verts ++ (arc.append segY).verts.tail)[j]'hj_lt = _
      exact List.getElem_append_right hge_Xr
    have hvAY : Pout.verts[j]'hj_lt ∈ (arc.append segY).verts :=
      (List.tail_sublist _).subset (hget ▸ List.getElem_mem _)
    rcases (hAY_v _).mp hvAY with hvA | hvY
    · exact (hA_miss_Ω _ hvA hvΩ).elim
    · exact hY_Ω _ hvY hvΩ

/-! ## 2. Bundled planar mixed-band face-cycle builder -/

/-- Bundled output in the original graph of `buildPlanarFaceCycles_mixed` for a planar band (`AA^R`,
Lemma 10.7): the `3n + 2` nested face cycles `D1, D2` around openings 1 and 2, trimmed gap radial
paths `fg1, fg2`, mixed-edge outer-arc complements `Pout1, Pout2` with `O(Γ_g)` anchor edges
`tO1, tO2`, and all ring/rail/gap containment and disjointness properties. -/
structure PlanarMixedCyclesOut {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s n : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {g : Fin s} (hg_room : g.1 + 3 * n + 3 < s)
    (rc : RingCropData T hR arcChoice hN g)
    (radX radY : Fin (8 * n) → Path) (bx by_ : Fin (8 * n) → ℕ)
    (hbx : ∀ k, bx k + 1 < (radX k).verts.length)
    (hby : ∀ k, by_ k + 1 < (radY k).verts.length)
    (railSub : Fin (8 * n) → Path) (E_rect inX' inY' : Set ℕ)
    {g1 g2 : ℕ} (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path) where
  D1 : Fin (3 * n + 2) → Cycle
  D2 : Fin (3 * n + 2) → Cycle
  fg1 : Fin g1 → ℕ
  fg2 : Fin g2 → ℕ
  hfg1 : ∀ j, fg1 j < (radG1 j).verts.length
  hfg2 : ∀ j, fg2 j < (radG2 j).verts.length
  hD_cyc : ∀ i : Fin (3 * n + 2), (D1 i).IsCycleIn S.graph ∧ (D2 i).IsCycleIn S.graph
  hD_E : ∀ i : Fin (3 * n + 2),
    (∀ e ∈ (D1 i).edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ E_rect) ∧
    (∀ e ∈ (D2 i).edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ E_rect)
  hD_parts : ∀ i : Fin (3 * n + 2),
    (∀ v ∈ (D1 i).verts, v ∈ (C ⟨g.1 + 1 + i.1, by have := i.2; omega⟩).verts ∨
      v ∈ ((((radX ⟨8 * n - 3 - i.1, by omega⟩).subpath 0 (bx ⟨8 * n - 3 - i.1, by omega⟩)).append
        (rc.emb.pushPath (railSub ⟨8 * n - 3 - i.1, by omega⟩))).append
        ((radY ⟨8 * n - 3 - i.1, by omega⟩).subpath 0 (by_ ⟨8 * n - 3 - i.1, by omega⟩)).reverse).verts) ∧
    (∀ v ∈ (D2 i).verts, v ∈ (C ⟨g.1 + 1 + i.1, by have := i.2; omega⟩).verts ∨
      v ∈ ((((radX ⟨2 + i.1, by omega⟩).subpath 0 (bx ⟨2 + i.1, by omega⟩)).append
        (rc.emb.pushPath (railSub ⟨2 + i.1, by omega⟩))).append
        ((radY ⟨2 + i.1, by omega⟩).subpath 0 (by_ ⟨2 + i.1, by omega⟩)).reverse).verts)
  hD_enc : ∀ i : Fin (3 * n + 2),
    let r_next : Fin s := ⟨g.1 + 2 + i.1, by have := i.2; omega⟩
    (∀ v ∈ (D1 i).verts, v ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r_next) (hN.avoids_center r_next))).verts) ∧
    (∀ v ∈ (D2 i).verts, v ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r_next) (hN.avoids_center r_next))).verts)
  hD_disj : ∀ i j : Fin (3 * n + 2), i ≠ j →
    Disjoint {v | v ∈ (D1 i).verts} {v | v ∈ (D1 j).verts} ∧
    Disjoint {v | v ∈ (D2 i).verts} {v | v ∈ (D2 j).verts}
  hD12_disj : ∀ i j : Fin (3 * n + 2), Disjoint {v | v ∈ (D1 i).verts} {v | v ∈ (D2 j).verts}
  hmid_D : ∀ (m : Fin n) (i : Fin (3 * n + 2)),
    let fullM := (((radX ⟨3 * n + 4 + m.1, by omega⟩).subpath 0 (bx ⟨3 * n + 4 + m.1, by omega⟩)).append
      (rc.emb.pushPath (railSub ⟨3 * n + 4 + m.1, by omega⟩))).append
      ((radY ⟨3 * n + 4 + m.1, by omega⟩).subpath 0 (by_ ⟨3 * n + 4 + m.1, by omega⟩)).reverse
    Disjoint {v | v ∈ fullM.verts} {v | v ∈ (D1 i).verts} ∧
    Disjoint {v | v ∈ fullM.verts} {v | v ∈ (D2 i).verts}
  hmid_G : ∀ m : Fin n,
    let fullM := (((radX ⟨3 * n + 4 + m.1, by omega⟩).subpath 0 (bx ⟨3 * n + 4 + m.1, by omega⟩)).append
      (rc.emb.pushPath (railSub ⟨3 * n + 4 + m.1, by omega⟩))).append
      ((radY ⟨3 * n + 4 + m.1, by omega⟩).subpath 0 (by_ ⟨3 * n + 4 + m.1, by omega⟩)).reverse
    (∀ j : Fin g1, Disjoint {v | v ∈ fullM.verts} {v | v ∈ ((radG1 j).subpath 0 (fg1 j)).verts}) ∧
    (∀ j : Fin g2, Disjoint {v | v ∈ fullM.verts} {v | v ∈ ((radG2 j).subpath 0 (fg2 j)).verts})
  hG1_trim : ∀ j : Fin g1,
    let Pout := (radG1 j).subpath 0 (fg1 j)
    (radG1 j).verts[fg1 j]'(hfg1 j) ∈ rc.Ω_g ∧
    (radG1 j).verts[fg1 j]'(hfg1 j) ∈ (C g).verts ∧
    (∀ t (ht : t < fg1 j), (radG1 j).verts[t]'(Nat.lt_trans ht (hfg1 j)) ∉ rc.Ω_g) ∧
    Pout.IsPathIn S.graph (T.outerSubgraph arcChoice rc.Γ_g).verts (T.outerSubgraph arcChoice rc.Γ_g).edges ∧
    (∀ i : Fin (3 * n + 2),
      IsOrthogonalToCycle Pout (D1 i) ∧
      (∀ v, (v ∈ Pout.verts ∧ v ∈ (D1 i).verts) ↔
        (v ∈ (radG1 j).verts ∧ v ∈ (C ⟨g.1 + 1 + i.1, by have := i.2; omega⟩).verts)) ∧
      Disjoint {v | v ∈ Pout.verts} {v | v ∈ (D2 i).verts})
  hG2_trim : ∀ j : Fin g2,
    let Pout := (radG2 j).subpath 0 (fg2 j)
    (radG2 j).verts[fg2 j]'(hfg2 j) ∈ rc.Ω_g ∧
    (radG2 j).verts[fg2 j]'(hfg2 j) ∈ (C g).verts ∧
    (∀ t (ht : t < fg2 j), (radG2 j).verts[t]'(Nat.lt_trans ht (hfg2 j)) ∉ rc.Ω_g) ∧
    Pout.IsPathIn S.graph (T.outerSubgraph arcChoice rc.Γ_g).verts (T.outerSubgraph arcChoice rc.Γ_g).edges ∧
    (∀ i : Fin (3 * n + 2),
      IsOrthogonalToCycle Pout (D2 i) ∧
      (∀ v, (v ∈ Pout.verts ∧ v ∈ (D2 i).verts) ↔
        (v ∈ (radG2 j).verts ∧ v ∈ (C ⟨g.1 + 1 + i.1, by have := i.2; omega⟩).verts)) ∧
      Disjoint {v | v ∈ Pout.verts} {v | v ∈ (D1 i).verts})
  Pout1 : Fin (3 * n + 2) → Path
  Pout2 : Fin (3 * n + 2) → Path
  hPout1 : ∀ i : Fin (3 * n + 2),
    let kR : Fin (8 * n) := ⟨8 * n - 3 - i.1, by omega⟩
    (Pout1 i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
    2 ≤ (Pout1 i).verts.length ∧
    (∀ e ∈ (Pout1 i).edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ E_rect) ∧
    (Pout1 i).first = (radX kR).verts[bx kR]'(Nat.lt_of_succ_lt (hbx kR)) ∧
    (Pout1 i).last = (radY kR).verts[by_ kR]'(Nat.lt_of_succ_lt (hby kR)) ∧
    (∀ v, v ∈ (D1 i).verts ↔ v ∈ (Pout1 i).verts ∨ v ∈ (rc.emb.pushPath (railSub kR)).verts) ∧
    (∀ e, e ∈ (D1 i).edges ↔ e ∈ (Pout1 i).edges ∨ e ∈ (rc.emb.pushPath (railSub kR)).edges) ∧
    (∀ v, v ∈ (Pout1 i).verts → v ∈ (rc.emb.pushPath (railSub kR)).verts → v = (Pout1 i).first ∨ v = (Pout1 i).last) ∧
    (∀ w : Fin g1 → ℕ, (∀ j, w j ∈ ((radG1 j).subpath 0 (fg1 j)).verts ∧ w j ∈ (D1 i).verts) →
      (List.ofFn w).Sublist (Pout1 i).verts) ∧
    (∃ t_O : Fin (Pout1 i).edges.length,
      (Pout1 i).edges[t_O] ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∧
      (∀ j, j ≤ t_O.1 → ∀ hj : j < (Pout1 i).verts.length, (Pout1 i).verts[j]'hj ∈ rc.Ω_g → (Pout1 i).verts[j]'hj ∈ inX') ∧
      (∀ j, t_O.1 < j → ∀ hj : j < (Pout1 i).verts.length, (Pout1 i).verts[j]'hj ∈ rc.Ω_g → (Pout1 i).verts[j]'hj ∈ inY'))
  hPout2 : ∀ i : Fin (3 * n + 2),
    let kL : Fin (8 * n) := ⟨2 + i.1, by omega⟩
    (Pout2 i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
    2 ≤ (Pout2 i).verts.length ∧
    (∀ e ∈ (Pout2 i).edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ E_rect) ∧
    (Pout2 i).first = (radX kL).verts[bx kL]'(Nat.lt_of_succ_lt (hbx kL)) ∧
    (Pout2 i).last = (radY kL).verts[by_ kL]'(Nat.lt_of_succ_lt (hby kL)) ∧
    (∀ v, v ∈ (D2 i).verts ↔ v ∈ (Pout2 i).verts ∨ v ∈ (rc.emb.pushPath (railSub kL)).verts) ∧
    (∀ e, e ∈ (D2 i).edges ↔ e ∈ (Pout2 i).edges ∨ e ∈ (rc.emb.pushPath (railSub kL)).edges) ∧
    (∀ v, v ∈ (Pout2 i).verts → v ∈ (rc.emb.pushPath (railSub kL)).verts → v = (Pout2 i).first ∨ v = (Pout2 i).last) ∧
    (∀ w : Fin g2 → ℕ, (∀ j, w j ∈ ((radG2 j).subpath 0 (fg2 j)).verts ∧ w j ∈ (D2 i).verts) →
      (List.ofFn w).reverse.Sublist (Pout2 i).verts) ∧
    (∃ t_O : Fin (Pout2 i).edges.length,
      (Pout2 i).edges[t_O] ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∧
      (∀ j, j ≤ t_O.1 → ∀ hj : j < (Pout2 i).verts.length, (Pout2 i).verts[j]'hj ∈ rc.Ω_g → (Pout2 i).verts[j]'hj ∈ inX') ∧
      (∀ j, t_O.1 < j → ∀ hj : j < (Pout2 i).verts.length, (Pout2 i).verts[j]'hj ∈ rc.Ω_g → (Pout2 i).verts[j]'hj ∈ inY'))
  hfull_miss1 : ∀ (i : Fin (3 * n + 2)) (k : Fin (8 * n)), k.1 < 8 * n - 3 - i.1 →
    let fullK := (((radX k).subpath 0 (bx k)).append (rc.emb.pushPath (railSub k))).append ((radY k).subpath 0 (by_ k)).reverse
    Disjoint {v | v ∈ fullK.verts} {v | v ∈ (D1 i).verts}
  hfull_miss2 : ∀ (i : Fin (3 * n + 2)) (k : Fin (8 * n)), 2 + i.1 < k.1 →
    let fullK := (((radX k).subpath 0 (bx k)).append (rc.emb.pushPath (railSub k))).append ((radY k).subpath 0 (by_ k)).reverse
    Disjoint {v | v ∈ fullK.verts} {v | v ∈ (D2 i).verts}
  hD_miss_next : ∀ i : Fin (3 * n + 2),
    Disjoint {v | v ∈ (D1 i).verts} {v | v ∈ (C ⟨g.1 + 2 + i.1, by have := i.2; omega⟩).verts} ∧
    Disjoint {v | v ∈ (D2 i).verts} {v | v ∈ (C ⟨g.1 + 2 + i.1, by have := i.2; omega⟩).verts}

/-- Extra witness data from `buildPlanarFaceCycles_mixed_detData` exposing the underlying
last-contact indices `a1`/`b1`, oriented ring arcs `arc1`/`arc2`, cycle-gluing identities,
and gap-order sublist bounds on `D1`/`D2`. -/
structure PlanarMixedCyclesDetData {S : Society} {R : Rendition} (T : TracedMap S R)
    {hR : R.IsRendition S} (arcChoice : Fin R.cells.length → Bool)
    {s n : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {g : Fin s} (hg_room : g.1 + 3 * n + 3 < s)
    (rc : RingCropData T hR arcChoice hN g)
    (radX radY : Fin (8 * n) → Path)
    (bx by_ : Fin (8 * n) → ℕ)
    (hbx : ∀ k, bx k + 1 < (radX k).verts.length)
    (hby : ∀ k, by_ k + 1 < (radY k).verts.length)
    (railSub : Fin (8 * n) → Path)
    (E_rect inX' inY' : Set ℕ)
    {g1 g2 : ℕ} (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path) where
  out : PlanarMixedCyclesOut T hR arcChoice hn hs hN hg_room rc radX radY bx by_ hbx hby
    railSub E_rect inX' inY' radG1 radG2
  a1 : Fin (3 * n + 2) → Fin (8 * n) → ℕ
  b1 : Fin (3 * n + 2) → Fin (8 * n) → ℕ
  ha1_lt : ∀ i k, a1 i k < bx k
  hb1_lt : ∀ i k, b1 i k < by_ k
  ha1_C : ∀ i k, (radX k).verts[a1 i k]'(Nat.lt_trans (ha1_lt i k) (Nat.lt_of_succ_lt (hbx k))) ∈
    (C ⟨g.1 + 1 + i.1, by have := i.2; omega⟩).verts
  hb1_C : ∀ i k, (radY k).verts[b1 i k]'(Nat.lt_trans (hb1_lt i k) (Nat.lt_of_succ_lt (hby k))) ∈
    (C ⟨g.1 + 1 + i.1, by have := i.2; omega⟩).verts
  hPmid_e : ∀ i k e,
    e ∈ ((((radX k).subpath (a1 i k) (bx k)).append (rc.emb.pushPath (railSub k))).append
      ((radY k).subpath (b1 i k) (by_ k)).reverse).edges →
    e ∉ (C ⟨g.1 + 1 + i.1, by have := i.2; omega⟩).edges
  arc1 : Fin (3 * n + 2) → Path
  arc2 : Fin (3 * n + 2) → Path
  hD1_eq : ∀ i,
    let kR : Fin (8 * n) := ⟨8 * n - 3 - i.1, by omega⟩
    let PmidR := (((radX kR).subpath (a1 i kR) (bx kR)).append (rc.emb.pushPath (railSub kR))).append
      ((radY kR).subpath (b1 i kR) (by_ kR)).reverse
    out.D1 i = gluePathsToCycle [arc1 i, PmidR.reverse]
  hD2_eq : ∀ i,
    let kL : Fin (8 * n) := ⟨2 + i.1, by omega⟩
    let PmidL := (((radX kL).subpath (a1 i kL) (bx kL)).append (rc.emb.pushPath (railSub kL))).append
      ((radY kL).subpath (b1 i kL) (by_ kL)).reverse
    out.D2 i = gluePathsToCycle [arc2 i, PmidL]
  harc1_path : ∀ i, (arc1 i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m}
  harc1_first : ∀ i,
    let kR : Fin (8 * n) := ⟨8 * n - 3 - i.1, by omega⟩
    (arc1 i).first = (radX kR).verts[a1 i kR]'(Nat.lt_trans (ha1_lt i kR) (Nat.lt_of_succ_lt (hbx kR)))
  harc1_last : ∀ i,
    let kR : Fin (8 * n) := ⟨8 * n - 3 - i.1, by omega⟩
    (arc1 i).last = (radY kR).verts[b1 i kR]'(Nat.lt_trans (hb1_lt i kR) (Nat.lt_of_succ_lt (hby kR)))
  harc1_inC : ∀ i v, v ∈ (arc1 i).verts → v ∈ (C ⟨g.1 + 1 + i.1, by have := i.2; omega⟩).verts
  harc1_eC : ∀ i e, e ∈ (arc1 i).edges → e ∈ (C ⟨g.1 + 1 + i.1, by have := i.2; omega⟩).edges
  harc1_miss_kL : ∀ i,
    let kL : Fin (8 * n) := ⟨2 + i.1, by omega⟩
    Disjoint {v | v ∈ (arc1 i).verts} {v | v ∈ (radX kL).verts} ∧
    Disjoint {v | v ∈ (arc1 i).verts} {v | v ∈ (radY kL).verts}
  harc2_path : ∀ i, (arc2 i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m}
  harc2_first : ∀ i,
    let kL : Fin (8 * n) := ⟨2 + i.1, by omega⟩
    (arc2 i).first = (radY kL).verts[b1 i kL]'(Nat.lt_trans (hb1_lt i kL) (Nat.lt_of_succ_lt (hby kL)))
  harc2_last : ∀ i,
    let kL : Fin (8 * n) := ⟨2 + i.1, by omega⟩
    (arc2 i).last = (radX kL).verts[a1 i kL]'(Nat.lt_trans (ha1_lt i kL) (Nat.lt_of_succ_lt (hbx kL)))
  harc2_inC : ∀ i v, v ∈ (arc2 i).verts → v ∈ (C ⟨g.1 + 1 + i.1, by have := i.2; omega⟩).verts
  harc2_eC : ∀ i e, e ∈ (arc2 i).edges → e ∈ (C ⟨g.1 + 1 + i.1, by have := i.2; omega⟩).edges
  harc2_miss_kR : ∀ i,
    let kR : Fin (8 * n) := ⟨8 * n - 3 - i.1, by omega⟩
    Disjoint {v | v ∈ (arc2 i).verts} {v | v ∈ (radX kR).verts} ∧
    Disjoint {v | v ∈ (arc2 i).verts} {v | v ∈ (radY kR).verts}
  hgap_D1 : ∀ (i : Fin (3 * n + 2)) (w : Fin g1 → ℕ),
    (∀ j, w j ∈ ((radG1 j).subpath 0 (out.fg1 j)).verts ∧ w j ∈ (out.D1 i).verts) →
    (List.ofFn w).Sublist (out.D1 i).verts
  hgap_D2 : ∀ (i : Fin (3 * n + 2)) (w : Fin g2 → ℕ),
    (∀ j, w j ∈ ((radG2 j).subpath 0 (out.fg2 j)).verts ∧ w j ∈ (out.D2 i).verts) →
    (List.ofFn w).Sublist (out.D2 i).verts

private lemma first_sublist_glueTwo_m {P Q : Path}
    (hP : 2 ≤ P.verts.length) (hQ : 2 ≤ Q.verts.length) (hPQ : P.last = Q.first) :
    P.verts.Sublist (gluePathsToCycle [P, Q]).verts := by
  have hPv : P.verts = P.verts.dropLast ++ [P.last] := by
    have hne : P.verts ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlast : P.last = P.verts.getLast hne := by
      rw [Path.last, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]; rfl
    rw [hlast]
    exact (List.dropLast_append_getLast hne).symm
  have hQv : ∃ xs, Q.verts.dropLast = Q.first :: xs := by
    match hq : Q.verts with
    | [] => simp [hq] at hQ
    | [_] => simp [hq] at hQ
    | a :: b :: rest =>
      refine ⟨(b :: rest).dropLast, ?_⟩
      simp [Path.first, hq, List.dropLast_cons_of_ne_nil]
  obtain ⟨xs, hxs⟩ := hQv
  have hglue : (gluePathsToCycle [P, Q]).verts = P.verts.dropLast ++ Q.verts.dropLast := by
    simp [gluePathsToCycle]
  rw [hglue, hxs, ← hPQ]
  have hcat : P.verts.dropLast ++ (P.last :: xs) = P.verts ++ xs := by
    calc P.verts.dropLast ++ (P.last :: xs)
        = (P.verts.dropLast ++ [P.last]) ++ xs := by rw [List.append_assoc, List.singleton_append]
      _ = P.verts ++ xs := by rw [← hPv]
  rw [hcat]
  exact List.sublist_append_left P.verts xs

/-- Builds `PlanarMixedCyclesDetData` (wrapping `PlanarMixedCyclesOut` together with the
deterministic arc/contact data used by `Lemma107PlanarGivenCycles`). -/
theorem buildPlanarFaceCycles_mixed_detData {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s n : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {g : Fin s} (hg_room : g.1 + 3 * n + 3 < s)
    (rc : RingCropData T hR arcChoice hN g)
    (radX radY : Fin (8 * n) → Path)
    (hRadX_orth : ∀ k : Fin (8 * n), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radX k))
    (hRadY_orth : ∀ k : Fin (8 * n), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radY k))
    (bx by_ : Fin (8 * n) → ℕ)
    (hbx : ∀ k, bx k + 1 < (radX k).verts.length)
    (hby : ∀ k, by_ k + 1 < (radY k).verts.length)
    (hbx_Cg : ∀ k, (radX k).verts[bx k]'(Nat.lt_of_succ_lt (hbx k)) ∈ (C g).verts)
    (hby_Cg : ∀ k, (radY k).verts[by_ k]'(Nat.lt_of_succ_lt (hby k)) ∈ (C g).verts)
    (E_rect inX' inY' : Set ℕ)
    (hbx_E : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ e ∈ ((radX k).subpath 0 (bx k)).edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ E_rect)
    (hby_E : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ e ∈ ((radY k).subpath 0 (by_ k)).edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ E_rect)
    (hbx_Ω_inX : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ v ∈ ((radX k).subpath 0 (bx k)).verts, v ∈ rc.Ω_g → v ∈ inX')
    (hby_Ω_inY : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ v ∈ ((radY k).subpath 0 (by_ k)).verts, v ∈ rc.Ω_g → v ∈ inY')
    (railSub : Fin (8 * n) → Path)
    (hrailSub_path : ∀ k, (railSub k).IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n} {e | e < rc.S_g.graph.m})
    (hrailSub_proper : ∀ k, ∀ v ∈ (railSub k).inner, v ∉ rc.S_g.sites)
    (hrailSub_first : ∀ k, rc.emb.vEmb (railSub k).first = (radX k).verts[bx k]'(Nat.lt_of_succ_lt (hbx k)))
    (hrailSub_last : ∀ k, rc.emb.vEmb (railSub k).last = (radY k).verts[by_ k]'(Nat.lt_of_succ_lt (hby k)))
    (hrailSub_Erect : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ e ∈ (rc.emb.pushPath (railSub k)).edges, e ∈ E_rect)
    (hbx_disj_self : ∀ k, ∀ v ∈ ((radX k).subpath 0 (bx k)).verts, v ∈ (rc.emb.pushPath (railSub k)).verts →
      v = (radX k).verts[bx k]'(Nat.lt_of_succ_lt (hbx k)))
    (hby_disj_self : ∀ k, ∀ v ∈ ((radY k).subpath 0 (by_ k)).verts, v ∈ (rc.emb.pushPath (railSub k)).verts →
      v = (radY k).verts[by_ k]'(Nat.lt_of_succ_lt (hby k)))
    (hfull_disj : ∀ k₁ k₂ : Fin (8 * n), k₁ ≠ k₂ →
      let f₁ := (((radX k₁).subpath 0 (bx k₁)).append (rc.emb.pushPath (railSub k₁))).append ((radY k₁).subpath 0 (by_ k₁)).reverse
      let f₂ := (((radX k₂).subpath 0 (bx k₂)).append (rc.emb.pushPath (railSub k₂))).append ((radY k₂).subpath 0 (by_ k₂)).reverse
      Disjoint {v | v ∈ f₁.verts} {v | v ∈ f₂.verts})
    {g1 g2 : ℕ} (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (hG1_orth : ∀ j : Fin g1, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG1 j))
    (hG2_orth : ∀ j : Fin g2, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG2 j))
    (hAll_disj :
      let all : List Path := List.ofFn radX ++ List.ofFn radG1 ++ (List.ofFn radY).reverse ++ List.ofFn radG2
      ∀ a b : Fin all.length, a ≠ b → Disjoint {v | v ∈ all[a].verts} {v | v ∈ all[b].verts})
    (hAll_cyc :
      let all : List Path := List.ofFn radX ++ List.ofFn radG1 ++ (List.ofFn radY).reverse ++ List.ofFn radG2
      CyclicSublist (all.map Path.first) S.sites) :
    Nonempty (PlanarMixedCyclesDetData T arcChoice hn hs hN hg_room rc radX radY bx by_ hbx hby
      railSub E_rect inX' inY' radG1 radG2) := by
  classical
  let fullRail (k : Fin (8 * n)) : Path :=
    (((radX k).subpath 0 (bx k)).append (rc.emb.pushPath (railSub k))).append ((radY k).subpath 0 (by_ k)).reverse
  let K := 8 * n + g1 + 8 * n + g2
  have hK_pos : 0 < K := by omega
  let idxX (k : Fin (8 * n)) : Fin K := ⟨k.1, by omega⟩
  let idxG1 (j : Fin g1) : Fin K := ⟨8 * n + j.1, by omega⟩
  let idxY (k : Fin (8 * n)) : Fin K := ⟨8 * n + g1 + (8 * n - 1 - k.1), by omega⟩
  let idxG2 (j : Fin g2) : Fin K := ⟨8 * n + g1 + 8 * n + j.1, by omega⟩
  let allList : List Path := List.ofFn radX ++ List.ofFn radG1 ++ (List.ofFn radY).reverse ++ List.ofFn radG2
  have hall_len : allList.length = K := by simp [allList, K]; omega
  let R_all : Fin K → Path := fun t => allList[t.1]'(hall_len.symm ▸ t.2)
  have hR_X : ∀ k : Fin (8 * n), R_all (idxX k) = radX k := fun k => by
    simp only [R_all, allList, idxX]
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_ofFn, List.length_reverse]; omega),
        List.getElem_append_left (by simp only [List.length_append, List.length_ofFn]; omega),
        List.getElem_append_left (by simp only [List.length_ofFn]; exact k.2), List.getElem_ofFn]
  have hR_G1 : ∀ j : Fin g1, R_all (idxG1 j) = radG1 j := fun j => by
    simp only [R_all, allList, idxG1]
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_ofFn, List.length_reverse]; omega),
        List.getElem_append_left (by simp only [List.length_append, List.length_ofFn]; omega),
        List.getElem_append_right (by simp only [List.length_ofFn]; omega), List.getElem_ofFn]; simp
  have hR_Y : ∀ k : Fin (8 * n), R_all (idxY k) = radY k := fun k => by
    simp only [R_all, allList, idxY]
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_ofFn, List.length_reverse]; omega),
        List.getElem_append_right (by simp only [List.length_append, List.length_ofFn]; omega),
        List.getElem_reverse, List.getElem_ofFn]
    congr 1; exact Fin.ext (by simp only [List.length_append, List.length_ofFn]; omega)
  have hR_G2 : ∀ j : Fin g2, R_all (idxG2 j) = radG2 j := fun j => by
    simp only [R_all, allList, idxG2]
    rw [List.getElem_append_right (by simp only [List.length_append, List.length_ofFn, List.length_reverse]; omega),
        List.getElem_ofFn]
    congr 1; exact Fin.ext (by simp only [List.length_append, List.length_ofFn, List.length_reverse]; omega)
  have hR_orth : ∀ t : Fin K, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (R_all t) := by
    intro t
    by_cases h1 : t.1 < 8 * n
    · exact (show t = idxX ⟨t.1, h1⟩ from Fin.ext rfl) ▸ hR_X _ ▸ hRadX_orth _
    · by_cases h2 : t.1 < 8 * n + g1
      · exact (show t = idxG1 ⟨t.1 - 8 * n, by omega⟩ from Fin.ext (by dsimp only [idxG1]; omega)) ▸ hR_G1 _ ▸ hG1_orth _
      · by_cases h3 : t.1 < 8 * n + g1 + 8 * n
        · exact (show t = idxY ⟨8 * n - 1 - (t.1 - (8 * n + g1)), by omega⟩ from Fin.ext (by dsimp only [idxY]; omega)) ▸ hR_Y _ ▸ hRadY_orth _
        · exact (show t = idxG2 ⟨t.1 - (8 * n + g1 + 8 * n), by omega⟩ from Fin.ext (by dsimp only [idxG2]; omega)) ▸ hR_G2 _ ▸ hG2_orth _
  have hR_disj : ∀ a b : Fin K, a ≠ b → Disjoint {v | v ∈ (R_all a).verts} {v | v ∈ (R_all b).verts} := fun a b hab =>
    hAll_disj ⟨a.1, hall_len.symm ▸ a.2⟩ ⟨b.1, hall_len.symm ▸ b.2⟩ (fun h => hab (Fin.ext (Fin.mk.inj h)))
  have hR_cyc : CyclicSublist (List.ofFn fun t : Fin K => (R_all t).first) S.sites := by
    have heq : List.ofFn (fun t : Fin K => (R_all t).first) = allList.map Path.first :=
      List.ext_getElem (by simp [hall_len]) fun i _ _ => by simp [R_all]
    rw [heq]; exact hAll_cyc
  -- Trim gap radial paths at `rc`:
  have htrim1 : ∀ j : Fin g1, ∃ (fg : ℕ) (hfg : fg < (radG1 j).verts.length),
      let Pout := (radG1 j).subpath 0 fg
      (radG1 j).verts[fg]'hfg ∈ rc.Ω_g ∧
      (radG1 j).verts[fg]'hfg ∈ (C g).verts ∧
      (∀ t (ht : t < fg), (radG1 j).verts[t]'(Nat.lt_trans ht hfg) ∉ rc.Ω_g) ∧
      Pout.IsPathIn S.graph (T.outerSubgraph arcChoice rc.Γ_g).verts (T.outerSubgraph arcChoice rc.Γ_g).edges ∧
      (∀ r : Fin s, g < r → IsOrthogonalToCycle Pout (C r) ∧
        (∀ v, (v ∈ Pout.verts ∧ v ∈ (C r).verts) ↔ (v ∈ (radG1 j).verts ∧ v ∈ (C r).verts))) := fun j => by
    obtain ⟨fg, hfg, hΩ, hCg, hPout, _, _, hnotI, hr⟩ := trimGapRadialAtCrop T hR hCyl arcChoice hs hN rc (hG1_orth j)
    refine ⟨fg, hfg, hΩ, hCg, fun t ht hvΩ => hnotI t ht ?_, hPout, fun r hgr => ⟨(hr r hgr).1, (hr r hgr).2.1⟩⟩
    have hΓg_cyc : T.map.IsCycle rc.Γ_g := rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
    have hΓg_sep : T.SeparatesCenter rc.Γ_g := fun h => hN.separates g ((T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ h))
    exact ((T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep).2.2.1 ▸ (rc.hΩ_track _).mp hvΩ).1
  choose fg1 hfg1 hfg1_Ω hfg1_Cg hfg1_pre hG1_out hG1_rings using htrim1
  have htrim2 : ∀ j : Fin g2, ∃ (fg : ℕ) (hfg : fg < (radG2 j).verts.length),
      let Pout := (radG2 j).subpath 0 fg
      (radG2 j).verts[fg]'hfg ∈ rc.Ω_g ∧
      (radG2 j).verts[fg]'hfg ∈ (C g).verts ∧
      (∀ t (ht : t < fg), (radG2 j).verts[t]'(Nat.lt_trans ht hfg) ∉ rc.Ω_g) ∧
      Pout.IsPathIn S.graph (T.outerSubgraph arcChoice rc.Γ_g).verts (T.outerSubgraph arcChoice rc.Γ_g).edges ∧
      (∀ r : Fin s, g < r → IsOrthogonalToCycle Pout (C r) ∧
        (∀ v, (v ∈ Pout.verts ∧ v ∈ (C r).verts) ↔ (v ∈ (radG2 j).verts ∧ v ∈ (C r).verts))) := fun j => by
    obtain ⟨fg, hfg, hΩ, hCg, hPout, _, _, hnotI, hr⟩ := trimGapRadialAtCrop T hR hCyl arcChoice hs hN rc (hG2_orth j)
    refine ⟨fg, hfg, hΩ, hCg, fun t ht hvΩ => hnotI t ht ?_, hPout, fun r hgr => ⟨(hr r hgr).1, (hr r hgr).2.1⟩⟩
    have hΓg_cyc : T.map.IsCycle rc.Γ_g := rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
    have hΓg_sep : T.SeparatesCenter rc.Γ_g := fun h => hN.separates g ((T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ h))
    exact ((T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep).2.2.1 ▸ (rc.hΩ_track _).mp hvΩ).1
  choose fg2 hfg2 hfg2_Ω hfg2_Cg hfg2_pre hG2_out hG2_rings using htrim2
  -- Ordered contact intervals on cycle `r(i) := g + 1 + i`:
  let ringAt (i : Fin (3 * n + 2)) : Fin s := ⟨g.1 + 1 + i.1, by have := i.2; omega⟩
  have hring_gt : ∀ i : Fin (3 * n + 2), g < ringAt i := fun i => Fin.mk_lt_mk.mpr (by omega)
  let Cori (i : Fin (3 * n + 2)) : Cycle :=
    T.orientedCycle hR (hN.grounded (ringAt i)) (hN.avoids_center (ringAt i))
  have hCori_cyc : ∀ i, (Cori i).IsCycleIn S.graph := fun i =>
    T.orientedCycle_isCycleIn hR (hN.grounded (ringAt i)) (hN.avoids_center (ringAt i))
  have hCori_verts_iff : ∀ i v, v ∈ (Cori i).verts ↔ v ∈ (C (ringAt i)).verts := fun i v => by
    change v ∈ (T.orientedCycle hR (hN.grounded (ringAt i)) (hN.avoids_center (ringAt i))).verts ↔ _
    rw [T.orientedCycle_verts]; unfold TracedMap.orientedVerts; split_ifs <;> simp
  have hCori_edges_iff : ∀ i e, e ∈ (Cori i).edges ↔ e ∈ (C (ringAt i)).edges := fun i e =>
    T.mem_orientedCycle_edges_iff hR (hN.grounded (ringAt i)) (hN.avoids_center (ringAt i)) e
  have horder_i : ∀ i : Fin (3 * n + 2),
      ∃ (rot : ℕ) (lo hi : Fin K → ℕ),
        (∀ t : Fin K, lo t ≤ hi t ∧ hi t < (Cori i).verts.length) ∧
        (∀ t₁ t₂ : Fin K, t₁ < t₂ → hi t₁ < lo t₂) ∧
        (∀ t : Fin K, ∀ v : ℕ, (v ∈ (R_all t).verts ∧ v ∈ (C (ringAt i)).verts) ↔
          ∃ q, lo t ≤ q ∧ q ≤ hi t ∧ ∃ hq : q < ((Cori i).verts.rotate rot).length,
            ((Cori i).verts.rotate rot)[q]'hq = v) := fun i => by
    obtain ⟨⟨rot, lo, hi, _, hle, hlt, hiff⟩, _⟩ :=
      T.lemma_10_3_part2_order hR hCyl hS.2.1 arcChoice hs hN hK_pos R_all hR_orth hR_disj hR_cyc (ringAt i)
    exact ⟨rot, lo, hi, hle, hlt, hiff⟩
  choose rot lo hi hlo_le hhi_lt hcontact_iff using horder_i
  -- Path middles for every `(i, k)` via `railMiddleAtRing_mixed`:
  let kR (i : Fin (3 * n + 2)) : Fin (8 * n) := ⟨8 * n - 3 - i.1, by omega⟩
  let kL (i : Fin (3 * n + 2)) : Fin (8 * n) := ⟨2 + i.1, by omega⟩
  have hmid := fun (i : Fin (3 * n + 2)) (k : Fin (8 * n)) =>
    railMiddleAtRing_mixed T hR hCyl arcChoice hs hN (hring_gt i) rc Set.univ (hRadX_orth k) (hRadY_orth k)
      (by have := hR_disj (idxX k) (idxY k) (by intro h; have := congrArg Fin.val h; dsimp only [idxX, idxY] at this; omega)
          rwa [hR_X, hR_Y] at this)
      (hbx k) (hby k) (hbx_Cg k) (hby_Cg k) (fun _ _ => Or.inr trivial) (fun _ _ => Or.inr trivial)
      (hrailSub_path k) (hrailSub_first k) (hrailSub_last k) (hbx_disj_self k) (hby_disj_self k)
  choose a1 b1 ha1_lt hb1_lt ha1_C hb1_C hPmid_path hPmid_len2 hPmid_f hPmid_l hPmid_v hPmid_I hPmid_in hPmid_e using hmid
  let Pmid (i : Fin (3 * n + 2)) (k : Fin (8 * n)) : Path :=
    (((radX k).subpath (a1 i k) (bx k)).append (rc.emb.pushPath (railSub k))).append ((radY k).subpath (b1 i k) (by_ k)).reverse
  have hqX_ex : ∀ i k, ∃ q, lo i (idxX k) ≤ q ∧ q ≤ hi i (idxX k) ∧
      ∃ hq : q < ((Cori i).verts.rotate (rot i)).length,
        ((Cori i).verts.rotate (rot i))[q]'hq = (radX k).verts[a1 i k]'(Nat.lt_trans (ha1_lt i k) (Nat.lt_of_succ_lt (hbx k))) := fun i k =>
    (hcontact_iff i (idxX k) _).mp ⟨by rw [hR_X k]; exact List.getElem_mem _, ha1_C i k⟩
  have hqY_ex : ∀ i k, ∃ q, lo i (idxY k) ≤ q ∧ q ≤ hi i (idxY k) ∧
      ∃ hq : q < ((Cori i).verts.rotate (rot i)).length,
        ((Cori i).verts.rotate (rot i))[q]'hq = (radY k).verts[b1 i k]'(Nat.lt_trans (hb1_lt i k) (Nat.lt_of_succ_lt (hby k))) := fun i k =>
    (hcontact_iff i (idxY k) _).mp ⟨by rw [hR_Y k]; exact List.getElem_mem _, hb1_C i k⟩
  choose qX hqX_lo hqX_hi hqX_lt hqX_eq using hqX_ex
  choose qY hqY_lo hqY_hi hqY_lt hqY_eq using hqY_ex
  have hqXY_lt : ∀ i k, qX i k < qY i k := fun i k => by
    have h1 := hhi_lt i (idxX k) (idxY k) (Fin.mk_lt_mk.mpr (by omega))
    have := hqX_hi i k; have := hqY_lo i k; omega
  have hqY_ltL : ∀ i k, qY i k < (Cori i).verts.length := fun i k => by
    have := hqY_lt i k; rwa [List.length_rotate] at this
  let arc1 (i : Fin (3 * n + 2)) : Path :=
    cycleArcPath (Cori i) ((rot i + qX i (kR i)) % (Cori i).verts.length) ((rot i + qY i (kR i)) % (Cori i).verts.length)
  let arc2 (i : Fin (3 * n + 2)) : Path :=
    cycleArcPath (Cori i) ((rot i + qY i (kL i)) % (Cori i).verts.length) ((rot i + qX i (kL i)) % (Cori i).verts.length)
  let D1 (i : Fin (3 * n + 2)) : Cycle := gluePathsToCycle [arc1 i, (Pmid i (kR i)).reverse]
  let D2 (i : Fin (3 * n + 2)) : Cycle := gluePathsToCycle [arc2 i, Pmid i (kL i)]
  have hPmid_C_only : ∀ i k v, v ∈ (Pmid i k).verts → v ∈ (C (ringAt i)).verts →
      v = (Pmid i k).first ∨ v = (Pmid i k).last := fun i k v hv hC => by
    by_cases hf : v = (Pmid i k).first
    · exact Or.inl hf
    · by_cases hl : v = (Pmid i k).last
      · exact Or.inr hl
      · exact ((hPmid_in i k v ((Path.mem_inner_iff (hPmid_path i k).2.1 (hPmid_path i k).1 v).mpr ⟨hv, hf, hl⟩)).1 hC).elim
  -- Full-path containment and `C (ringAt i)` contact:
  have hfull_sub' : ∀ (k : Fin (8 * n)) (v : ℕ), v ∈ (fullRail k).verts →
      v ∈ ((radX k).subpath 0 (bx k)).verts ∨ v ∈ (rc.emb.pushPath (railSub k)).verts ∨
        v ∈ ((radY k).subpath 0 (by_ k)).verts := by
    intro k v hv
    have h1 : ∀ P Q : Path, v ∈ (P.append Q).verts → v ∈ P.verts ∨ v ∈ Q.verts := fun P Q h => by
      simp only [Path.append, List.mem_append] at h
      exact h.elim Or.inl (fun h' => Or.inr ((List.tail_sublist _).subset h'))
    rcases h1 _ _ hv with h12 | h3
    · rcases h1 _ _ h12 with h1' | h2'
      · exact Or.inl h1'
      · exact Or.inr (Or.inl h2')
    · exact Or.inr (Or.inr (List.mem_reverse.mp h3))
  have hPmid_sub_full : ∀ i k v, v ∈ (Pmid i k).verts → v ∈ (fullRail k).verts := by
    intro i k v hv
    have hPa0 : ((radX k).subpath 0 (bx k)).verts ≠ [] := fun h => by
      have := congrArg List.length h; simp [Path.subpath_verts_length] at this
    have hPm0 : (rc.emb.pushPath (railSub k)).verts ≠ [] := by simp [SocietyEmbed.pushPath, (hrailSub_path k).1]
    have hPb0 : ((radY k).subpath 0 (by_ k)).reverse.verts ≠ [] := fun h => by
      have := congrArg List.length h; simp [Path.reverse, Path.subpath_verts_length] at this
    have hPa_l : ((radX k).subpath 0 (bx k)).last = (rc.emb.pushPath (railSub k)).first := by
      rw [Path.subpath_last (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx k))]
      cases hv' : (railSub k).verts with
      | nil => exact ((hrailSub_path k).1 hv').elim
      | cons x xs => simpa [SocietyEmbed.pushPath, Path.first, hv'] using (hrailSub_first k).symm
    have hPm_l : (((radX k).subpath 0 (bx k)).append (rc.emb.pushPath (railSub k))).last =
        ((radY k).subpath 0 (by_ k)).reverse.first := by
      rw [Path.append_last hPa0 hPm0 hPa_l, Path.reverse_first (by intro h; have := congrArg List.length h; simp [Path.subpath_verts_length] at this),
          Path.subpath_last (Nat.zero_le _) (Nat.lt_of_succ_lt (hby k))]
      have hpos := List.length_pos_of_ne_nil (hrailSub_path k).1
      have hll : (rc.emb.pushPath (railSub k)).last = rc.emb.vEmb (railSub k).last := by
        rw [path_last_eq_end' (by simp [SocietyEmbed.pushPath]; exact hpos), path_last_eq_end' hpos]
        simp [SocietyEmbed.pushPath]
      exact hll.trans (hrailSub_last k)
    have hPaPm_ne : (((radX k).subpath 0 (bx k)).append (rc.emb.pushPath (railSub k))).verts ≠ [] := fun h => by
      have := congrArg List.length h; simp only [Path.append, List.length_append, List.length_nil] at this
      exact hPa0 (List.eq_nil_of_length_eq_zero (by omega))
    rw [Path.mem_append_verts_iff hPaPm_ne hPb0 hPm_l, Path.mem_append_verts_iff hPa0 hPm0 hPa_l]
    rcases (hPmid_v i k v).mp hv with h1 | h2 | h3
    · left; left
      obtain ⟨q, _, hq2, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (le_of_lt (ha1_lt i k)) (Nat.lt_of_succ_lt (hbx k)) v).mp h1
      exact (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx k)) _).mpr ⟨q, Nat.zero_le q, hq2, hqlt, rfl⟩
    · exact Or.inl (Or.inr h2)
    · right; simp only [Path.reverse, List.mem_reverse]
      obtain ⟨q, _, hq2, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (le_of_lt (hb1_lt i k)) (Nat.lt_of_succ_lt (hby k)) v).mp h3
      exact (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hby k)) _).mpr ⟨q, Nat.zero_le q, hq2, hqlt, rfl⟩
  have hfull_C_iff : ∀ i k v, v ∈ (fullRail k).verts → v ∈ (C (ringAt i)).verts →
      v ∈ (radX k).verts ∨ v ∈ (radY k).verts := by
    intro i k v hv hC
    rcases hfull_sub' k v hv with h1 | h2 | h3
    · obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx k)) v).mp h1
      exact Or.inl (List.getElem_mem hqlt)
    · exfalso
      have hvIg := posTrace_inner_to_fullTrace_inner_m T hR arcChoice hN rc ((rc.emb.pushPath_isPathIn (hrailSub_path k)).2.2.2.1 v h2)
      exact Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN (hring_gt i)).1 (Or.inl hvIg) (Or.inr hC)
    · obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hby k)) v).mp h3
      exact Or.inr (List.getElem_mem hqlt)
  -- `D1 i` and `D2 i` are valid simple cycles:
  have hD1_props : ∀ i : Fin (3 * n + 2),
      (D1 i).IsCycleIn S.graph ∧
      (∀ v, v ∈ (D1 i).verts ↔ v ∈ (arc1 i).verts ∨ v ∈ (Pmid i (kR i)).verts) ∧
      (∀ e, e ∈ (D1 i).edges ↔ e ∈ (arc1 i).edges ∨ e ∈ (Pmid i (kR i)).edges) := fun i => by
    obtain ⟨ha_path, ha_len2, ha_f, ha_l, ha_v, ha_e⟩ :=
      rotArcFwd_props (hCori_cyc i) (rot i) (hqXY_lt i (kR i)) (hqY_ltL i (kR i))
    obtain ⟨hcyc, hv, he⟩ := glueArcMidToCycle_m (V_C := {v | v ∈ (C (ringAt i)).verts})
      ha_path ha_len2 (Path.reverse_isPathIn (hPmid_path i (kR i)))
      (by change 2 ≤ (Pmid i (kR i)).verts.reverse.length; rw [List.length_reverse]; exact hPmid_len2 i (kR i))
      (by rw [ha_l, hqY_eq i (kR i), Path.reverse_first (hPmid_path i (kR i)).1, hPmid_l i (kR i)])
      (by rw [Path.reverse_last (hPmid_path i (kR i)).1, hPmid_f i (kR i), ha_f, hqX_eq i (kR i)])
      (fun v hvA => let ⟨_, _, _, _, hq_eq⟩ := (ha_v v).mp hvA; (hCori_verts_iff i v).mp (hq_eq ▸ List.mem_rotate.mp (List.getElem_mem _)))
      (fun v hvM hvC => by
        rw [Path.reverse_first (hPmid_path i (kR i)).1, Path.reverse_last (hPmid_path i (kR i)).1]
        exact (hPmid_C_only i (kR i) v (List.mem_reverse.mp hvM) hvC).symm)
      (Set.disjoint_left.mpr fun e he1 he2 => (hPmid_e i (kR i) e (List.mem_reverse.mp he2)).2.1 ((hCori_edges_iff i e).mp (ha_e e he1)))
    exact ⟨hcyc, fun v => (hv v).trans (or_congr_right List.mem_reverse),
      fun e => (he e).trans (or_congr_right List.mem_reverse)⟩
  have hD2_props : ∀ i : Fin (3 * n + 2),
      (D2 i).IsCycleIn S.graph ∧
      (∀ v, v ∈ (D2 i).verts ↔ v ∈ (arc2 i).verts ∨ v ∈ (Pmid i (kL i)).verts) ∧
      (∀ e, e ∈ (D2 i).edges ↔ e ∈ (arc2 i).edges ∨ e ∈ (Pmid i (kL i)).edges) := fun i => by
    obtain ⟨ha_path, ha_len2, ha_f, ha_l, ha_v, ha_e⟩ :=
      rotArcWrap_props (hCori_cyc i) (rot i) (hqXY_lt i (kL i)) (hqY_ltL i (kL i))
    exact glueArcMidToCycle_m (V_C := {v | v ∈ (C (ringAt i)).verts})
      ha_path ha_len2 (hPmid_path i (kL i)) (hPmid_len2 i (kL i))
      (by rw [ha_l, hqX_eq i (kL i), hPmid_f i (kL i)])
      (by rw [hPmid_l i (kL i), ha_f, hqY_eq i (kL i)])
      (fun v hvA => let ⟨_, _, _, hq_eq⟩ := (ha_v v).mp hvA; (hCori_verts_iff i v).mp (hq_eq ▸ List.mem_rotate.mp (List.getElem_mem _)))
      (hPmid_C_only i (kL i))
      (Set.disjoint_left.mpr fun e he1 he2 => (hPmid_e i (kL i) e he2).2.1 ((hCori_edges_iff i e).mp (ha_e e he1)))
  have hΓg_cyc : T.map.IsCycle rc.Γ_g :=
    rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
  have hΓg_sep : T.SeparatesCenter rc.Γ_g := fun h =>
    hN.separates g ((T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ h))
  have hCr_edges_Og : ∀ i e, e ∈ (C (ringAt i)).edges → e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges := by
    intro i e he
    obtain ⟨_, _, _, _, _, hE_union, _, _, _⟩ := T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    have helt := ((hN.grounded (ringAt i)).1.2.2.2.2.2 ⟨k, hk⟩).1
    have hu : (C (ringAt i)).edges[k]'hk ∈ (T.innerSubgraph arcChoice rc.Γ_g).edges ∪
        (T.outerSubgraph arcChoice rc.Γ_g).edges := by rw [hE_union]; exact helt
    refine hu.resolve_left fun heI => Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN (hring_gt i)).2 ?_ (Or.inr (List.getElem_mem hk))
    left; rcases heI with ⟨idx, hd, hm⟩
    exact ⟨idx, (T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ hd), hm⟩
  have hCr_miss_Ωg : ∀ i v, v ∈ (C (ringAt i)).verts → v ∉ rc.Ω_g := by
    intro i v hvC hvΩ
    have hvIg : v ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))).verts :=
      posTrace_inner_to_fullTrace_inner_m T hR arcChoice hN rc
        ((T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep).2.2.1 ▸ (rc.hΩ_track _).mp hvΩ).1
    exact Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN (hring_gt i)).1 (Or.inl hvIg) (Or.inr hvC)
  have hCr_miss_push : ∀ i k v, v ∈ (C (ringAt i)).verts → v ∉ (rc.emb.pushPath (railSub k)).verts := by
    intro i k v hvC hvP
    have hvIg := posTrace_inner_to_fullTrace_inner_m T hR arcChoice hN rc ((rc.emb.pushPath_isPathIn (hrailSub_path k)).2.2.2.1 v hvP)
    exact Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN (hring_gt i)).1 (Or.inl hvIg) (Or.inr hvC)
  have harc1_miss : ∀ (i : Fin (3 * n + 2)) (t : Fin K),
      (t < idxX (kR i) ∨ idxY (kR i) < t) → Disjoint {v | v ∈ (arc1 i).verts} {v | v ∈ (R_all t).verts} := by
    intro i t hrange
    obtain ⟨_, _, _, _, ha_v, _⟩ := rotArcFwd_props (hCori_cyc i) (rot i) (hqXY_lt i (kR i)) (hqY_ltL i (kR i))
    rw [Set.disjoint_left]; intro v hv_arc hv_R
    obtain ⟨q, hq, hq1, hq2, hq_eq⟩ := (ha_v v).mp hv_arc
    have hvC : v ∈ (C (ringAt i)).verts := (hCori_verts_iff i v).mp (hq_eq ▸ List.mem_rotate.mp (List.getElem_mem _))
    obtain ⟨q', hq'_lo, hq'_hi, _, hq'_eq⟩ := (hcontact_iff i t v).mp ⟨hv_R, hvC⟩
    have hqq' : q = q' := (List.Nodup.getElem_inj_iff (List.nodup_rotate.mpr (hCori_cyc i).2.2.1)).mp (hq_eq.trans hq'_eq.symm)
    rcases hrange with hlt | hgt
    · have := hhi_lt i t (idxX (kR i)) hlt; have := hqX_lo i (kR i); omega
    · have := hhi_lt i (idxY (kR i)) t hgt; have := hqY_hi i (kR i); omega
  have harc2_miss : ∀ (i : Fin (3 * n + 2)) (t : Fin K),
      (idxX (kL i) < t ∧ t < idxY (kL i)) → Disjoint {v | v ∈ (arc2 i).verts} {v | v ∈ (R_all t).verts} := by
    intro i t ⟨hlo_t, hhi_t⟩
    obtain ⟨_, _, _, _, ha_v, _⟩ := rotArcWrap_props (hCori_cyc i) (rot i) (hqXY_lt i (kL i)) (hqY_ltL i (kL i))
    rw [Set.disjoint_left]; intro v hv_arc hv_R
    obtain ⟨q, _, hcase, hq_eq⟩ := (ha_v v).mp hv_arc
    have hvC : v ∈ (C (ringAt i)).verts := (hCori_verts_iff i v).mp (hq_eq ▸ List.mem_rotate.mp (List.getElem_mem _))
    obtain ⟨q', hq'_lo, hq'_hi, _, hq'_eq⟩ := (hcontact_iff i t v).mp ⟨hv_R, hvC⟩
    have hqq' : q = q' := (List.Nodup.getElem_inj_iff (List.nodup_rotate.mpr (hCori_cyc i).2.2.1)).mp (hq_eq.trans hq'_eq.symm)
    have h1 := hhi_lt i (idxX (kL i)) t hlo_t; have := hqX_hi i (kL i)
    have h2 := hhi_lt i t (idxY (kL i)) hhi_t; have := hqY_lo i (kL i)
    rcases hcase with hge | hle <;> omega
  have harc1_inC : ∀ i, ∀ v ∈ (arc1 i).verts, v ∈ (C (ringAt i)).verts := fun i v hv => by
    obtain ⟨_, _, _, _, ha_v, _⟩ := rotArcFwd_props (hCori_cyc i) (rot i) (hqXY_lt i (kR i)) (hqY_ltL i (kR i))
    obtain ⟨_, _, _, _, heq⟩ := (ha_v v).mp hv; exact (hCori_verts_iff i v).mp (heq ▸ List.mem_rotate.mp (List.getElem_mem _))
  have harc2_inC : ∀ i, ∀ v ∈ (arc2 i).verts, v ∈ (C (ringAt i)).verts := fun i v hv => by
    obtain ⟨_, _, _, _, ha_v, _⟩ := rotArcWrap_props (hCori_cyc i) (rot i) (hqXY_lt i (kL i)) (hqY_ltL i (kL i))
    obtain ⟨_, _, _, heq⟩ := (ha_v v).mp hv; exact (hCori_verts_iff i v).mp (heq ▸ List.mem_rotate.mp (List.getElem_mem _))
  have harc1_eC : ∀ i, ∀ e ∈ (arc1 i).edges, e ∈ (Cori i).edges := fun i e he =>
    (rotArcFwd_props (hCori_cyc i) (rot i) (hqXY_lt i (kR i)) (hqY_ltL i (kR i))).2.2.2.2.2 e he
  have harc2_eC : ∀ i, ∀ e ∈ (arc2 i).edges, e ∈ (Cori i).edges := fun i e he =>
    (rotArcWrap_props (hCori_cyc i) (rot i) (hqXY_lt i (kL i)) (hqY_ltL i (kL i))).2.2.2.2.2 e he
  have hCr_in_next : ∀ i : Fin (3 * n + 2), ∀ v ∈ (C (ringAt i)).verts,
      v ∈ (T.innerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨g.1 + 2 + i.1, by have := i.2; omega⟩)
          (hN.avoids_center ⟨g.1 + 2 + i.1, by have := i.2; omega⟩))).verts := by
    intro i v hv
    let r_next : Fin s := ⟨g.1 + 2 + i.1, by have := i.2; omega⟩
    let Γn := T.fullTrace hR (hN.grounded r_next) (hN.avoids_center r_next)
    have hlt : ringAt i < r_next := Fin.mk_lt_mk.mpr (by omega)
    have hpart := T.lemma_10_3_part1 hR hCyl arcChoice hN hlt
    have hΓn_cyc := T.fullTrace_isCycle hR (hN.grounded r_next) (hN.avoids_center r_next)
    have hV := (T.inner_outer_partition hR hCyl arcChoice hΓn_cyc (hN.separates r_next)).2.2.2.1
    have hltv : v < S.graph.n := (hN.grounded (ringAt i)).1.2.2.2.2.1 v hv
    have hu : v ∈ (T.innerSubgraph arcChoice Γn).verts ∪ (T.outerSubgraph arcChoice Γn).verts := hV.symm ▸ hltv
    exact hu.resolve_right fun hO => Set.disjoint_left.mp hpart.1 (Or.inr hv) (Or.inl hO)
  have hfull_miss_D1 : ∀ (i : Fin (3 * n + 2)) (k : Fin (8 * n)), k.1 < 8 * n - 3 - i.1 →
      Disjoint {v | v ∈ (fullRail k).verts} {v | v ∈ (D1 i).verts} := by
    intro i k hlt; rw [Set.disjoint_left]; intro v hvf hvD
    rcases (hD1_props i).2.1 v |>.mp hvD with ha | hm
    · rcases hfull_C_iff i k v hvf (harc1_inC i v ha) with hX | hY
      · exact Set.disjoint_left.mp (harc1_miss i (idxX k) (Or.inl (Fin.mk_lt_mk.mpr hlt))) ha (hR_X k ▸ hX)
      · exact Set.disjoint_left.mp (harc1_miss i (idxY k) (Or.inr (Fin.mk_lt_mk.mpr (by dsimp [idxY, kR]; omega)))) ha (hR_Y k ▸ hY)
    · exact Set.disjoint_left.mp (hfull_disj k (kR i) (fun h => by have := congrArg Fin.val h; dsimp [kR] at this; omega)) hvf (hPmid_sub_full i (kR i) v hm)
  have hfull_miss_D2 : ∀ (i : Fin (3 * n + 2)) (k : Fin (8 * n)), 2 + i.1 < k.1 →
      Disjoint {v | v ∈ (fullRail k).verts} {v | v ∈ (D2 i).verts} := by
    intro i k hlt; rw [Set.disjoint_left]; intro v hvf hvD
    rcases (hD2_props i).2.1 v |>.mp hvD with ha | hm
    · rcases hfull_C_iff i k v hvf (harc2_inC i v ha) with hX | hY
      · exact Set.disjoint_left.mp (harc2_miss i (idxX k) ⟨Fin.mk_lt_mk.mpr hlt, Fin.mk_lt_mk.mpr (by omega)⟩) ha (hR_X k ▸ hX)
      · exact Set.disjoint_left.mp (harc2_miss i (idxY k) ⟨Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by dsimp [idxY, kL]; omega)⟩) ha (hR_Y k ▸ hY)
    · exact Set.disjoint_left.mp (hfull_disj k (kL i) (fun h => by have := congrArg Fin.val h; dsimp [kL] at this; omega)) hvf (hPmid_sub_full i (kL i) v hm)
  have hgap_miss_full : ∀ (k : Fin (8 * n)) (R_g : Path) (fg : ℕ) (hfg : fg < R_g.verts.length)
      (hO : (R_g.subpath 0 fg).IsPathIn S.graph (T.outerSubgraph arcChoice rc.Γ_g).verts (T.outerSubgraph arcChoice rc.Γ_g).edges)
      (hdX : Disjoint {v | v ∈ R_g.verts} {v | v ∈ (radX k).verts})
      (hdY : Disjoint {v | v ∈ R_g.verts} {v | v ∈ (radY k).verts}),
      Disjoint {v | v ∈ (fullRail k).verts} {v | v ∈ (R_g.subpath 0 fg).verts} := by
    intro k R_g fg hfg hO hdX hdY; rw [Set.disjoint_left]; intro v hvf hvG
    have hvRg : v ∈ R_g.verts := by
      obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) hfg v).mp hvG; exact List.getElem_mem hqlt
    rcases hfull_sub' k v hvf with h1 | h2 | h3
    · obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx k)) v).mp h1
      exact Set.disjoint_left.mp hdX hvRg (List.getElem_mem hqlt)
    · rcases pushRail_inter_outer_m T hR hCyl arcChoice hN rc (hrailSub_path k) (hrailSub_proper k) h2 (hO.2.2.2.1 v hvG) with h | h
      · exact Set.disjoint_left.mp hdX hvRg ((h.trans (hrailSub_first k)) ▸ List.getElem_mem _)
      · exact Set.disjoint_left.mp hdY hvRg ((h.trans (hrailSub_last k)) ▸ List.getElem_mem _)
    · obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hby k)) v).mp h3
      exact Set.disjoint_left.mp hdY hvRg (List.getElem_mem hqlt)
  -- Two-piece mixed split `(Pout1 i, Pout2 i)` via `planarOuterSplit_mixed`:
  let segX1 (i : Fin (3 * n + 2)) := (radX (kR i)).subpath (a1 i (kR i)) (bx (kR i))
  let segY1 (i : Fin (3 * n + 2)) := (radY (kR i)).subpath (b1 i (kR i)) (by_ (kR i))
  let segX2 (i : Fin (3 * n + 2)) := (radX (kL i)).subpath (a1 i (kL i)) (bx (kL i))
  let segY2 (i : Fin (3 * n + 2)) := (radY (kL i)).subpath (b1 i (kL i)) (by_ (kL i))
  let Pout1 (i : Fin (3 * n + 2)) := (segX1 i).reverse.append ((arc1 i).append (segY1 i))
  let Pout2 (i : Fin (3 * n + 2)) := (segX2 i).reverse.append ((arc2 i).reverse.append (segY2 i))
  have hsub_e : ∀ (P : Path) {a b : ℕ}, a ≤ b → b < P.verts.length → P.edges.length + 1 = P.verts.length →
      ∀ e ∈ (P.subpath a b).edges, e ∈ (P.subpath 0 b).edges := fun P a b hab hb hEL e he => by
    obtain ⟨q, _, hq2, hqlt, rfl⟩ := (Path.mem_subpath_edges_iff hab (by omega) e).mp he
    exact (Path.mem_subpath_edges_iff (Nat.zero_le _) (by omega) _).mpr ⟨q, Nat.zero_le _, hq2, hqlt, rfl⟩
  have hsub_v : ∀ (P : Path) {a b : ℕ}, a ≤ b → b < P.verts.length →
      ∀ v ∈ (P.subpath a b).verts, v ∈ (P.subpath 0 b).verts := fun P a b hab hb v hv => by
    obtain ⟨q, _, hq2, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff hab hb v).mp hv
    exact (Path.mem_subpath_verts_iff (Nat.zero_le _) hb _).mpr ⟨q, Nat.zero_le _, hq2, hqlt, rfl⟩
  have hPout1_spec : ∀ i : Fin (3 * n + 2),
      (Pout1 i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      2 ≤ (Pout1 i).verts.length ∧
      (∀ e ∈ (Pout1 i).edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ E_rect) ∧
      (Pout1 i).first = (radX (kR i)).verts[bx (kR i)]'(Nat.lt_of_succ_lt (hbx (kR i))) ∧
      (Pout1 i).last = (radY (kR i)).verts[by_ (kR i)]'(Nat.lt_of_succ_lt (hby (kR i))) ∧
      (∀ v, v ∈ (D1 i).verts ↔ v ∈ (Pout1 i).verts ∨ v ∈ (rc.emb.pushPath (railSub (kR i))).verts) ∧
      (∀ e, e ∈ (D1 i).edges ↔ e ∈ (Pout1 i).edges ∨ e ∈ (rc.emb.pushPath (railSub (kR i))).edges) ∧
      (∀ v, v ∈ (Pout1 i).verts → v ∈ (rc.emb.pushPath (railSub (kR i))).verts → v = (Pout1 i).first ∨ v = (Pout1 i).last) ∧
      (arc1 i).verts.Sublist (Pout1 i).verts ∧
      ∃ t_O : Fin (Pout1 i).edges.length,
        (Pout1 i).edges[t_O] ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∧
        (∀ j, j ≤ t_O.1 → ∀ hj : j < (Pout1 i).verts.length, (Pout1 i).verts[j]'hj ∈ rc.Ω_g → (Pout1 i).verts[j]'hj ∈ inX') ∧
        (∀ j, t_O.1 < j → ∀ hj : j < (Pout1 i).verts.length, (Pout1 i).verts[j]'hj ∈ rc.Ω_g → (Pout1 i).verts[j]'hj ∈ inY') := by
    intro i
    obtain ⟨ha_path, ha_len2, ha_f, ha_l, _, _⟩ := rotArcFwd_props (hCori_cyc i) (rot i) (hqXY_lt i (kR i)) (hqY_ltL i (kR i))
    have hX_last := Path.subpath_last (le_of_lt (ha1_lt i (kR i))) (Nat.lt_of_succ_lt (hbx (kR i)))
    have hY_last := Path.subpath_last (le_of_lt (hb1_lt i (kR i))) (Nat.lt_of_succ_lt (hby (kR i)))
    have hXY_s : Disjoint {v | v ∈ (segX1 i).verts} {v | v ∈ (segY1 i).verts} := by
      rw [Set.disjoint_left]; intro v h1 h2
      obtain ⟨q1, _, _, hq1, rfl⟩ := (Path.mem_subpath_verts_iff (le_of_lt (ha1_lt i (kR i))) (Nat.lt_of_succ_lt (hbx (kR i))) v).mp h1
      obtain ⟨q2, _, _, hq2, hveq⟩ := (Path.mem_subpath_verts_iff (le_of_lt (hb1_lt i (kR i))) (Nat.lt_of_succ_lt (hby (kR i))) _).mp h2
      have hd := hR_disj (idxX (kR i)) (idxY (kR i)) (by intro h; have := congrArg Fin.val h; dsimp [idxX, idxY] at this; omega)
      rw [hR_X, hR_Y] at hd; exact Set.disjoint_left.mp hd (List.getElem_mem hq1) (hveq ▸ List.getElem_mem hq2)
    have h := planarOuterSplit_mixed (E_O := (T.outerSubgraph arcChoice rc.Γ_g).edges) (E_R := E_rect)
      (V_C := {v | v ∈ (C (ringAt i)).verts}) (Ω_set := {v | v ∈ rc.Ω_g}) (inX' := inX') (inY' := inY')
      (D := D1 i) (Pmid := Pmid i (kR i)) (segX := segX1 i) (arc := arc1 i) (segY := segY1 i)
      (pushR := rc.emb.pushPath (railSub (kR i)))
      (Path.subpath_isPathIn (hRadX_orth (kR i)).1.1 (le_of_lt (ha1_lt i (kR i))) (Nat.lt_of_succ_lt (hbx (kR i))))
      ha_path
      (Path.subpath_isPathIn (hRadY_orth (kR i)).1.1 (le_of_lt (hb1_lt i (kR i))) (Nat.lt_of_succ_lt (hby (kR i))))
      ha_len2
      (fun e he => hbx_E (kR i) (by dsimp [kR]; have := i.2; omega) (by dsimp [kR]; omega) e (hsub_e _ (le_of_lt (ha1_lt i (kR i))) (Nat.lt_of_succ_lt (hbx (kR i))) (hRadX_orth (kR i)).1.1.2.2.1 e he))
      (fun e he => hCr_edges_Og i e ((hCori_edges_iff i e).mp (harc1_eC i e he)))
      (fun e he => hby_E (kR i) (by dsimp [kR]; have := i.2; omega) (by dsimp [kR]; omega) e (hsub_e _ (le_of_lt (hb1_lt i (kR i))) (Nat.lt_of_succ_lt (hby (kR i))) (hRadY_orth (kR i)).1.1.2.2.1 e he))
      (fun v hv => hbx_Ω_inX (kR i) (by dsimp [kR]; have := i.2; omega) (by dsimp [kR]; omega) v
        (hsub_v _ (le_of_lt (ha1_lt i (kR i))) (Nat.lt_of_succ_lt (hbx (kR i))) v hv))
      (fun v hv => hby_Ω_inY (kR i) (by dsimp [kR]; have := i.2; omega) (by dsimp [kR]; omega) v
        (hsub_v _ (le_of_lt (hb1_lt i (kR i))) (Nat.lt_of_succ_lt (hby (kR i))) v hv))
      (fun v hv => hCr_miss_Ωg i v (harc1_inC i v hv))
      ((Path.subpath_first (le_of_lt (ha1_lt i (kR i))) (Nat.lt_of_succ_lt (hbx (kR i)))).trans (hqX_eq i (kR i)).symm |>.trans ha_f.symm)
      ((Path.subpath_first (le_of_lt (hb1_lt i (kR i))) (Nat.lt_of_succ_lt (hby (kR i)))).trans (hqY_eq i (kR i)).symm |>.trans ha_l.symm)
      hXY_s (harc1_inC i)
      ((hPmid_f i (kR i)).trans (hqX_eq i (kR i)).symm |>.trans ha_f.symm)
      ((hPmid_l i (kR i)).trans (hqY_eq i (kR i)).symm |>.trans ha_l.symm)
      (hPmid_v i (kR i)) (fun e => by simp only [Pmid, segX1, segY1, Path.append, Path.reverse, List.mem_append, List.mem_reverse]; exact or_assoc)
      (hPmid_C_only i (kR i)) (hD1_props i).2.1 (hD1_props i).2.2
      (fun v hv1 hv2 => (hbx_disj_self (kR i) v (hsub_v _ (le_of_lt (ha1_lt i (kR i))) (Nat.lt_of_succ_lt (hbx (kR i))) v hv1) hv2).trans hX_last.symm)
      (fun v hv1 hv2 => (hby_disj_self (kR i) v (hsub_v _ (le_of_lt (hb1_lt i (kR i))) (Nat.lt_of_succ_lt (hby (kR i))) v hv1) hv2).trans hY_last.symm)
      (fun v hv => hCr_miss_push i (kR i) v (harc1_inC i v hv))
    exact ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.1.trans hX_last, h.2.2.2.1.trans hY_last, h.2.2.2.2.2⟩
  have hPout2_spec : ∀ i : Fin (3 * n + 2),
      (Pout2 i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      2 ≤ (Pout2 i).verts.length ∧
      (∀ e ∈ (Pout2 i).edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ E_rect) ∧
      (Pout2 i).first = (radX (kL i)).verts[bx (kL i)]'(Nat.lt_of_succ_lt (hbx (kL i))) ∧
      (Pout2 i).last = (radY (kL i)).verts[by_ (kL i)]'(Nat.lt_of_succ_lt (hby (kL i))) ∧
      (∀ v, v ∈ (D2 i).verts ↔ v ∈ (Pout2 i).verts ∨ v ∈ (rc.emb.pushPath (railSub (kL i))).verts) ∧
      (∀ e, e ∈ (D2 i).edges ↔ e ∈ (Pout2 i).edges ∨ e ∈ (rc.emb.pushPath (railSub (kL i))).edges) ∧
      (∀ v, v ∈ (Pout2 i).verts → v ∈ (rc.emb.pushPath (railSub (kL i))).verts → v = (Pout2 i).first ∨ v = (Pout2 i).last) ∧
      (arc2 i).reverse.verts.Sublist (Pout2 i).verts ∧
      ∃ t_O : Fin (Pout2 i).edges.length,
        (Pout2 i).edges[t_O] ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∧
        (∀ j, j ≤ t_O.1 → ∀ hj : j < (Pout2 i).verts.length, (Pout2 i).verts[j]'hj ∈ rc.Ω_g → (Pout2 i).verts[j]'hj ∈ inX') ∧
        (∀ j, t_O.1 < j → ∀ hj : j < (Pout2 i).verts.length, (Pout2 i).verts[j]'hj ∈ rc.Ω_g → (Pout2 i).verts[j]'hj ∈ inY') := by
    intro i
    obtain ⟨ha_path, ha_len2, ha_f, ha_l, _, _⟩ := rotArcWrap_props (hCori_cyc i) (rot i) (hqXY_lt i (kL i)) (hqY_ltL i (kL i))
    have hX_last := Path.subpath_last (le_of_lt (ha1_lt i (kL i))) (Nat.lt_of_succ_lt (hbx (kL i)))
    have hY_last := Path.subpath_last (le_of_lt (hb1_lt i (kL i))) (Nat.lt_of_succ_lt (hby (kL i)))
    have hXY_s : Disjoint {v | v ∈ (segX2 i).verts} {v | v ∈ (segY2 i).verts} := by
      rw [Set.disjoint_left]; intro v h1 h2
      obtain ⟨q1, _, _, hq1, rfl⟩ := (Path.mem_subpath_verts_iff (le_of_lt (ha1_lt i (kL i))) (Nat.lt_of_succ_lt (hbx (kL i))) v).mp h1
      obtain ⟨q2, _, _, hq2, hveq⟩ := (Path.mem_subpath_verts_iff (le_of_lt (hb1_lt i (kL i))) (Nat.lt_of_succ_lt (hby (kL i))) _).mp h2
      have hd := hR_disj (idxX (kL i)) (idxY (kL i)) (by intro h; have := congrArg Fin.val h; dsimp [idxX, idxY] at this; omega)
      rw [hR_X, hR_Y] at hd; exact Set.disjoint_left.mp hd (List.getElem_mem hq1) (hveq ▸ List.getElem_mem hq2)
    have h := planarOuterSplit_mixed (E_O := (T.outerSubgraph arcChoice rc.Γ_g).edges) (E_R := E_rect)
      (V_C := {v | v ∈ (C (ringAt i)).verts}) (Ω_set := {v | v ∈ rc.Ω_g}) (inX' := inX') (inY' := inY')
      (D := D2 i) (Pmid := Pmid i (kL i)) (segX := segX2 i) (arc := (arc2 i).reverse) (segY := segY2 i)
      (pushR := rc.emb.pushPath (railSub (kL i)))
      (Path.subpath_isPathIn (hRadX_orth (kL i)).1.1 (le_of_lt (ha1_lt i (kL i))) (Nat.lt_of_succ_lt (hbx (kL i))))
      (Path.reverse_isPathIn ha_path)
      (Path.subpath_isPathIn (hRadY_orth (kL i)).1.1 (le_of_lt (hb1_lt i (kL i))) (Nat.lt_of_succ_lt (hby (kL i))))
      (by simpa [Path.reverse] using ha_len2)
      (fun e he => hbx_E (kL i) (by dsimp [kL]; omega) (by dsimp [kL]; have := i.2; omega) e (hsub_e _ (le_of_lt (ha1_lt i (kL i))) (Nat.lt_of_succ_lt (hbx (kL i))) (hRadX_orth (kL i)).1.1.2.2.1 e he))
      (fun e he => hCr_edges_Og i e ((hCori_edges_iff i e).mp (harc2_eC i e (List.mem_reverse.mp he))))
      (fun e he => hby_E (kL i) (by dsimp [kL]; omega) (by dsimp [kL]; have := i.2; omega) e (hsub_e _ (le_of_lt (hb1_lt i (kL i))) (Nat.lt_of_succ_lt (hby (kL i))) (hRadY_orth (kL i)).1.1.2.2.1 e he))
      (fun v hv => hbx_Ω_inX (kL i) (by dsimp [kL]; omega) (by dsimp [kL]; have := i.2; omega) v
        (hsub_v _ (le_of_lt (ha1_lt i (kL i))) (Nat.lt_of_succ_lt (hbx (kL i))) v hv))
      (fun v hv => hby_Ω_inY (kL i) (by dsimp [kL]; omega) (by dsimp [kL]; have := i.2; omega) v
        (hsub_v _ (le_of_lt (hb1_lt i (kL i))) (Nat.lt_of_succ_lt (hby (kL i))) v hv))
      (fun v hv => hCr_miss_Ωg i v (harc2_inC i v (List.mem_reverse.mp hv)))
      ((Path.subpath_first (le_of_lt (ha1_lt i (kL i))) (Nat.lt_of_succ_lt (hbx (kL i)))).trans (hqX_eq i (kL i)).symm |>.trans ha_l.symm |>.trans (Path.reverse_first ha_path.1).symm)
      ((Path.subpath_first (le_of_lt (hb1_lt i (kL i))) (Nat.lt_of_succ_lt (hby (kL i)))).trans (hqY_eq i (kL i)).symm |>.trans ha_f.symm |>.trans (Path.reverse_last ha_path.1).symm)
      hXY_s (fun v hv => harc2_inC i v (List.mem_reverse.mp hv))
      ((hPmid_f i (kL i)).trans (hqX_eq i (kL i)).symm |>.trans ha_l.symm |>.trans (Path.reverse_first ha_path.1).symm)
      ((hPmid_l i (kL i)).trans (hqY_eq i (kL i)).symm |>.trans ha_f.symm |>.trans (Path.reverse_last ha_path.1).symm)
      (hPmid_v i (kL i)) (fun e => by simp only [Pmid, segX2, segY2, Path.append, Path.reverse, List.mem_append, List.mem_reverse]; exact or_assoc)
      (hPmid_C_only i (kL i))
      (fun v => (hD2_props i).2.1 v |>.trans (or_congr_left List.mem_reverse.symm))
      (fun e => (hD2_props i).2.2 e |>.trans (or_congr_left List.mem_reverse.symm))
      (fun v hv1 hv2 => (hbx_disj_self (kL i) v (hsub_v _ (le_of_lt (ha1_lt i (kL i))) (Nat.lt_of_succ_lt (hbx (kL i))) v hv1) hv2).trans hX_last.symm)
      (fun v hv1 hv2 => (hby_disj_self (kL i) v (hsub_v _ (le_of_lt (hb1_lt i (kL i))) (Nat.lt_of_succ_lt (hby (kL i))) v hv1) hv2).trans hY_last.symm)
      (fun v hv => hCr_miss_push i (kL i) v (harc2_inC i v (List.mem_reverse.mp hv)))
    exact ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.1.trans hX_last, h.2.2.2.1.trans hY_last, h.2.2.2.2.2⟩
  have hgap_arc1 : ∀ (i : Fin (3 * n + 2)) (w : Fin g1 → ℕ),
      (∀ j, w j ∈ ((radG1 j).subpath 0 (fg1 j)).verts ∧ w j ∈ (D1 i).verts) →
      (List.ofFn w).Sublist (arc1 i).verts := fun i w hw =>
    gap_sublist_arcFwd_m (hCori_cyc i) (rot i) (hqXY_lt i (kR i)) (hqY_ltL i (kR i)) R_all (lo i) (hi i)
      (hhi_lt i) (hcontact_iff i) idxG1 (fun _ _ h => Fin.mk_lt_mk.mpr (by omega))
      (fun j => lt_of_le_of_lt (hqX_hi i (kR i)) (hhi_lt i (idxX (kR i)) (idxG1 j) (Fin.mk_lt_mk.mpr (by omega))))
      (fun j => lt_of_lt_of_le (hhi_lt i (idxG1 j) (idxY (kR i)) (Fin.mk_lt_mk.mpr (by omega))) (hqY_lo i (kR i)))
      w (fun j => by
        rcases ((hD1_props i).2.1 (w j)).mp (hw j).2 with ha | hm
        · rw [hR_G1]; exact ((hG1_rings j (ringAt i) (hring_gt i)).2 (w j)).mp ⟨(hw j).1, harc1_inC i _ ha⟩
        · exfalso
          exact Set.disjoint_left.mp (hgap_miss_full (kR i) (radG1 j) (fg1 j) (hfg1 j) (hG1_out j)
            (by have := hR_disj (idxG1 j) (idxX (kR i)) (by intro h; have := congrArg Fin.val h; dsimp [idxG1, idxX] at this; omega); rwa [hR_G1, hR_X] at this)
            (by have := hR_disj (idxG1 j) (idxY (kR i)) (by intro h; have := congrArg Fin.val h; dsimp [idxG1, idxY] at this; omega); rwa [hR_G1, hR_Y] at this))
            (hPmid_sub_full i (kR i) _ hm) (hw j).1)
  have hgap_arc2 : ∀ (i : Fin (3 * n + 2)) (w : Fin g2 → ℕ),
      (∀ j, w j ∈ ((radG2 j).subpath 0 (fg2 j)).verts ∧ w j ∈ (D2 i).verts) →
      (List.ofFn w).Sublist (arc2 i).verts := fun i w hw =>
    gap_sublist_arcWrap_m (hCori_cyc i) (rot i) (hqXY_lt i (kL i)) (hqY_ltL i (kL i)) R_all (lo i) (hi i)
      (hhi_lt i) (hcontact_iff i) idxG2 (fun _ _ h => Fin.mk_lt_mk.mpr (by omega))
      (fun j => lt_of_le_of_lt (hqY_hi i (kL i)) (hhi_lt i (idxY (kL i)) (idxG2 j) (Fin.mk_lt_mk.mpr (by omega))))
      w (fun j => by
        rcases ((hD2_props i).2.1 (w j)).mp (hw j).2 with ha | hm
        · rw [hR_G2]; exact ((hG2_rings j (ringAt i) (hring_gt i)).2 (w j)).mp ⟨(hw j).1, harc2_inC i _ ha⟩
        · exfalso
          exact Set.disjoint_left.mp (hgap_miss_full (kL i) (radG2 j) (fg2 j) (hfg2 j) (hG2_out j)
            (by have := hR_disj (idxG2 j) (idxX (kL i)) (by intro h; have := congrArg Fin.val h; dsimp [idxG2, idxX] at this; omega); rwa [hR_G2, hR_X] at this)
            (by have := hR_disj (idxG2 j) (idxY (kL i)) (by intro h; have := congrArg Fin.val h; dsimp [idxG2, idxY] at this; omega); rwa [hR_G2, hR_Y] at this))
            (hPmid_sub_full i (kL i) _ hm) (hw j).1)
  -- Assemble `PlanarMixedCyclesOut`:
  let out : PlanarMixedCyclesOut T hR arcChoice hn hs hN hg_room rc radX radY bx by_ hbx hby
      railSub E_rect inX' inY' radG1 radG2 := {
    D1 := D1, D2 := D2, fg1 := fg1, fg2 := fg2, hfg1 := hfg1, hfg2 := hfg2
    hD_cyc := fun i => ⟨(hD1_props i).1, (hD2_props i).1⟩
    hD_E := fun i => ⟨fun e he => by
        rcases ((hPout1_spec i).2.2.2.2.2.2.1 e).mp he with h1 | h2
        · exact (hPout1_spec i).2.2.1 e h1
        · exact Or.inr (hrailSub_Erect (kR i) (by dsimp [kR]; have := i.2; omega) (by dsimp [kR]; omega) e h2),
      fun e he => by
        rcases ((hPout2_spec i).2.2.2.2.2.2.1 e).mp he with h1 | h2
        · exact (hPout2_spec i).2.2.1 e h1
        · exact Or.inr (hrailSub_Erect (kL i) (by dsimp [kL]; omega) (by dsimp [kL]; have := i.2; omega) e h2)⟩
    hD_parts := fun i => ⟨fun v hv => ((hD1_props i).2.1 v).mp hv |>.imp (harc1_inC i v) (hPmid_sub_full i (kR i) v),
      fun v hv => ((hD2_props i).2.1 v).mp hv |>.imp (harc2_inC i v) (hPmid_sub_full i (kL i) v)⟩
    hD_enc := fun i => ⟨fun v hv => by
        rcases ((hD1_props i).2.1 v).mp hv with ha | hm
        · exact hCr_in_next i v (harc1_inC i v ha)
        · exact (hN.fullTrace_inner_mono arcChoice (Fin.mk_le_mk.mpr (by omega))).1 (hPmid_I i (kR i) v hm),
      fun v hv => by
        rcases ((hD2_props i).2.1 v).mp hv with ha | hm
        · exact hCr_in_next i v (harc2_inC i v ha)
        · exact (hN.fullTrace_inner_mono arcChoice (Fin.mk_le_mk.mpr (by omega))).1 (hPmid_I i (kL i) v hm)⟩
    hD_disj := fun i j hij => by
      have hne_val : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      have hpair : ∀ (a b : Fin (3 * n + 2)), a.1 < b.1 →
          Disjoint {v | v ∈ (D1 a).verts} {v | v ∈ (D1 b).verts} ∧
          Disjoint {v | v ∈ (D2 a).verts} {v | v ∈ (D2 b).verts} := fun a b hab => by
        have hlt_r : ringAt a < ringAt b := Fin.mk_lt_mk.mpr (by omega)
        have hpart := T.lemma_10_3_part1 hR hCyl arcChoice hN hlt_r
        refine ⟨Set.disjoint_left.mpr fun v hva hvb => ?_, Set.disjoint_left.mpr fun v hva hvb => ?_⟩
        · rcases ((hD1_props b).2.1 v).mp hvb with hab' | hmb
          · exact Set.disjoint_left.mp hpart.1
              (((hD1_props a).2.1 v).mp hva |>.elim (fun ha => Or.inr (harc1_inC a v ha)) (fun hm => Or.inl (hPmid_I a (kR a) v hm)))
              (Or.inr (harc1_inC b v hab'))
          · exact Set.disjoint_left.mp (hfull_miss_D1 a (kR b) (by dsimp [kR]; omega)) (hPmid_sub_full b (kR b) v hmb) hva
        · rcases ((hD2_props b).2.1 v).mp hvb with hab' | hmb
          · exact Set.disjoint_left.mp hpart.1
              (((hD2_props a).2.1 v).mp hva |>.elim (fun ha => Or.inr (harc2_inC a v ha)) (fun hm => Or.inl (hPmid_I a (kL a) v hm)))
              (Or.inr (harc2_inC b v hab'))
          · exact Set.disjoint_left.mp (hfull_miss_D2 a (kL b) (by dsimp [kL]; omega)) (hPmid_sub_full b (kL b) v hmb) hva
      rcases lt_or_gt_of_ne hne_val with h | h
      · exact hpair i j h
      · exact ⟨(hpair j i h).1.symm, (hpair j i h).2.symm⟩
    hD12_disj := fun i j => by
      rw [Set.disjoint_left]; intro v hv1 hv2
      rcases ((hD1_props i).2.1 v).mp hv1 with ha1 | hm1
      · rcases ((hD2_props j).2.1 v).mp hv2 with ha2 | hm2
        · by_cases hij : i = j
          · subst hij
            obtain ⟨_, _, _, _, h1v, _⟩ := rotArcFwd_props (hCori_cyc i) (rot i) (hqXY_lt i (kR i)) (hqY_ltL i (kR i))
            obtain ⟨_, _, _, _, h2v, _⟩ := rotArcWrap_props (hCori_cyc i) (rot i) (hqXY_lt i (kL i)) (hqY_ltL i (kL i))
            obtain ⟨q1, _, h1a, h1b, hq1⟩ := (h1v v).mp ha1
            obtain ⟨q2, _, h2c, hq2⟩ := (h2v v).mp ha2
            have hqeq : q1 = q2 := (List.Nodup.getElem_inj_iff (List.nodup_rotate.mpr (hCori_cyc i).2.2.1)).mp (hq1.trans hq2.symm)
            have hx := hhi_lt i (idxX (kL i)) (idxX (kR i)) (Fin.mk_lt_mk.mpr (by dsimp [idxX, kL, kR]; have := i.2; omega))
            have hy := hhi_lt i (idxY (kR i)) (idxY (kL i)) (Fin.mk_lt_mk.mpr (by dsimp [idxY, kL, kR]; have := i.2; omega))
            have := hqX_hi i (kL i); have := hqX_lo i (kR i); have := hqY_hi i (kR i); have := hqY_lo i (kL i)
            rcases h2c with h2a | h2b <;> omega
          · rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
            · exact Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN (Fin.mk_lt_mk.mpr (by dsimp [ringAt]; omega : (ringAt i).1 < (ringAt j).1))).1
                (Or.inr (harc1_inC i v ha1)) (Or.inr (harc2_inC j v ha2))
            · exact Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN (Fin.mk_lt_mk.mpr (by dsimp [ringAt]; omega : (ringAt j).1 < (ringAt i).1))).1
                (Or.inr (harc2_inC j v ha2)) (Or.inr (harc1_inC i v ha1))
        · exact Set.disjoint_left.mp (hfull_miss_D1 i (kL j) (by dsimp [kL]; have := i.2; have := j.2; omega))
            (hPmid_sub_full j (kL j) v hm2) hv1
      · exact Set.disjoint_left.mp (hfull_miss_D2 j (kR i) (by dsimp [kR]; have := i.2; have := j.2; omega))
          (hPmid_sub_full i (kR i) v hm1) hv2
    hmid_D := fun m i =>
      ⟨hfull_miss_D1 i ⟨3 * n + 4 + m.1, by omega⟩ (by dsimp only; have := m.2; have := i.2; omega),
       hfull_miss_D2 i ⟨3 * n + 4 + m.1, by omega⟩ (by dsimp only; have := m.2; have := i.2; omega)⟩
    hmid_G := fun m =>
      let km : Fin (8 * n) := ⟨3 * n + 4 + m.1, by omega⟩
      ⟨fun j => hgap_miss_full km (radG1 j) (fg1 j) (hfg1 j) (hG1_out j)
        (by have := hR_disj (idxG1 j) (idxX km) (by intro h; have := congrArg Fin.val h; dsimp [idxG1, idxX] at this; omega); rwa [hR_G1, hR_X] at this)
        (by have := hR_disj (idxG1 j) (idxY km) (by intro h; have := congrArg Fin.val h; dsimp [idxG1, idxY] at this; omega); rwa [hR_G1, hR_Y] at this),
       fun j => hgap_miss_full km (radG2 j) (fg2 j) (hfg2 j) (hG2_out j)
        (by have := hR_disj (idxG2 j) (idxX km) (by intro h; have := congrArg Fin.val h; dsimp [idxG2, idxX] at this; omega); rwa [hR_G2, hR_X] at this)
        (by have := hR_disj (idxG2 j) (idxY km) (by intro h; have := congrArg Fin.val h; dsimp [idxG2, idxY] at this; omega); rwa [hR_G2, hR_Y] at this)⟩
    hG1_trim := fun j => ⟨hfg1_Ω j, hfg1_Cg j, hfg1_pre j, hG1_out j, fun i => by
      have hmiss_R : Disjoint {v | v ∈ ((radG1 j).subpath 0 (fg1 j)).verts} {v | v ∈ (Pmid i (kR i)).verts} :=
        Set.disjoint_left.mpr fun v hvG hvM => Set.disjoint_left.mp
          (hgap_miss_full (kR i) (radG1 j) (fg1 j) (hfg1 j) (hG1_out j)
            (by have := hR_disj (idxG1 j) (idxX (kR i)) (by intro h; have := congrArg Fin.val h; dsimp [idxG1, idxX] at this; omega); rwa [hR_G1, hR_X] at this)
            (by have := hR_disj (idxG1 j) (idxY (kR i)) (by intro h; have := congrArg Fin.val h; dsimp [idxG1, idxY] at this; omega); rwa [hR_G1, hR_Y] at this))
          (hPmid_sub_full i (kR i) v hvM) hvG
      have hmiss_L : Disjoint {v | v ∈ ((radG1 j).subpath 0 (fg1 j)).verts} {v | v ∈ (Pmid i (kL i)).verts} :=
        Set.disjoint_left.mpr fun v hvG hvM => Set.disjoint_left.mp
          (hgap_miss_full (kL i) (radG1 j) (fg1 j) (hfg1 j) (hG1_out j)
            (by have := hR_disj (idxG1 j) (idxX (kL i)) (by intro h; have := congrArg Fin.val h; dsimp [idxG1, idxX] at this; omega); rwa [hR_G1, hR_X] at this)
            (by have := hR_disj (idxG1 j) (idxY (kL i)) (by intro h; have := congrArg Fin.val h; dsimp [idxG1, idxY] at this; omega); rwa [hR_G1, hR_Y] at this))
          (hPmid_sub_full i (kL i) v hvM) hvG
      have hV_iff : ∀ v, (v ∈ ((radG1 j).subpath 0 (fg1 j)).verts ∧ v ∈ (D1 i).verts) ↔
          (v ∈ (radG1 j).verts ∧ v ∈ (C (ringAt i)).verts) := fun v => by
        constructor
        · rintro ⟨hvP, hvD⟩
          rcases ((hD1_props i).2.1 v).mp hvD with ha | hm
          · exact ((hG1_rings j (ringAt i) (hring_gt i)).2 v).mp ⟨hvP, harc1_inC i v ha⟩
          · exact (Set.disjoint_left.mp hmiss_R hvP hm).elim
        · intro hRC
          have hvP := ((hG1_rings j (ringAt i) (hring_gt i)).2 v).mpr hRC |>.1
          obtain ⟨q, hq_lo, hq_hi, hq_lt, hq_eq⟩ := (hcontact_iff i (idxG1 j) v).mp ⟨by rw [hR_G1]; exact hRC.1, hRC.2⟩
          obtain ⟨_, _, _, _, ha_v, _⟩ := rotArcFwd_props (hCori_cyc i) (rot i) (hqXY_lt i (kR i)) (hqY_ltL i (kR i))
          have h1 := hhi_lt i (idxX (kR i)) (idxG1 j) (Fin.mk_lt_mk.mpr (by omega))
          have h2 := hhi_lt i (idxG1 j) (idxY (kR i)) (Fin.mk_lt_mk.mpr (by omega))
          have := hqX_hi i (kR i); have := hqY_lo i (kR i)
          exact ⟨hvP, ((hD1_props i).2.1 v).mpr (Or.inl ((ha_v v).mpr ⟨q, by rwa [List.length_rotate] at hq_lt, by omega, by omega, hq_eq⟩))⟩
      have hL := (hCori_cyc i).1
      obtain ⟨hne_ar, hsteps_ar, hmod_ar⟩ := rotArc_mod_fwd hL (rot i) (hqXY_lt i (kR i)) (hqY_ltL i (kR i))
      have horth := gapRadial_orth_to_arcCycle (hCori_cyc i) (hCori_edges_iff i) (hG1_out j)
        (hG1_rings j (ringAt i) (hring_gt i)).1
        (fun v => (hV_iff v).trans ((hG1_rings j (ringAt i) (hring_gt i)).2 v).symm)
        (fun e heD => by
          rcases ((hD1_props i).2.2 e).mp heD with ha | hm
          · exact Or.inl (harc1_eC i e ha)
          · exact Or.inr fun q heq => disjoint_paths_no_shared_edge (hG1_out j) (hPmid_path i (kR i)) hmiss_R hm q heq)
        (Nat.mod_lt _ hL) (Nat.mod_lt _ hL) hne_ar
        (fun e he => ((hD1_props i).2.2 e).mpr (Or.inl he))
        (fun v hvP hvC => by
          have hvR := ((hG1_rings j (ringAt i) (hring_gt i)).2 v).mp ⟨hvP, hvC⟩ |>.1
          obtain ⟨qu, hqu_lo, hqu_hi, hqu_lt, hqu_eq⟩ := (hcontact_iff i (idxG1 j) v).mp ⟨hR_G1 j ▸ hvR, hvC⟩
          have h1 := hhi_lt i (idxX (kR i)) (idxG1 j) (Fin.mk_lt_mk.mpr (by omega))
          have h2 := hhi_lt i (idxG1 j) (idxY (kR i)) (Fin.mk_lt_mk.mpr (by omega))
          have := hqX_hi i (kR i); have := hqY_lo i (kR i)
          refine ⟨qu - qX i (kR i), by rw [hsteps_ar]; omega, ?_⟩
          rw [← hqu_eq, List.getElem_rotate, Nat.add_comm qu (rot i)]
          congr 1; rw [hmod_ar (qu - qX i (kR i)) (by omega), show qX i (kR i) + (qu - qX i (kR i)) = qu by omega])
      have hmiss2 : Disjoint {v | v ∈ ((radG1 j).subpath 0 (fg1 j)).verts} {v | v ∈ (D2 i).verts} :=
        Set.disjoint_left.mpr fun v hvP hvD2 => by
          rcases ((hD2_props i).2.1 v).mp hvD2 with ha2 | hm2
          · obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) (hfg1 j) v).mp hvP
            exact Set.disjoint_left.mp (harc2_miss i (idxG1 j) ⟨Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega)⟩) ha2 (by rw [hR_G1]; exact List.getElem_mem hqlt)
          · exact Set.disjoint_left.mp hmiss_L hvP hm2
      exact ⟨horth, hV_iff, hmiss2⟩⟩
    hG2_trim := fun j => ⟨hfg2_Ω j, hfg2_Cg j, hfg2_pre j, hG2_out j, fun i => by
      have hmiss_R : Disjoint {v | v ∈ ((radG2 j).subpath 0 (fg2 j)).verts} {v | v ∈ (Pmid i (kR i)).verts} :=
        Set.disjoint_left.mpr fun v hvG hvM => Set.disjoint_left.mp
          (hgap_miss_full (kR i) (radG2 j) (fg2 j) (hfg2 j) (hG2_out j)
            (by have := hR_disj (idxG2 j) (idxX (kR i)) (by intro h; have := congrArg Fin.val h; dsimp [idxG2, idxX] at this; omega); rwa [hR_G2, hR_X] at this)
            (by have := hR_disj (idxG2 j) (idxY (kR i)) (by intro h; have := congrArg Fin.val h; dsimp [idxG2, idxY] at this; omega); rwa [hR_G2, hR_Y] at this))
          (hPmid_sub_full i (kR i) v hvM) hvG
      have hmiss_L : Disjoint {v | v ∈ ((radG2 j).subpath 0 (fg2 j)).verts} {v | v ∈ (Pmid i (kL i)).verts} :=
        Set.disjoint_left.mpr fun v hvG hvM => Set.disjoint_left.mp
          (hgap_miss_full (kL i) (radG2 j) (fg2 j) (hfg2 j) (hG2_out j)
            (by have := hR_disj (idxG2 j) (idxX (kL i)) (by intro h; have := congrArg Fin.val h; dsimp [idxG2, idxX] at this; omega); rwa [hR_G2, hR_X] at this)
            (by have := hR_disj (idxG2 j) (idxY (kL i)) (by intro h; have := congrArg Fin.val h; dsimp [idxG2, idxY] at this; omega); rwa [hR_G2, hR_Y] at this))
          (hPmid_sub_full i (kL i) v hvM) hvG
      have hV_iff : ∀ v, (v ∈ ((radG2 j).subpath 0 (fg2 j)).verts ∧ v ∈ (D2 i).verts) ↔
          (v ∈ (radG2 j).verts ∧ v ∈ (C (ringAt i)).verts) := fun v => by
        constructor
        · rintro ⟨hvP, hvD⟩
          rcases ((hD2_props i).2.1 v).mp hvD with ha | hm
          · exact ((hG2_rings j (ringAt i) (hring_gt i)).2 v).mp ⟨hvP, harc2_inC i v ha⟩
          · exact (Set.disjoint_left.mp hmiss_L hvP hm).elim
        · intro hRC
          have hvP := ((hG2_rings j (ringAt i) (hring_gt i)).2 v).mpr hRC |>.1
          obtain ⟨q, hq_lo, _, hq_lt, hq_eq⟩ := (hcontact_iff i (idxG2 j) v).mp ⟨by rw [hR_G2]; exact hRC.1, hRC.2⟩
          obtain ⟨_, _, _, _, ha_v, _⟩ := rotArcWrap_props (hCori_cyc i) (rot i) (hqXY_lt i (kL i)) (hqY_ltL i (kL i))
          have h1 := hhi_lt i (idxY (kL i)) (idxG2 j) (Fin.mk_lt_mk.mpr (by omega))
          have := hqY_hi i (kL i)
          exact ⟨hvP, ((hD2_props i).2.1 v).mpr (Or.inl ((ha_v v).mpr ⟨q, by rwa [List.length_rotate] at hq_lt, Or.inl (by omega), hq_eq⟩))⟩
      have hL := (hCori_cyc i).1
      obtain ⟨hne_ar, hsteps_ar, hmod_ar⟩ := rotArc_mod_wrap hL (rot i) (hqXY_lt i (kL i)) (hqY_ltL i (kL i))
      have horth := gapRadial_orth_to_arcCycle (hCori_cyc i) (hCori_edges_iff i) (hG2_out j)
        (hG2_rings j (ringAt i) (hring_gt i)).1
        (fun v => (hV_iff v).trans ((hG2_rings j (ringAt i) (hring_gt i)).2 v).symm)
        (fun e heD => by
          rcases ((hD2_props i).2.2 e).mp heD with ha | hm
          · exact Or.inl (harc2_eC i e ha)
          · exact Or.inr fun q heq => disjoint_paths_no_shared_edge (hG2_out j) (hPmid_path i (kL i)) hmiss_L hm q heq)
        (Nat.mod_lt _ hL) (Nat.mod_lt _ hL) hne_ar
        (fun e he => ((hD2_props i).2.2 e).mpr (Or.inl he))
        (fun v hvP hvC => by
          have hvR := ((hG2_rings j (ringAt i) (hring_gt i)).2 v).mp ⟨hvP, hvC⟩ |>.1
          obtain ⟨qu, hqu_lo, _, hqu_lt, hqu_eq⟩ := (hcontact_iff i (idxG2 j) v).mp ⟨hR_G2 j ▸ hvR, hvC⟩
          have hqu_ltL : qu < (Cori i).verts.length := by rwa [List.length_rotate] at hqu_lt
          have h1 := hhi_lt i (idxY (kL i)) (idxG2 j) (Fin.mk_lt_mk.mpr (by omega))
          have := hqY_hi i (kL i)
          refine ⟨qu - qY i (kL i), by rw [hsteps_ar]; omega, ?_⟩
          rw [← hqu_eq, List.getElem_rotate, Nat.add_comm qu (rot i)]
          congr 1; rw [hmod_ar (qu - qY i (kL i)) (by omega), show qY i (kL i) + (qu - qY i (kL i)) = qu by omega, Nat.mod_eq_of_lt hqu_ltL])
      have hmiss1 : Disjoint {v | v ∈ ((radG2 j).subpath 0 (fg2 j)).verts} {v | v ∈ (D1 i).verts} :=
        Set.disjoint_left.mpr fun v hvP hvD1 => by
          rcases ((hD1_props i).2.1 v).mp hvD1 with ha1 | hm1
          · obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) (hfg2 j) v).mp hvP
            exact Set.disjoint_left.mp (harc1_miss i (idxG2 j) (Or.inr (Fin.mk_lt_mk.mpr (by omega)))) ha1 (by rw [hR_G2]; exact List.getElem_mem hqlt)
          · exact Set.disjoint_left.mp hmiss_R hvP hm1
      exact ⟨horth, hV_iff, hmiss1⟩⟩
    Pout1 := Pout1, Pout2 := Pout2
    hPout1 := fun i =>
      let hs := hPout1_spec i
      ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
       hs.2.2.2.2.2.2.2.1, fun w hw => (hgap_arc1 i w hw).trans hs.2.2.2.2.2.2.2.2.1,
       hs.2.2.2.2.2.2.2.2.2⟩
    hPout2 := fun i =>
      let hs := hPout2_spec i
      ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
       hs.2.2.2.2.2.2.2.1, fun w hw => (List.reverse_sublist.mpr (hgap_arc2 i w hw)).trans hs.2.2.2.2.2.2.2.2.1,
       hs.2.2.2.2.2.2.2.2.2⟩
    hfull_miss1 := hfull_miss_D1
    hfull_miss2 := hfull_miss_D2
    hD_miss_next := fun i =>
      let r_next : Fin s := ⟨g.1 + 2 + i.1, by have := i.2; omega⟩
      have hlt : ringAt i < r_next := Fin.mk_lt_mk.mpr (by omega)
      have hpart := T.lemma_10_3_part1 hR hCyl arcChoice hN hlt
      ⟨Set.disjoint_left.mpr fun v hvD hvC =>
          Set.disjoint_left.mp hpart.1 (((hD1_props i).2.1 v).mp hvD |>.elim (fun ha => Or.inr (harc1_inC i v ha)) (fun hm => Or.inl (hPmid_I i (kR i) v hm))) (Or.inr hvC),
       Set.disjoint_left.mpr fun v hvD hvC =>
          Set.disjoint_left.mp hpart.1 (((hD2_props i).2.1 v).mp hvD |>.elim (fun ha => Or.inr (harc2_inC i v ha)) (fun hm => Or.inl (hPmid_I i (kL i) v hm))) (Or.inr hvC)⟩ }
  exact ⟨{
    out := out
    a1 := a1, b1 := b1, ha1_lt := ha1_lt, hb1_lt := hb1_lt, ha1_C := ha1_C, hb1_C := hb1_C
    hPmid_e := fun i k e he => (hPmid_e i k e he).2.1
    arc1 := arc1, arc2 := arc2
    hD1_eq := fun _ => rfl, hD2_eq := fun _ => rfl
    harc1_path := fun i => (rotArcFwd_props (hCori_cyc i) (rot i) (hqXY_lt i (kR i)) (hqY_ltL i (kR i))).1
    harc1_first := fun i => (rotArcFwd_props (hCori_cyc i) (rot i) (hqXY_lt i (kR i)) (hqY_ltL i (kR i))).2.2.1.trans (hqX_eq i (kR i))
    harc1_last := fun i => (rotArcFwd_props (hCori_cyc i) (rot i) (hqXY_lt i (kR i)) (hqY_ltL i (kR i))).2.2.2.1.trans (hqY_eq i (kR i))
    harc1_inC := harc1_inC
    harc1_eC := fun i e he => (hCori_edges_iff i e).mp (harc1_eC i e he)
    harc1_miss_kL := fun i =>
      ⟨hR_X (kL i) ▸ harc1_miss i (idxX (kL i)) (Or.inl (Fin.mk_lt_mk.mpr (by dsimp [idxX, kL, kR]; have := i.2; omega))),
       hR_Y (kL i) ▸ harc1_miss i (idxY (kL i)) (Or.inr (Fin.mk_lt_mk.mpr (by dsimp [idxY, kL, kR]; have := i.2; omega)))⟩
    harc2_path := fun i => (rotArcWrap_props (hCori_cyc i) (rot i) (hqXY_lt i (kL i)) (hqY_ltL i (kL i))).1
    harc2_first := fun i => (rotArcWrap_props (hCori_cyc i) (rot i) (hqXY_lt i (kL i)) (hqY_ltL i (kL i))).2.2.1.trans (hqY_eq i (kL i))
    harc2_last := fun i => (rotArcWrap_props (hCori_cyc i) (rot i) (hqXY_lt i (kL i)) (hqY_ltL i (kL i))).2.2.2.1.trans (hqX_eq i (kL i))
    harc2_inC := harc2_inC
    harc2_eC := fun i e he => (hCori_edges_iff i e).mp (harc2_eC i e he)
    harc2_miss_kR := fun i =>
      ⟨hR_X (kR i) ▸ harc2_miss i (idxX (kR i)) ⟨Fin.mk_lt_mk.mpr (by dsimp [idxX, kL, kR]; have := i.2; omega),
         Fin.mk_lt_mk.mpr (by dsimp [idxX, idxY, kL, kR]; have := i.2; omega)⟩,
       hR_Y (kR i) ▸ harc2_miss i (idxY (kR i)) ⟨Fin.mk_lt_mk.mpr (by dsimp [idxX, idxY, kL, kR]; have := i.2; omega),
         Fin.mk_lt_mk.mpr (by dsimp [idxY, kL, kR]; have := i.2; omega)⟩⟩
    hgap_D1 := fun i w hw =>
      let ha := rotArcFwd_props (hCori_cyc i) (rot i) (hqXY_lt i (kR i)) (hqY_ltL i (kR i))
      (hgap_arc1 i w hw).trans (first_sublist_glueTwo_m ha.2.1
        (by change 2 ≤ (Pmid i (kR i)).verts.reverse.length; rw [List.length_reverse]; exact hPmid_len2 i (kR i))
        (by rw [ha.2.2.2.1, hqY_eq i (kR i), Path.reverse_first (hPmid_path i (kR i)).1, hPmid_l i (kR i)]))
    hgap_D2 := fun i w hw =>
      let ha := rotArcWrap_props (hCori_cyc i) (rot i) (hqXY_lt i (kL i)) (hqY_ltL i (kL i))
      (hgap_arc2 i w hw).trans (first_sublist_glueTwo_m ha.2.1
        (hPmid_len2 i (kL i))
        (by rw [ha.2.2.2.1, hqX_eq i (kL i), hPmid_f i (kL i)])) }⟩

/-- Builds `PlanarMixedCyclesOut` without requiring `hbx_O` / `hbx_Oe`: restricted radial prefixes
may dip into `E_rect` between their first and last `rc.Ω_g` contacts on `C_g`, as long as edges stay
in `O(Γ_g).edges ∪ E_rect`, `rc.Ω_g`-vertices on inner paths (`2 ≤ k ≤ 8n - 3`) stay in `inX'`/
`inY'`, and distinct full paths are vertex-disjoint. -/
theorem buildPlanarFaceCycles_mixed {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s n : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {g : Fin s} (hg_room : g.1 + 3 * n + 3 < s)
    (rc : RingCropData T hR arcChoice hN g)
    (radX radY : Fin (8 * n) → Path)
    (hRadX_orth : ∀ k : Fin (8 * n), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radX k))
    (hRadY_orth : ∀ k : Fin (8 * n), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radY k))
    (bx by_ : Fin (8 * n) → ℕ)
    (hbx : ∀ k, bx k + 1 < (radX k).verts.length)
    (hby : ∀ k, by_ k + 1 < (radY k).verts.length)
    (hbx_Cg : ∀ k, (radX k).verts[bx k]'(Nat.lt_of_succ_lt (hbx k)) ∈ (C g).verts)
    (hby_Cg : ∀ k, (radY k).verts[by_ k]'(Nat.lt_of_succ_lt (hby k)) ∈ (C g).verts)
    (E_rect inX' inY' : Set ℕ)
    (hbx_E : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ e ∈ ((radX k).subpath 0 (bx k)).edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ E_rect)
    (hby_E : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ e ∈ ((radY k).subpath 0 (by_ k)).edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ E_rect)
    (hbx_Ω_inX : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ v ∈ ((radX k).subpath 0 (bx k)).verts, v ∈ rc.Ω_g → v ∈ inX')
    (hby_Ω_inY : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ v ∈ ((radY k).subpath 0 (by_ k)).verts, v ∈ rc.Ω_g → v ∈ inY')
    (railSub : Fin (8 * n) → Path)
    (hrailSub_path : ∀ k, (railSub k).IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n} {e | e < rc.S_g.graph.m})
    (hrailSub_proper : ∀ k, ∀ v ∈ (railSub k).inner, v ∉ rc.S_g.sites)
    (hrailSub_first : ∀ k, rc.emb.vEmb (railSub k).first = (radX k).verts[bx k]'(Nat.lt_of_succ_lt (hbx k)))
    (hrailSub_last : ∀ k, rc.emb.vEmb (railSub k).last = (radY k).verts[by_ k]'(Nat.lt_of_succ_lt (hby k)))
    (hrailSub_Erect : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ e ∈ (rc.emb.pushPath (railSub k)).edges, e ∈ E_rect)
    (hbx_disj_self : ∀ k, ∀ v ∈ ((radX k).subpath 0 (bx k)).verts, v ∈ (rc.emb.pushPath (railSub k)).verts →
      v = (radX k).verts[bx k]'(Nat.lt_of_succ_lt (hbx k)))
    (hby_disj_self : ∀ k, ∀ v ∈ ((radY k).subpath 0 (by_ k)).verts, v ∈ (rc.emb.pushPath (railSub k)).verts →
      v = (radY k).verts[by_ k]'(Nat.lt_of_succ_lt (hby k)))
    (hfull_disj : ∀ k₁ k₂ : Fin (8 * n), k₁ ≠ k₂ →
      let f₁ := (((radX k₁).subpath 0 (bx k₁)).append (rc.emb.pushPath (railSub k₁))).append ((radY k₁).subpath 0 (by_ k₁)).reverse
      let f₂ := (((radX k₂).subpath 0 (bx k₂)).append (rc.emb.pushPath (railSub k₂))).append ((radY k₂).subpath 0 (by_ k₂)).reverse
      Disjoint {v | v ∈ f₁.verts} {v | v ∈ f₂.verts})
    {g1 g2 : ℕ} (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (hG1_orth : ∀ j : Fin g1, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG1 j))
    (hG2_orth : ∀ j : Fin g2, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG2 j))
    (hAll_disj :
      let all : List Path := List.ofFn radX ++ List.ofFn radG1 ++ (List.ofFn radY).reverse ++ List.ofFn radG2
      ∀ a b : Fin all.length, a ≠ b → Disjoint {v | v ∈ all[a].verts} {v | v ∈ all[b].verts})
    (hAll_cyc :
      let all : List Path := List.ofFn radX ++ List.ofFn radG1 ++ (List.ofFn radY).reverse ++ List.ofFn radG2
      CyclicSublist (all.map Path.first) S.sites) :
    Nonempty (PlanarMixedCyclesOut T hR arcChoice hn hs hN hg_room rc radX radY bx by_ hbx hby
      railSub E_rect inX' inY' radG1 radG2) :=
  let ⟨d⟩ := buildPlanarFaceCycles_mixed_detData T hS hR hCyl arcChoice hn hs hN hg_room rc
    radX radY hRadX_orth hRadY_orth bx by_ hbx hby hbx_Cg hby_Cg E_rect inX' inY'
    hbx_E hby_E hbx_Ω_inX hby_Ω_inY railSub hrailSub_path hrailSub_proper
    hrailSub_first hrailSub_last hrailSub_Erect hbx_disj_self hby_disj_self hfull_disj
    radG1 radG2 hG1_orth hG2_orth hAll_disj hAll_cyc
  ⟨d.out⟩

end

end MinorDecomp
