module

public import MinorDecomp.Nest.DiskPaste
public import MinorDecomp.Surface.RimCycle
public import MinorDecomp.Surface.PasteWords
import MinorDecomp.Wram.FastArithHook

/-!
# Pasting one map into a face of another, on any surface

The proof of Lemma 10.1 (`lem:r5g-local`) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026), pastes the band of
Lemma 10.7 or the disk of Lemma 10.2 into the face of the current cell: it draws a boundary cycle
through the terminals on both sides and identifies the two boundary cycles. `pasteOneHoleN` does
this for maps of any Euler characteristic.
-/

namespace MinorDecomp

private lemma pasteFace_eqvGen_cls {α β : Type*} {r : α → α → Prop} (cls : α → β)
    (hstep : ∀ a b, r a b → cls a = cls b) {a b : α} (h : Relation.EqvGen r a b) :
    cls a = cls b := by
  induction h with
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  | rel _ _ hr => exact hstep _ _ hr

/-- Any face of length `≥ 3` in a closed map whose corners lie at pairwise distinct vertices is a
simple face (no bridge edge can have both sides in the face). -/
private theorem isSimpleFace_of_distinct_corners {M : Map} (hM : M.IsClosed) {r : Fin M.F}
    (h3 : 3 ≤ M.faceLength r)
    (hdist : ∀ i j : Fin (M.faceLength r),
      M.SameVertex (M.faceStep^[i.1] r) (M.faceStep^[j.1] r) → i = j) :
    M.IsSimpleFace r := by
  refine ⟨fun z hzf hzt2 => ?_, hdist⟩
  have hLpos : 0 < M.faceLength r := by omega
  -- Locate the unique corner `i` at `z`'s vertex.
  have hcorner : ∀ w : Fin M.F, M.SameFace r w →
      ∃ i : Fin (M.faceLength r), w = M.faceStep^[i.1] r ∨ w = M.t1 (M.faceStep^[i.1] r) := by
    intro w hwf
    rcases hM.corner_orbit_split hwf with ⟨ho1, _⟩ | ⟨_, ho2⟩
    · obtain ⟨j, hj, rfl⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit ho1
      exact ⟨⟨j, hj⟩, Or.inl rfl⟩
    · obtain ⟨j, hj, hjeq⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit ho2
      exact ⟨⟨j, hj⟩, Or.inr (hM.t1_injective (by rw [hM.t1_t1]; exact hjeq.symm))⟩
  obtain ⟨i, hi⟩ := hcorner z hzf
  obtain ⟨j, hj⟩ := hcorner (M.t2 z) hzt2
  have hvi : M.SameVertex (M.faceStep^[i.1] r) z := by
    rcases hi with h | h
    · rw [h]; exact M.sameVertex_refl _
    · rw [h]; exact M.sameVertex_t1 _
  have hvj : M.SameVertex (M.faceStep^[j.1] r) (M.t2 z) := by
    rcases hj with h | h
    · rw [h]; exact M.sameVertex_refl _
    · rw [h]; exact M.sameVertex_t1 _
  have hij : i = j := hdist i j (hvi.trans ((M.sameVertex_t2 z).trans hvj.symm))
  subst hij
  -- Both `z` and `M.t2 z` lie in `{w, M.t1 w}` where `w = M.faceStep^[i] r`, and `M.t2 z ≠ z`,
  -- so `M.t0 z` and `M.t0 (M.t2 z) = M.t2 (M.t0 z)` connect corners `(i + 1) % L` and
  -- `(i + L - 1) % L`.
  let w := M.faceStep^[i.1] r
  have ht2_eq : M.t2 w = M.t1 w := by
    rcases hi with h1 | h1 <;> rcases hj with h2 | h2
    · exact absurd (h2.trans h1.symm) (hM.t2_ne z)
    · rw [h1] at h2; exact h2
    · have : M.t2 (M.t2 z) = M.t2 w := congrArg M.t2 h2
      rw [hM.t2_t2, h1] at this; exact this.symm
    · exact absurd (h2.trans h1.symm) (hM.t2_ne z)
  let ip : Fin (M.faceLength r) := ⟨(i.1 + 1) % M.faceLength r, Nat.mod_lt _ hLpos⟩
  let im : Fin (M.faceLength r) := ⟨(i.1 + M.faceLength r - 1) % M.faceLength r, Nat.mod_lt _ hLpos⟩
  have hv_ip : M.SameVertex (M.t0 w) (M.faceStep^[ip.1] r) := by
    have hstep : M.t1 (M.t0 w) = M.faceStep^[ip.1] r := by
      dsimp only [w, ip]
      rw [show M.t1 (M.t0 (M.faceStep^[i.1] r)) = M.faceStep^[i.1 + 1] r from
        (Function.iterate_succ_apply' M.faceStep i.1 r).symm]
      exact (M.faceStep_iterate_mod_faceLength r (i.1 + 1)).symm
    rw [← hstep]; exact M.sameVertex_t1 _
  have hv_im : M.SameVertex (M.t0 (M.t1 w)) (M.faceStep^[im.1] r) := by
    have hstep : M.faceStep (M.faceStep^[im.1] r) = w := by
      dsimp only [w, im]
      rw [show M.faceStep (M.faceStep^[(i.1 + M.faceLength r - 1) % M.faceLength r] r) =
          M.faceStep^[(i.1 + M.faceLength r - 1) % M.faceLength r + 1] r from
        (Function.iterate_succ_apply' M.faceStep _ r).symm]
      rw [← M.faceStep_iterate_mod_faceLength r, ← M.faceStep_iterate_mod_faceLength r i.1]
      congr 1
      have h1 : ((i.1 + M.faceLength r - 1) % M.faceLength r + 1) % M.faceLength r =
          (i.1 + M.faceLength r) % M.faceLength r := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [h1, Nat.add_mod_right]
    have h01 : M.t0 (M.t1 w) = M.faceStep^[im.1] r := by
      rw [← hstep]; unfold Map.faceStep; rw [hM.t1_t1, hM.t0_t0]
    rw [h01]; exact M.sameVertex_refl _
  have hsame : M.SameVertex (M.faceStep^[ip.1] r) (M.faceStep^[im.1] r) := by
    have ht02 : M.SameVertex (M.t0 w) (M.t0 (M.t2 w)) := by
      rw [hM.t0_t2]; exact M.sameVertex_t2 _
    rw [ht2_eq] at ht02
    exact hv_ip.symm.trans (ht02.trans hv_im)
  have heq_pm := congrArg Fin.val (hdist ip im hsame)
  dsimp only [ip, im] at heq_pm
  have hi_lt : i.1 < M.faceLength r := i.2
  have hmod_p : (i.1 + 1) % M.faceLength r = if i.1 + 1 < M.faceLength r then i.1 + 1 else 0 := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have : i.1 + 1 = M.faceLength r := by omega
      rw [this, Nat.mod_self]
  have hmod_m : (i.1 + M.faceLength r - 1) % M.faceLength r =
      if i.1 = 0 then M.faceLength r - 1 else i.1 - 1 := by
    split_ifs with h0
    · rw [h0]; simp [Nat.mod_eq_of_lt (by omega : M.faceLength r - 1 < M.faceLength r)]
    · have : i.1 + M.faceLength r - 1 = (i.1 - 1) + M.faceLength r := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod_p, hmod_m] at heq_pm
  split_ifs at heq_pm <;> omega

private lemma nodeMap_lab_eq_of_sameVertex {M : NodeMap} (hM : M.IsValid) {a b : Fin M.F}
    (h : M.SameVertex a b) : M.lab a = M.lab b :=
  pasteFace_eqvGen_cls M.lab (fun _ _ hr => by
    rcases hr with rfl | rfl
    · exact (hM.2.1 _).1.symm
    · exact (hM.2.1 _).2.symm) (Map.sameVertex_iff_eqvGen.mp h)


public section

/-- The list `cs` names corners of the face of `f₀` at which the labels `ω` appear in order: the
corners `(τ₁τ₀)^{idx j} f₂` for a flag `f₂` of the face and increasing positions `idx j` below the
length of the face, with `idx 0 = 0` (the hypotheses of `NodeMap.rimFold_spec`). -/
@[expose] def NodeMap.IsRimCorners (M : NodeMap) (f₀ : Fin M.F) (ω : List ℕ) (cs : List ℕ) : Prop :=
  ∃ (f₂ : Fin M.F) (idx : Fin ω.length → ℕ), M.SameFace f₀ f₂ ∧
    (∀ h : 0 < ω.length, idx ⟨0, h⟩ = 0) ∧ StrictMono idx ∧
    (∀ j, idx j < M.faceLength f₂) ∧
    (∀ j : Fin ω.length, M.lab (M.faceStep^[idx j] f₂) = some ω[j]) ∧
    cs = List.ofFn fun j => (M.faceStep^[idx j] f₂).1

/-- `NodeMap.IsRimCorners` for a face given by the number `f₀` of one of its flags. -/
@[expose] def NodeMap.IsRimCornersAt (M : NodeMap) (f₀ : ℕ) (ω : List ℕ) (cs : List ℕ) : Prop :=
  ∃ h : f₀ < M.F, M.IsRimCorners ⟨f₀, h⟩ ω cs

/-- When the labels `ω` appear around the face of `f₀`, some list names corners for them. -/
theorem NodeMap.AppearsAround.exists_isRimCorners {M : NodeMap} (hM : M.IsClosed) {f₀ : Fin M.F}
    {ω : List ℕ} (happ : M.AppearsAround f₀ ω) : ∃ cs, M.IsRimCorners f₀ ω cs := by
  rcases Nat.eq_zero_or_pos ω.length with h0 | hm_pos
  · obtain ⟨r, hsf_r, _⟩ := happ
    refine ⟨[], r, fun _ => 0, hsf_r, fun _ => rfl, fun i => absurd i.2 (by omega),
      fun i => absurd i.2 (by omega), fun i => absurd i.2 (by omega), ?_⟩
    simp [h0]
  obtain ⟨r, hsf_r, pos, hsm, hlt_pos, hlab_pos⟩ := happ
  let shift := pos ⟨0, hm_pos⟩
  have hle : ∀ j : Fin ω.length, shift ≤ pos j := by
    intro j
    by_cases hj0 : j.1 = 0
    · have : j = ⟨0, hm_pos⟩ := Fin.ext hj0
      rw [this]
    · exact le_of_lt (hsm (Fin.mk_lt_mk.mpr (by omega)))
  have hsf2 : M.SameFace r (M.faceStep^[shift] r) := M.sameFace_faceStep_iterate r shift
  refine ⟨_, M.faceStep^[shift] r, fun j => pos j - shift, hsf_r.trans hsf2,
    fun h => by simp [shift], fun i j hij => ?_, fun j => ?_, fun j => ?_, rfl⟩
  · have := hsm hij; have := hle i; dsimp only; omega
  · rw [hM.faceLength_eq_of_sameFace hsf2]
    have := hlt_pos j; dsimp only; omega
  · rw [← Function.iterate_add_apply, Nat.sub_add_cancel (hle j)]
    exact hlab_pos j

/-- `NodeMap.rimFold_spec` with a simple face: the boundary cycle through the corners `cs` gives the
face of the flag `M.F + 2`, of length `|ω|`, simple, whose corners carry `ω` in order and lie at
vertices of the face of `f₀`. -/
theorem NodeMap.rimFold_simple {M : NodeMap} (hM : M.IsValid) {f₀ : Fin M.F} {ω : List ℕ}
    (h4 : 4 ≤ ω.length) (hnd : ω.Nodup) {cs : List ℕ} (hcs : M.IsRimCorners f₀ ω cs) :
    ∃ (emb : Fin M.F ↪ Fin (M.rimFold cs).F) (r : Fin (M.rimFold cs).F),
      (∀ z, (emb z).1 = z.1) ∧ r.1 = M.F + 2 ∧
      (M.rimFold cs).IsValid ∧ (M.rimFold cs).eulerChar = M.eulerChar ∧
      ((M.rimFold cs).IsOrientable ↔ M.IsOrientable) ∧
      (∀ v, (M.rimFold cs).IsNode v ↔ M.IsNode v) ∧
      (∀ z, (M.rimFold cs).lab (emb z) = M.lab z) ∧
      (∀ a b, (M.rimFold cs).SameVertex (emb a) (emb b) ↔ M.SameVertex a b) ∧
      (∀ z, ¬ M.SameFace f₀ z →
        (∀ w, (M.rimFold cs).SameFace (emb z) (emb w) ↔ M.SameFace z w) ∧
        (∀ ω', M.AppearsAround z ω' → (M.rimFold cs).AppearsAround (emb z) ω') ∧
        ¬ (M.rimFold cs).SameFace r (emb z)) ∧
      (M.rimFold cs).faceLength r = ω.length ∧
      (M.rimFold cs).IsSimpleFace r ∧
      (∀ i : Fin ω.length, (M.rimFold cs).lab ((M.rimFold cs).faceStep^[i.1] r) = some ω[i]) ∧
      (∀ i : Fin ω.length, ∃ z : Fin M.F, M.SameFace f₀ z ∧
        (M.rimFold cs).SameVertex ((M.rimFold cs).faceStep^[i.1] r) (emb z)) := by
  obtain ⟨f₂, idx, hsf2, hidx0, hmono, hlt, hlab, hcs⟩ := hcs
  obtain ⟨_, emb, r, hemb, hr, hM'v, hM'e, hM'o, hM'N, hlab', hsv, hunt, hfl, hcorners, hoff⟩ :=
    NodeMap.rimFold_spec hM h4 hnd hsf2 (hidx0 (by omega)) hmono hlt hlab hcs
  have hsimp : (M.rimFold cs).IsSimpleFace r := by
    refine isSimpleFace_of_distinct_corners hM'v.1 (by omega) (fun i j hsv_ij => ?_)
    have h1 := nodeMap_lab_eq_of_sameVertex hM'v hsv_ij
    rw [hcorners ⟨i.1, hfl ▸ i.2⟩, hcorners ⟨j.1, hfl ▸ j.2⟩] at h1
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (Option.some.inj h1))
  refine ⟨emb, r, hemb, hr, hM'v, hM'e, hM'o, hM'N, hlab', hsv, fun z hz =>
    ⟨(hunt z hz).2.2.1, (hunt z hz).2.2.2, hoff z hz⟩, hfl, hsimp, hcorners, fun i => ?_⟩
  refine ⟨M.faceStep^[idx i] f₂, hsf2.trans (M.toMap.sameFace_faceStep_iterate f₂ (idx i)), ?_⟩
  exact hM'v.2.2 _ _ ω[i] (hcorners i) ((hlab' _).trans (hlab i))

/-- **The paste of one map into a face of another, as words** (Lemma 10.1). Draw
the boundary cycles through the corners `cs₀` of the face `hole` of `M₀` and through the corners
`cs_c` of the face `outer_c` of `M_c` (`NodeMap.rimFold`), and identify the two boundary cycles. The
pasted map has the words `NodeMap.pasteWords` of the two maps at the flags `M₀.F + 2` and
`M_c.F + 2`, its Euler characteristic is `χ₀ + χ_c - 2`, it is orientable exactly when both maps
are, and the faces outside `hole` and `outer_c` keep their labels in order. A flag `z` of `M₀`
outside `hole` becomes the flag `pasteInLN z`, and a flag `z` of `M_c` outside `outer_c` becomes
`pasteInRN z`. -/
theorem pasteOneHoleN {M₀ M_c : NodeMap} (h0 : M₀.IsValid) (hc : M_c.IsValid)
    {hole : Fin M₀.F} {outer_c : Fin M_c.F} {ω : List ℕ} (h4 : 4 ≤ ω.length) (hnd : ω.Nodup)
    {cs₀ cs_c : List ℕ} (hcs₀ : M₀.IsRimCorners hole ω cs₀)
    (hcs_c : M_c.IsRimCorners outer_c ω cs_c)
    (hshared : ∀ v, M₀.IsNode v → M_c.IsNode v → v ∈ ω) :
    ∃ (r₀ : Fin (M₀.rimFold cs₀).F) (r_c : Fin (M_c.rimFold cs_c).F) (Mp : NodeMap)
      (in0 : ∀ z : Fin M₀.F, ¬ M₀.SameFace hole z → Fin Mp.F)
      (inc : ∀ z : Fin M_c.F, ¬ M_c.SameFace outer_c z → Fin Mp.F),
      r₀.1 = M₀.F + 2 ∧ r_c.1 = M_c.F + 2 ∧
      Mp.encode = NodeMap.pasteWords (M₀.rimFold cs₀) (M_c.rimFold cs_c) r₀ r_c ∧
      (∀ z hz, (in0 z hz).1 = NodeMap.pasteInLN (M₀.rimFold cs₀) r₀ z.1) ∧
      (∀ z hz, (inc z hz).1 =
        NodeMap.pasteInRN (M₀.rimFold cs₀) (M_c.rimFold cs_c) r₀ r_c z.1) ∧
      Mp.IsValid ∧ Mp.eulerChar = M₀.eulerChar + M_c.eulerChar - 2 ∧
      (Mp.IsOrientable ↔ M₀.IsOrientable ∧ M_c.IsOrientable) ∧
      (∀ v, Mp.IsNode v ↔ M₀.IsNode v ∨ M_c.IsNode v) ∧
      (∀ z hz ω', M₀.AppearsAround z ω' → Mp.AppearsAround (in0 z hz) ω') ∧
      (∀ z hz ω', M_c.AppearsAround z ω' → Mp.AppearsAround (inc z hz) ω') ∧
      (∀ a ha b hb, Mp.SameFace (in0 a ha) (in0 b hb) ↔ M₀.SameFace a b) ∧
      (∀ a ha b hb, Mp.SameFace (inc a ha) (inc b hb) ↔ M_c.SameFace a b) ∧
      (∀ a ha b hb, ¬ Mp.SameFace (in0 a ha) (inc b hb)) := by
  obtain ⟨emb0, r0, hemb0, hr0, h0'v, h0'e, h0'o, h0'N, h0'lab, h0'sv, h0'unt, h0'fl, h0's,
    h0'c, _⟩ := NodeMap.rimFold_simple h0 h4 hnd hcs₀
  obtain ⟨embc, rc, hembc, hrc, hc'v, hc'e, hc'o, hc'N, hc'lab, hc'sv, hc'unt, hc'fl, hc's,
    hc'c, _⟩ := NodeMap.rimFold_simple hc h4 hnd hcs_c
  have hL : (M₀.rimFold cs₀).faceLength r0 = (M_c.rimFold cs_c).faceLength rc := h0'fl.trans hc'fl.symm
  have hmatch : ∀ i : Fin ((M₀.rimFold cs₀).faceLength r0),
      (M₀.rimFold cs₀).lab ((M₀.rimFold cs₀).faceStep^[i.1] r0) = (M_c.rimFold cs_c).lab ((M_c.rimFold cs_c).faceStep^[i.1] rc) := fun i =>
    (h0'c ⟨i.1, h0'fl ▸ i.2⟩).trans (hc'c ⟨i.1, h0'fl ▸ i.2⟩).symm
  have hdisj_n : ∀ v, (M₀.rimFold cs₀).IsNode v → (M_c.rimFold cs_c).IsNode v →
      ∃ i : Fin ((M₀.rimFold cs₀).faceLength r0), (M₀.rimFold cs₀).lab ((M₀.rimFold cs₀).faceStep^[i.1] r0) = some v := by
    intro v hv0 hvc
    have hmem := hshared v ((h0'N v).mp hv0) ((hc'N v).mp hvc)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨j, h0'fl.symm ▸ hj⟩, h0'c ⟨j, hj⟩⟩
  let e := NodeMap.pasteRenum (M₀.rimFold cs₀) (M_c.rimFold cs_c) r0 rc
  let inL := Map.pasteInL (M₀.rimFold cs₀).toMap (M_c.rimFold cs_c).toMap r0 rc h0'v.1 hc'v.1 hL hc's
  let inR := Map.pasteInR (M₀.rimFold cs₀).toMap (M_c.rimFold cs_c).toMap r0 rc h0'v.1 hc'v.1 hL hc's
  have hPv : ((M₀.rimFold cs₀).pasteSimpleFace (M_c.rimFold cs_c) r0 rc h0'v.1 hc'v.1 hL hc's).IsValid :=
    NodeMap.pasteSimpleFace_isValid h0'v hc'v hL h0's hc's hmatch hdisj_n
  have hPe : ((M₀.rimFold cs₀).pasteSimpleFace (M_c.rimFold cs_c) r0 rc h0'v.1 hc'v.1 hL hc's).eulerChar =
      M₀.eulerChar + M_c.eulerChar - 2 := by
    change ((M₀.rimFold cs₀).toMap.pasteFace (M_c.rimFold cs_c).toMap r0 rc h0'v.1 hc'v.1 hL hc's).eulerChar = _
    rw [Map.eulerChar_pasteFace, h0'e, hc'e]
  have hPo : ((M₀.rimFold cs₀).pasteSimpleFace (M_c.rimFold cs_c) r0 rc h0'v.1 hc'v.1 hL hc's).IsOrientable ↔
      M₀.IsOrientable ∧ M_c.IsOrientable := by
    change ((M₀.rimFold cs₀).toMap.pasteFace (M_c.rimFold cs_c).toMap r0 rc h0'v.1 hc'v.1 hL hc's).IsOrientable ↔ _
    rw [Map.isOrientable_pasteFace_iff]
    exact and_congr h0'o hc'o
  obtain ⟨hsfL, hsfR, hsfLR⟩ := pasteFace_sameFace_characterization h0'v.1 hc'v.1 hL hc's
  let P := (M₀.rimFold cs₀).pasteSimpleFace (M_c.rimFold cs_c) r0 rc h0'v.1 hc'v.1 hL hc's
  have hMe : (P.renumber e).eulerChar = M₀.eulerChar + M_c.eulerChar - 2 :=
    (NodeMap.renumber_eulerChar (M := P) e).trans hPe
  have hMo : (P.renumber e).IsOrientable ↔ M₀.IsOrientable ∧ M_c.IsOrientable :=
    (NodeMap.renumber_isOrientable_iff (M := P) e).trans hPo
  have hMN : ∀ v, (P.renumber e).IsNode v ↔ M₀.IsNode v ∨ M_c.IsNode v := fun v =>
    (NodeMap.renumber_isNode_iff (M := P) e v).trans
      ((NodeMap.pasteSimpleFace_isNode_iff h0'v hc'v hL h0's hc's v).trans
        (or_congr (h0'N v) (hc'N v)))
  have hsf : ∀ a b, (P.renumber e).SameFace (e a) (e b) ↔ P.SameFace a b := fun a b =>
    NodeMap.renumber_sameFace_iff (M := P) e a b
  refine ⟨r0, rc, P.renumber e,
    fun z hz => e (inL (emb0 z) (h0'unt z hz).2.2),
    fun z hz => e (inR (embc z) (hc'unt z hz).2.2), hr0, hrc,
    NodeMap.pasteN_encode h0'v.1 hc'v.1 hL hc's h0's,
    fun z hz => ?_, fun z hz => ?_,
    NodeMap.renumber_isValid e hPv, hMe, hMo, hMN,
    fun z hz ω' h => NodeMap.renumber_appearsAround e
      (NodeMap.pasteSimpleFace_appearsAround_L h0'v.1 hc'v.1 hL hc's
        (h0'unt z hz).2.2 ((h0'unt z hz).2.1 ω' h)),
    fun z hz ω' h => NodeMap.renumber_appearsAround e
      (NodeMap.pasteSimpleFace_appearsAround_R h0'v.1 hc'v.1 hL hc's
        (hc'unt z hz).2.2 ((hc'unt z hz).2.1 ω' h)),
    fun a ha b hb => (hsf _ _).trans ((hsfL _ _ _ _).trans ((h0'unt a ha).1 b)),
    fun a ha b hb => (hsf _ _).trans ((hsfR _ _ _ _).trans ((hc'unt a ha).1 b)),
    fun a ha b hb h => hsfLR _ _ _ _ ((hsf _ _).mp h)⟩
  · rw [NodeMap.pasteRenum_inL, hemb0]
  · rw [NodeMap.pasteRenum_inR, hembc]

end

end MinorDecomp
