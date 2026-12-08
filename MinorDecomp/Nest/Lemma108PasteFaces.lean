module

public import MinorDecomp.Nest.Lemma108PasteCell
public import MinorDecomp.Nest.DiskPaste
import MinorDecomp.Wram.FastArithHook

/-!
# The paste of one map into a face keeps faces apart

The program of Lemma 10.8 pastes the renditions of the two children into the two holes of a disk
with the paste into a cell of Lemma 10.1 (`Lemma108PasteCell`). The output of Lemma 10.2 asks that
the closed vortex disks be pairwise disjoint (`Rendition.ClosedVortexDisksDisjoint`, Lemma 10.2). So
we need to know which faces of the pasted map share a vertex.

Two faces *touch* when a flag of one and a flag of the other lie at the same vertex
(`NodeMap.FacesTouch`). The paste draws a boundary cycle in the face of the host (`NodeMap.rimFold`)
and in the outer face of the child, and glues the two boundary cycles (`pasteOneHoleN`). The
boundary cycles are the only place where the two maps meet. So (`pasteOneHoleN_touch`):

* two faces of the host that touch after the paste touched before;
* two faces of the child that touch after the paste touched before;
* a face of the host that touches a face of the child after the paste touched the face of the
  hole before.

The proof uses the boundary cycle of `rimFold`. The boundary cycle keeps `τ₀` of every old flag
(`rimFold_t0`) and the face step of every flag off the hole, so a face off the hole keeps its flags.
-/

namespace MinorDecomp

@[expose] public section

namespace NodeMap

/-- Two faces of a map touch: a flag of the first and a flag of the second lie at the same
vertex. -/
def FacesTouch (M : NodeMap) (a b : Fin M.F) : Prop :=
  ∃ z₁ z₂, M.SameFace a z₁ ∧ M.SameFace b z₂ ∧ M.SameVertex z₁ z₂

theorem FacesTouch.symm {M : NodeMap} {a b : Fin M.F} (h : M.FacesTouch a b) :
    M.FacesTouch b a := by
  obtain ⟨z₁, z₂, h1, h2, h3⟩ := h
  exact ⟨z₂, z₁, h2, h1, h3.symm⟩

/-- Renumbering the flags keeps the vertices. -/
theorem renumber_sameVertex_iff' {M : NodeMap} {n : ℕ} (e : Fin M.F ≃ Fin n) (a b : Fin M.F) :
    (M.renumber e).SameVertex (e a) (e b) ↔ M.SameVertex a b :=
  (Map.Iso.sameVertex_iff (M.toMap.renumberIso e)).symm

/-- The boundary cycle keeps `τ₀` of the old flags: adding a chord keeps it (`surf_addEdge_t0N`). -/
theorem rimFold_t0N (M : NodeMap) (cs : List ℕ) {z : ℕ} (hz : z < M.F) :
    (M.rimFold cs).t0N z = M.t0N z := by
  unfold NodeMap.rimFold
  generalize rimChords M.F cs = L
  induction L generalizing M with
  | nil => rfl
  | cons xy L ih =>
    rw [List.foldl_cons]
    have hF : M.F ≤ (M.addEdgeN xy).F := by
      unfold NodeMap.addEdgeN
      split_ifs
      · show M.F ≤ M.F + 4
        wr_omega
      · exact le_rfl
    rw [ih (M.addEdgeN xy) (lt_of_lt_of_le hz hF)]
    unfold NodeMap.addEdgeN
    split_ifs with h
    · exact (surf_addEdge_t0N M.toMap _ _ z).trans (ite_eq_left hz)
    · rfl

theorem rimFold_t0 {M : NodeMap} {cs : List ℕ} (emb : Fin M.F ↪ Fin (M.rimFold cs).F)
    (hemb : ∀ z, (emb z).1 = z.1) (z : Fin M.F) :
    (M.rimFold cs).t0 (emb z) = emb (M.t0 z) := by
  apply Fin.ext
  calc ((M.rimFold cs).t0 (emb z)).1 = (M.rimFold cs).t0N (emb z).1 := (Map.t0N_val _ _).symm
    _ = M.t0N z.1 := by rw [hemb]; exact rimFold_t0N M cs z.2
    _ = (M.t0 z).1 := Map.t0N_val _ _
    _ = (emb (M.t0 z)).1 := (hemb _).symm

end NodeMap

/-- When a map `M'` keeps `τ₀` of every flag of `M` and the face step of every flag off the face
of `f₀`, every flag in the face of `emb f`, for `f` off the face of `f₀`, is `emb w` for a flag
`w` in the face of `f`. -/
private theorem l108_face_emb {M M' : NodeMap} (hM : M.IsClosed) (hM' : M'.IsClosed)
    (emb : Fin M.F ↪ Fin M'.F) {f₀ f : Fin M.F}
    (ht0 : ∀ z, M'.t0 (emb z) = emb (M.t0 z))
    (hfs : ∀ z, ¬ M.SameFace f₀ z → M'.faceStep (emb z) = emb (M.faceStep z))
    (hf : ¬ M.SameFace f₀ f) (z : Fin M'.F) (hsf : M'.SameFace (emb f) z) :
    ∃ w : Fin M.F, M.SameFace f w ∧ z = emb w := by
  have ht1 : ∀ w, ¬ M.SameFace f₀ w → M'.t1 (emb w) = emb (M.t1 w) := fun w hw => by
    have hw0 : ¬ M.SameFace f₀ (M.t0 w) := fun h => hw (h.trans (M.toMap.sameFace_t0 w).symm)
    have h1 := hfs (M.t0 w) hw0
    unfold Map.faceStep at h1
    rw [← ht0 w, hM'.t0_t0, hM.t0_t0] at h1
    exact h1
  have hstep_fwd : ∀ {a b : Fin M'.F}, M'.fStep a b →
      (∃ w : Fin M.F, M.SameFace f w ∧ a = emb w) →
      ∃ w : Fin M.F, M.SameFace f w ∧ b = emb w := by
    rintro a _ (rfl | rfl) ⟨u, hfu, rfl⟩
    · exact ⟨M.t0 u, hfu.trans (M.toMap.sameFace_t0 u), ht0 u⟩
    · exact ⟨M.t1 u, hfu.trans (M.toMap.sameFace_t1 u), ht1 u (fun h => hf (h.trans hfu.symm))⟩
  have hstep_symm : ∀ {a b : Fin M'.F}, M'.fStep a b → M'.fStep b a := by
    rintro a _ (rfl | rfl)
    · exact Or.inl (hM'.t0_t0 a).symm
    · exact Or.inr (hM'.t1_t1 a).symm
  have hwalk : ∀ a b : Fin M'.F, Relation.EqvGen M'.fStep a b →
      ((∃ w : Fin M.F, M.SameFace f w ∧ a = emb w) ↔
       (∃ w : Fin M.F, M.SameFace f w ∧ b = emb w)) := by
    intro a b hw
    induction hw with
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel x y hxy => exact ⟨hstep_fwd hxy, hstep_fwd (hstep_symm hxy)⟩
  exact (hwalk (emb f) z (Map.sameFace_iff_eqvGen.mp hsf)).mp ⟨f, M.toMap.sameFace_refl f, rfl⟩

/-- Every flag in the face of `pasteInL f` is `pasteInL w` for a flag `w` in the face of `f`. -/
private theorem l108_inL_mem {M₁ M₂ : Map} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed) (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (hS₂ : M₂.IsSimpleFace x₂) {f : Fin M₁.F} (hf : ¬ M₁.SameFace x₁ f)
    {z : Fin (M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂).F}
    (hz : (M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂).SameFace
      (Map.pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS₂ f hf) z) :
    ∃ (w : Fin M₁.F) (hw : ¬ M₁.SameFace x₁ w),
      M₁.SameFace f w ∧ z = Map.pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS₂ w hw := by
  obtain ⟨hsfL, _, hsfLR⟩ := pasteFace_sameFace_characterization h1 h2 hL hS₂
  rcases he : Map.pasteEquiv M₁ M₂ x₁ x₂ z with p | p
  · have hz' : z = Map.pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS₂ p.1 p.2 := by
      rw [Map.pasteInL_eq, ← he, Equiv.symm_apply_apply]
    rw [hz'] at hz
    exact ⟨p.1, p.2, (hsfL f hf p.1 p.2).mp hz, hz'⟩
  · have hz' : z = Map.pasteInR M₁ M₂ x₁ x₂ h1 h2 hL hS₂ p.1 p.2 := by
      rw [Map.pasteInR_eq, ← he, Equiv.symm_apply_apply]
    rw [hz'] at hz
    exact absurd hz (hsfLR f hf p.1 p.2)

/-- Every flag in the face of `pasteInR f` is `pasteInR w` for a flag `w` in the face of `f`. -/
private theorem l108_inR_mem {M₁ M₂ : Map} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed) (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (hS₂ : M₂.IsSimpleFace x₂) {f : Fin M₂.F} (hf : ¬ M₂.SameFace x₂ f)
    {z : Fin (M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂).F}
    (hz : (M₁.pasteFace M₂ x₁ x₂ h1 h2 hL hS₂).SameFace
      (Map.pasteInR M₁ M₂ x₁ x₂ h1 h2 hL hS₂ f hf) z) :
    ∃ (w : Fin M₂.F) (hw : ¬ M₂.SameFace x₂ w),
      M₂.SameFace f w ∧ z = Map.pasteInR M₁ M₂ x₁ x₂ h1 h2 hL hS₂ w hw := by
  obtain ⟨_, hsfR, hsfLR⟩ := pasteFace_sameFace_characterization h1 h2 hL hS₂
  rcases he : Map.pasteEquiv M₁ M₂ x₁ x₂ z with p | p
  · have hz' : z = Map.pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS₂ p.1 p.2 := by
      rw [Map.pasteInL_eq, ← he, Equiv.symm_apply_apply]
    rw [hz'] at hz
    exact absurd hz.symm (hsfLR p.1 p.2 f hf)
  · have hz' : z = Map.pasteInR M₁ M₂ x₁ x₂ h1 h2 hL hS₂ p.1 p.2 := by
      rw [Map.pasteInR_eq, ← he, Equiv.symm_apply_apply]
    rw [hz'] at hz
    exact ⟨p.1, p.2, (hsfR f hf p.1 p.2).mp hz, hz'⟩

/-- The boundary cycle keeps the face step of the flags off the hole (`NodeMap.rimFold_spec`). -/
private theorem l108_rim_faceStep {M : NodeMap} (hM : M.IsValid) {f₀ : Fin M.F} {ω : List ℕ}
    (h4 : 4 ≤ ω.length) (hnd : ω.Nodup) {cs : List ℕ} (hcs : M.IsRimCorners f₀ ω cs)
    (emb : Fin M.F ↪ Fin (M.rimFold cs).F) (hemb : ∀ z, (emb z).1 = z.1) (z : Fin M.F)
    (hz : ¬ M.SameFace f₀ z) :
    (M.rimFold cs).faceStep (emb z) = emb (M.faceStep z) := by
  obtain ⟨f₂, idx, hsf2, hidx0, hmono, hlt, hlab, hcs⟩ := hcs
  obtain ⟨_, emb', _, hemb', _, _, _, _, _, _, _, hunt', _⟩ :=
    NodeMap.rimFold_spec hM h4 hnd hsf2 (hidx0 (by wr_omega)) hmono hlt hlab hcs
  have e1 : emb z = emb' z := Fin.ext ((hemb z).trans (hemb' z).symm)
  have e2 : emb (M.faceStep z) = emb' (M.faceStep z) :=
    Fin.ext ((hemb _).trans (hemb' _).symm)
  rw [e1, e2]
  exact (hunt' z hz).1

set_option maxHeartbeats 1000000 in
/-- **The paste of one map into a face keeps faces apart**: `pasteOneHoleN` with what it says on
faces that touch. Two faces of the host (or of the child) that touch after the paste touched
before, and a face of the host that touches a face of the child after the paste touched the face
of the hole before. -/
theorem pasteOneHoleN_touch {M₀ M_c : NodeMap} (h0 : M₀.IsValid) (hc : M_c.IsValid)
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
      (∀ a ha b hb, ¬ Mp.SameFace (in0 a ha) (inc b hb)) ∧
      (∀ a ha b hb, Mp.FacesTouch (in0 a ha) (in0 b hb) → M₀.FacesTouch a b) ∧
      (∀ a ha b hb, Mp.FacesTouch (inc a ha) (inc b hb) → M_c.FacesTouch a b) ∧
      (∀ a ha b hb, Mp.FacesTouch (in0 a ha) (inc b hb) → M₀.FacesTouch a hole) := by
  obtain ⟨emb0, r0, hemb0, hr0, h0'v, h0'e, h0'o, h0'N, h0'lab, h0'sv, h0'unt, h0'fl, h0's,
    h0'c, h0'in⟩ := NodeMap.rimFold_simple h0 h4 hnd hcs₀
  obtain ⟨embc, rc, hembc, hrc, hc'v, hc'e, hc'o, hc'N, hc'lab, hc'sv, hc'unt, hc'fl, hc's,
    hc'c, _⟩ := NodeMap.rimFold_simple hc h4 hnd hcs_c
  have hfs0 := l108_rim_faceStep h0 h4 hnd hcs₀ emb0 hemb0
  have hfsc := l108_rim_faceStep hc h4 hnd hcs_c embc hembc
  have ht00 := NodeMap.rimFold_t0 emb0 hemb0
  have ht0c := NodeMap.rimFold_t0 embc hembc
  have hL : (M₀.rimFold cs₀).faceLength r0 = (M_c.rimFold cs_c).faceLength rc :=
    h0'fl.trans hc'fl.symm
  have hmatch : ∀ i : Fin ((M₀.rimFold cs₀).faceLength r0),
      (M₀.rimFold cs₀).lab ((M₀.rimFold cs₀).faceStep^[i.1] r0) =
        (M_c.rimFold cs_c).lab ((M_c.rimFold cs_c).faceStep^[i.1] rc) := fun i =>
    (h0'c ⟨i.1, h0'fl ▸ i.2⟩).trans (hc'c ⟨i.1, h0'fl ▸ i.2⟩).symm
  have hdisj_n : ∀ v, (M₀.rimFold cs₀).IsNode v → (M_c.rimFold cs_c).IsNode v →
      ∃ i : Fin ((M₀.rimFold cs₀).faceLength r0),
        (M₀.rimFold cs₀).lab ((M₀.rimFold cs₀).faceStep^[i.1] r0) = some v := by
    intro v hv0 hvc
    have hmem := hshared v ((h0'N v).mp hv0) ((hc'N v).mp hvc)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨j, h0'fl.symm ▸ hj⟩, h0'c ⟨j, hj⟩⟩
  let e := NodeMap.pasteRenum (M₀.rimFold cs₀) (M_c.rimFold cs_c) r0 rc
  let inL := Map.pasteInL (M₀.rimFold cs₀).toMap (M_c.rimFold cs_c).toMap r0 rc h0'v.1 hc'v.1
    hL hc's
  let inR := Map.pasteInR (M₀.rimFold cs₀).toMap (M_c.rimFold cs_c).toMap r0 rc h0'v.1 hc'v.1
    hL hc's
  have hPv : ((M₀.rimFold cs₀).pasteSimpleFace (M_c.rimFold cs_c) r0 rc h0'v.1 hc'v.1 hL
      hc's).IsValid :=
    NodeMap.pasteSimpleFace_isValid h0'v hc'v hL h0's hc's hmatch hdisj_n
  have hPe : ((M₀.rimFold cs₀).pasteSimpleFace (M_c.rimFold cs_c) r0 rc h0'v.1 hc'v.1 hL
      hc's).eulerChar = M₀.eulerChar + M_c.eulerChar - 2 := by
    change ((M₀.rimFold cs₀).toMap.pasteFace (M_c.rimFold cs_c).toMap r0 rc h0'v.1 hc'v.1 hL
      hc's).eulerChar = _
    rw [Map.eulerChar_pasteFace, h0'e, hc'e]
  have hPo : ((M₀.rimFold cs₀).pasteSimpleFace (M_c.rimFold cs_c) r0 rc h0'v.1 hc'v.1 hL
      hc's).IsOrientable ↔ M₀.IsOrientable ∧ M_c.IsOrientable := by
    change ((M₀.rimFold cs₀).toMap.pasteFace (M_c.rimFold cs_c).toMap r0 rc h0'v.1 hc'v.1 hL
      hc's).IsOrientable ↔ _
    rw [Map.isOrientable_pasteFace_iff]
    exact and_congr h0'o hc'o
  obtain ⟨hsfL, hsfR, hsfLR⟩ := pasteFace_sameFace_characterization h0'v.1 hc'v.1 hL hc's
  obtain ⟨hsvL, hsvR, hsvLR⟩ :=
    pasteFace_sameVertex_characterization h0'v.1 hc'v.1 hL h0's hc's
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
  have hsv : ∀ a b, (P.renumber e).SameVertex (e a) (e b) ↔ P.SameVertex a b := fun a b =>
    NodeMap.renumber_sameVertex_iff' (M := P) e a b
  -- A touch in the renumbered map is a touch in `P`.
  have htouch : ∀ x y, (P.renumber e).FacesTouch (e x) (e y) →
      ∃ z₁ z₂, P.SameFace x z₁ ∧ P.SameFace y z₂ ∧ P.SameVertex z₁ z₂ := by
    rintro x y ⟨z₁, z₂, h1, h2, h3⟩
    obtain ⟨y₁, rfl⟩ := e.surjective z₁
    obtain ⟨y₂, rfl⟩ := e.surjective z₂
    exact ⟨y₁, y₂, (hsf _ _).mp h1, (hsf _ _).mp h2, (hsv _ _).mp h3⟩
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
    fun a ha b hb h => hsfLR _ _ _ _ ((hsf _ _).mp h), ?_, ?_, ?_⟩
  · rw [NodeMap.pasteRenum_inL, hemb0]
  · rw [NodeMap.pasteRenum_inR, hembc]
  · intro a ha b hb h
    obtain ⟨z₁, z₂, h1, h2, h3⟩ := htouch _ _ h
    obtain ⟨w₁', _, hs1, rfl⟩ := l108_inL_mem h0'v.1 hc'v.1 hL hc's _ h1
    obtain ⟨w₂', _, hs2, rfl⟩ := l108_inL_mem h0'v.1 hc'v.1 hL hc's _ h2
    obtain ⟨w₁, hw1, rfl⟩ := l108_face_emb h0.1 h0'v.1 emb0 ht00 hfs0 ha w₁' hs1
    obtain ⟨w₂, hw2, rfl⟩ := l108_face_emb h0.1 h0'v.1 emb0 ht00 hfs0 hb w₂' hs2
    exact ⟨w₁, w₂, hw1, hw2, (h0'sv w₁ w₂).mp ((hsvL _ _ _ _).mp h3)⟩
  · intro a ha b hb h
    obtain ⟨z₁, z₂, h1, h2, h3⟩ := htouch _ _ h
    obtain ⟨w₁', _, hs1, rfl⟩ := l108_inR_mem h0'v.1 hc'v.1 hL hc's _ h1
    obtain ⟨w₂', _, hs2, rfl⟩ := l108_inR_mem h0'v.1 hc'v.1 hL hc's _ h2
    obtain ⟨w₁, hw1, rfl⟩ := l108_face_emb hc.1 hc'v.1 embc ht0c hfsc ha w₁' hs1
    obtain ⟨w₂, hw2, rfl⟩ := l108_face_emb hc.1 hc'v.1 embc ht0c hfsc hb w₂' hs2
    exact ⟨w₁, w₂, hw1, hw2, (hc'sv w₁ w₂).mp ((hsvR _ _ _ _).mp h3)⟩
  · intro a ha b hb h
    obtain ⟨z₁, z₂, h1, h2, h3⟩ := htouch _ _ h
    obtain ⟨w₁', _, hs1, rfl⟩ := l108_inL_mem h0'v.1 hc'v.1 hL hc's _ h1
    obtain ⟨w₂', _, _, rfl⟩ := l108_inR_mem h0'v.1 hc'v.1 hL hc's _ h2
    obtain ⟨w₁, hw1, rfl⟩ := l108_face_emb h0.1 h0'v.1 emb0 ht00 hfs0 ha w₁' hs1
    obtain ⟨i, hi1, -⟩ := (hsvLR _ _ _ _).mp h3
    obtain ⟨w, hw_sf, hw_sv⟩ := h0'in ⟨i.1, h0'fl ▸ i.2⟩
    exact ⟨w₁, w, hw1, hw_sf, (h0'sv w₁ w).mp (hi1.symm.trans hw_sv)⟩

end

end MinorDecomp
