module

public import MinorDecomp.Bridge.RotationBridge
public import GraphMinor.GM06.Alg57PositiveRotations
public import GraphMinor.GM06.Alg57RowRotation
public import GraphMinor.GM06.Alg57CornerLabelExists
public import GraphMinor.GM06.Alg57CuffRotation
public import GraphMinor.GM06.Alg57SphereEuler
public import GraphMinor.GM11.Rotation
import MinorDecomp.Wram.FastArithHook

/-!
# Sphere drawings to all-positive signed rotations

Given any connected drawing
`Γ : Drawing (OnePoint EuclideanPlane)` that misses `∞`, has at least one edge, and has no
isolated vertices, it extracts via the `GraphMinor.GM06` positive-rotation pipeline:
* an all-positive valid connected `SR : SignedRotation` with `SR.toMap.eulerChar = 2`,
* bijections `vEquiv : Fin SR.n ≃ Γ.V`, `eEquiv : Fin SR.m ≃ Γ.E`, and
  `fEquiv : Quot SR.toMap.fStep ≃ Γ.R`,
* exact endpoint agreement between `SR.vert` and `Γ.toGraph`, and
* `SphereRotationData.appearsAround_of_cycle_region`: whenever a region `r ∈ Γ.R` has its closure
  containing precisely the `k ≥ 3` edges of a simple cycle `v_0 - e_0 - v_1 - … - v_{k-1} - e_{k-1} - v_0`,
  the face `fEquiv⁻¹ r` traces `[v_0, …, v_{k-1}]` (or its cyclic reverse) in exact order, giving
  `NodeMap.AppearsAround` for any cyclic subsequence without requiring winding or corner-chart
  calculations.
-/

@[expose] public section

namespace MinorDecomp

open Set Topology GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM11 unitInterval

/-! ## Helper: endpoints of an edge parametrization -/

private theorem edgePar_ends_eq {S : Type*} [TopologicalSpace S] [T2Space S]
    {Γ : Drawing S} {γ : Set S → I → S} (hγ : EdgePar Γ γ) {e : Set S} (he : e ∈ Γ.E) :
    closure e ∩ Γ.V = {γ e 0, γ e 1} := by
  have himg : γ e '' Ioo 0 1 = e := hγ.image e he
  have hcl_sub : closure e ⊆ range (γ e) :=
    closure_minimal (fun x hx => by
      have hx' : x ∈ γ e '' Ioo 0 1 := himg.symm.subset hx
      exact image_subset_range (γ e) (Ioo 0 1) hx')
      (isCompact_range (hγ.cont e he)).isClosed
  have hdisj : Disjoint e Γ.V := by
    rw [Set.disjoint_left]
    intro x hxe hxV
    exact (he.2.1 hxe).2 hxV
  have h0_cl : γ e 0 ∈ closure e := by
    rw [mem_closure_iff_nhds]
    intro U hU
    have hpre : (γ e) ⁻¹' U ∈ nhds (0 : I) := (hγ.cont e he).continuousAt.preimage_mem_nhds hU
    rw [Metric.mem_nhds_iff] at hpre
    obtain ⟨ε, hε, hball⟩ := hpre
    let t : ℝ := min (1 / 2) (ε / 2)
    have ht0 : 0 < t := lt_min (by norm_num) (by linarith)
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have htI : (⟨t, ⟨ht0.le, ht1.le⟩⟩ : I) ∈ Ioo (0 : I) 1 := ⟨ht0, ht1⟩
    have hdist : dist (⟨t, ⟨ht0.le, ht1.le⟩⟩ : I) 0 < ε := by
      change |t - 0| < ε
      rw [sub_zero, abs_of_pos ht0]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    exact ⟨γ e ⟨t, ⟨ht0.le, ht1.le⟩⟩, hball hdist, himg.subset (mem_image_of_mem (γ e) htI)⟩
  have h1_cl : γ e 1 ∈ closure e := by
    rw [mem_closure_iff_nhds]
    intro U hU
    have hpre : (γ e) ⁻¹' U ∈ nhds (1 : I) := (hγ.cont e he).continuousAt.preimage_mem_nhds hU
    rw [Metric.mem_nhds_iff] at hpre
    obtain ⟨ε, hε, hball⟩ := hpre
    let t : ℝ := max (1 / 2) (1 - ε / 2)
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have ht1 : t < 1 := max_lt (by norm_num) (by linarith)
    have htI : (⟨t, ⟨ht0.le, ht1.le⟩⟩ : I) ∈ Ioo (0 : I) 1 := ⟨ht0, ht1⟩
    have hdist : dist (⟨t, ⟨ht0.le, ht1.le⟩⟩ : I) 1 < ε := by
      change |t - 1| < ε
      rw [abs_of_neg (by linarith)]
      have : 1 - ε / 2 ≤ t := le_max_right _ _
      linarith
    exact ⟨γ e ⟨t, ⟨ht0.le, ht1.le⟩⟩, hball hdist, himg.subset (mem_image_of_mem (γ e) htI)⟩
  ext x
  constructor
  · rintro ⟨hxcl, hxV⟩
    obtain ⟨t, rfl⟩ := hcl_sub hxcl
    by_cases ht0 : t = 0
    · left; rw [ht0]
    · by_cases ht1 : t = 1
      · right; rw [ht1]; rfl
      · exfalso
        have htI : t ∈ Ioo (0 : I) 1 :=
          ⟨lt_of_le_of_ne (show (0 : I) ≤ t from t.2.1) (Ne.symm ht0),
           lt_of_le_of_ne (show t ≤ (1 : I) from t.2.2) ht1⟩
        have hmem : γ e t ∈ e := himg.subset (mem_image_of_mem (γ e) htI)
        exact Set.disjoint_left.mp hdisj hmem hxV
  · rintro (rfl | rfl)
    · exact ⟨h0_cl, hγ.zero e he⟩
    · exact ⟨h1_cl, hγ.one e he⟩

/-! ## Bundled sphere-rotation data for a connected drawing in `S² \ {∞}` -/

/-- The all-positive sphere `SignedRotation` extracted from a connected drawing
`Γ : Drawing (OnePoint EuclideanPlane)` avoiding `∞`, together with vertex/edge/face bijections
and region-incidence compatibility. -/
structure SphereRotationData (Γ : Drawing (OnePoint EuclideanPlane)) where
  /-- The all-positive signed rotation system. -/
  SR : SignedRotation
  /-- Validity of `SR`. -/
  isValid : SR.IsValid
  /-- Connectedness of `SR`. -/
  isConnected : SR.IsConnected
  /-- All edge signs are positive. -/
  allPos : ∀ e, SR.sign e = true
  /-- Sphere Euler characteristic `2`. -/
  eulerChar : SR.toMap.eulerChar = 2
  /-- Vertex bijection `Fin SR.n ≃ Γ.V`. -/
  vEquiv : Fin SR.n ≃ Γ.V
  /-- Edge bijection `Fin SR.m ≃ Γ.E`. -/
  eEquiv : Fin SR.m ≃ Γ.E
  /-- Face bijection `Quot SR.toMap.fStep ≃ Γ.R`. -/
  fEquiv : Quot SR.toMap.fStep ≃ Γ.R
  /-- Edge endpoints match `Γ.toGraph`. -/
  edge_ends : ∀ e : Fin SR.m,
    closure (eEquiv e).1 ∩ Γ.V =
      {(vEquiv (SR.vert (e, false))).1, (vEquiv (SR.vert (e, true))).1}
  /-- Face–region edge incidence: an edge lies in `closure (fEquiv F)` iff one of its two darts
  lies in face `F`. -/
  edge_subset_closure_iff : ∀ (F : Quot SR.toMap.fStep) (e : Fin SR.m),
    (eEquiv e).1 ⊆ closure (fEquiv F).1 ↔
      Quot.mk SR.toMap.fStep (SR.toMapEquiv.symm ((e, false), false)) = F ∨
      Quot.mk SR.toMap.fStep (SR.toMapEquiv.symm ((e, true), false)) = F

/-- **Step C2 (Sphere drawing → all-positive `SignedRotation`):**
Every connected drawing `Γ : Drawing (OnePoint EuclideanPlane)` missing `∞`, with at least one
edge and no isolated vertices, yields a `SphereRotationData Γ`. -/
theorem exists_sphereRotationData (Γ : Drawing (OnePoint EuclideanPlane))
    (hinf : (OnePoint.infty : OnePoint EuclideanPlane) ∉ Γ.U)
    (hne : Γ.E.Nonempty)
    (hConn : IsGraphConnected Γ.toGraph)
    (hV_deg : ∀ v ∈ Γ.V, ∃ e ∈ Γ.E, v ∈ closure e) :
    Nonempty (SphereRotationData Γ) := by
  classical
  obtain ⟨γ, hγ⟩ := exists_edgePar Γ
  have hfinV : Fintype Γ.V := Γ.finite_V.fintype
  have hfinE : Fintype Γ.E := Γ.finite_edges.fintype
  let n := Fintype.card Γ.V
  let m := Fintype.card Γ.E
  let vEquiv : Fin n ≃ Γ.V := (Fintype.equivFin Γ.V).symm
  let eEquiv : Fin m ≃ Γ.E := (Fintype.equivFin Γ.E).symm
  have hinfV : (OnePoint.infty : OnePoint EuclideanPlane) ∉ Γ.V := fun h => hinf (Γ.V_subset_U h)
  have hrow_ex : ∀ v : OnePoint EuclideanPlane, v ∈ Γ.V →
      ∃ row : List ℕ, GM06SuccessorRotationRowRep eEquiv γ v row := by
    intro v hv
    have hvfin : v ∈ range ((↑) : EuclideanPlane → OnePoint EuclideanPlane) := by
      cases v with
      | infty => exact (hinfV hv).elim
      | coe p => exact ⟨p, rfl⟩
    exact exists_successor_positive_rotation_row eEquiv hγ hv hvfin
  let rows : OnePoint EuclideanPlane → List ℕ := fun v =>
    if hv : v ∈ Γ.V then (hrow_ex v hv).choose else []
  have hrows : ∀ v ∈ Γ.V, GM06SuccessorRotationRowRep eEquiv γ v (rows v) := by
    intro v hv
    simp only [rows, hv, ↓reduceDIte]
    exact (hrow_ex v hv).choose_spec
  obtain ⟨R, hR, hccw, hRrev, -⟩ := exists_ccwRotation_of_rows hγ hinfV rows hrows
  -- Every vertex has an incident dart
  have hV_dart : ∀ v ∈ Γ.V, ∃ d : DrawingDart Γ, dartVertex γ d = v := by
    intro v hv
    obtain ⟨e, he, hve⟩ := hV_deg v hv
    have hmem : v ∈ closure e ∩ Γ.V := ⟨hve, hv⟩
    rw [edgePar_ends_eq hγ he] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨⟨(e, false), he⟩, rfl⟩
    · exact ⟨⟨(e, true), he⟩, rfl⟩
  -- `R.Connected` follows from `IsGraphConnected Γ.toGraph` + `hR.reach`
  have hRconn : R.Connected := by
    intro a b
    have hreach_sameV : ∀ x y : DrawingDart Γ, dartVertex γ x = dartVertex γ y →
        Relation.ReflTransGen (fun u w => w = R.rot u ∨ w = R.rev u) x y := by
      intro x y hxy
      obtain ⟨k, -, hk⟩ := (hR.reach x y hxy).exists_pow_eq'
      clear hxy
      subst hk
      induction k with
      | zero => exact Relation.ReflTransGen.refl
      | succ k ih =>
        exact ih.tail (Or.inl (by rw [pow_succ', Equiv.Perm.mul_apply]))
    have hstep_walk : ∀ {u w : OnePoint EuclideanPlane} (W : GraphWalk Γ.toGraph u w),
        ∀ x y : DrawingDart Γ, dartVertex γ x = u → dartVertex γ y = w →
        Relation.ReflTransGen (fun p q => q = R.rot p ∨ q = R.rev p) x y := by
      intro u w W
      induction W with
      | nil _ => intro x y hx hy; exact hreach_sameV x y (hx.trans hy.symm)
      | @cons u v w e hlink rest ih =>
        intro x y hx hy
        have he : e ∈ Γ.E := hlink.1
        have hcap : closure e ∩ Γ.V = {u, v} := hlink.2.2.2
        have hends := edgePar_ends_eq hγ he
        have heq_set : ({γ e 0, γ e 1} : Set (OnePoint EuclideanPlane)) = {u, v} :=
          hends.symm.trans hcap
        have hu_mem : u ∈ ({γ e 0, γ e 1} : Set (OnePoint EuclideanPlane)) := by
          rw [heq_set]; exact mem_insert u {v}
        have hv_mem : v ∈ ({γ e 0, γ e 1} : Set (OnePoint EuclideanPlane)) := by
          rw [heq_set]; exact mem_insert_of_mem u rfl
        -- Pick a dart `d_u` of `e` starting at `u` whose reverse starts at `v`
        have hex_dart : ∃ du : DrawingDart Γ, dartVertex γ du = u ∧ dartVertex γ (R.rev du) = v := by
          rcases hu_mem with hu0 | hu1
          · rcases hv_mem with hv0 | hv1
            · have h10 : γ e 1 = u := by
                have h1m : γ e 1 ∈ ({u, v} : Set _) := by rw [← heq_set]; exact mem_insert_of_mem _ rfl
                rcases h1m with h | h
                · exact h
                · rw [h, hv0, hu0]
              refine ⟨⟨(e, false), he⟩, hu0.symm, ?_⟩
              rw [hRrev]; change γ e 1 = v; rw [h10, hu0, hv0]
            · refine ⟨⟨(e, false), he⟩, hu0.symm, ?_⟩
              rw [hRrev]; exact hv1.symm
          · rcases hv_mem with hv0 | hv1
            · refine ⟨⟨(e, true), he⟩, hu1.symm, ?_⟩
              rw [hRrev]; exact hv0.symm
            · have h01 : γ e 0 = u := by
                have h0m : γ e 0 ∈ ({u, v} : Set _) := by rw [← heq_set]; exact mem_insert _ _
                rcases h0m with h | h
                · exact h
                · rw [h, hv1, hu1]
              refine ⟨⟨(e, true), he⟩, hu1.symm, ?_⟩
              rw [hRrev]; change γ e 0 = v; rw [h01, hu1, hv1]
        obtain ⟨du, hdu, hdv⟩ := hex_dart
        have hrev_step : Relation.ReflTransGen (fun p q => q = R.rot p ∨ q = R.rev p) du (R.rev du) :=
          Relation.ReflTransGen.single (Or.inr rfl)
        exact (hreach_sameV x du (hx.trans hdu.symm)).trans
          (hrev_step.trans (ih (R.rev du) y hdv hy))
    obtain ⟨W⟩ := hConn.2 (dartVertex γ a) (dartVertex_mem hγ a)
      (dartVertex γ b) (dartVertex_mem hγ b)
    exact hstep_walk W a b rfl rfl
  obtain ⟨L, hL_bij, hL_edge, -⟩ := sphere_faceOrbits_ccw hinf hγ hR hccw hRconn hV_dart hne
  -- Build the dart equivalence `Fin m × Bool ≃ DrawingDart Γ`
  let dartEquiv : Fin m × Bool ≃ DrawingDart Γ :=
    { toFun := fun p => ⟨((eEquiv p.1).1, p.2), (eEquiv p.1).2⟩
      invFun := fun d => (eEquiv.symm ⟨d.1.1, d.2⟩, d.1.2)
      left_inv := fun ⟨i, b⟩ => by simp
      right_inv := fun ⟨⟨e, b⟩, he⟩ => by simp }
  -- Build the all-positive `SignedRotation` with `SR.rot` conjugate to `R.rot.symm`
  let SR : SignedRotation :=
    { n := n
      m := m
      vert := fun p => vEquiv.symm ⟨dartVertex γ (dartEquiv p), dartVertex_mem hγ _⟩
      rot := dartEquiv.trans (R.rot.symm.trans dartEquiv.symm)
      sign := fun _ => true }
  have hSR_pos : ∀ e, SR.sign e = true := fun _ => rfl
  have hSR_valid : SR.IsValid := by
    refine ⟨?_, ?_, ?_⟩
    · intro p
      dsimp only [SR, Equiv.trans_apply]
      rw [Equiv.apply_symm_apply]
      congr 1; apply Subtype.ext
      have h := hR.vertex_rot (R.rot.symm (dartEquiv p))
      rw [Equiv.apply_symm_apply] at h
      exact h.symm
    · intro u
      obtain ⟨d, hd⟩ := hV_dart (vEquiv u).1 (vEquiv u).2
      refine ⟨dartEquiv.symm d, ?_⟩
      dsimp only [SR]
      rw [Equiv.apply_symm_apply]
      have hsub : (⟨dartVertex γ d, dartVertex_mem hγ d⟩ : Γ.V) = vEquiv u := Subtype.ext hd
      rw [hsub, Equiv.symm_apply_apply]
    · intro p₁ p₂ hv
      have hv' : dartVertex γ (dartEquiv p₁) = dartVertex γ (dartEquiv p₂) :=
        congrArg Subtype.val (vEquiv.symm.injective hv)
      have hsc : (R.rot⁻¹).SameCycle (dartEquiv p₁) (dartEquiv p₂) :=
        (hR.reach (dartEquiv p₁) (dartEquiv p₂) hv').inv
      obtain ⟨k, -, hk⟩ := hsc.exists_pow_eq'
      refine ⟨k, dartEquiv.injective ?_⟩
      have hconj : ∀ t q, dartEquiv (SR.rot^[t] q) = (R.rot⁻¹ ^ t) (dartEquiv q) := by
        intro t
        induction t with
        | zero => intro q; rfl
        | succ t ih =>
          intro q
          rw [Function.iterate_succ_apply', pow_succ', Equiv.Perm.mul_apply, ← ih]
          dsimp only [SR, Equiv.trans_apply]
          exact Equiv.apply_symm_apply _ _
      rw [hconj, hk]
  have hSR_conn : SR.IsConnected := by
    have hm_pos : 0 < SR.m := by
      obtain ⟨e, he⟩ := hne
      have : Nonempty Γ.E := ⟨⟨e, he⟩⟩
      exact Fintype.card_pos
    refine ⟨hm_pos, ?_⟩
    have : Nonempty (Fin SR.n) := by
      obtain ⟨v, hv⟩ := hConn.1
      exact ⟨vEquiv.symm ⟨v, hv⟩⟩
    refine ⟨fun u w => ?_⟩
    obtain ⟨W⟩ := hConn.2 (vEquiv u).1 (vEquiv u).2 (vEquiv w).1 (vEquiv w).2
    have hwalk : ∀ {a b : OnePoint EuclideanPlane} (ha : a ∈ Γ.V) (hb : b ∈ Γ.V)
        (W : GraphWalk Γ.toGraph a b),
        SR.adj.Reachable (vEquiv.symm ⟨a, ha⟩) (vEquiv.symm ⟨b, hb⟩) := by
      intro a b ha hb W
      induction W with
      | nil _ => exact SimpleGraph.Reachable.refl _
      | @cons a b c e hlink rest ih =>
        have he : e ∈ Γ.E := hlink.1
        have hb' : b ∈ Γ.V := hlink.2.2.1
        have hstep : SR.adj.Reachable (vEquiv.symm ⟨a, ha⟩) (vEquiv.symm ⟨b, hb'⟩) := by
          by_cases hab : a = b
          · subst hab; exact SimpleGraph.Reachable.refl _
          · apply SimpleGraph.Adj.reachable
            refine ⟨fun h => hab (congrArg Subtype.val (vEquiv.symm.injective h)),
              eEquiv.symm ⟨e, he⟩, ?_⟩
            have hcap : closure e ∩ Γ.V = {a, b} := hlink.2.2.2
            have hends := edgePar_ends_eq hγ he
            have hset : ({γ e 0, γ e 1} : Set _) = {a, b} := hends.symm.trans hcap
            have h0m : γ e 0 ∈ ({a, b} : Set _) := by rw [← hset]; exact mem_insert _ _
            have h1m : γ e 1 ∈ ({a, b} : Set _) := by rw [← hset]; exact mem_insert_of_mem _ rfl
            have ha_m : a ∈ ({γ e 0, γ e 1} : Set _) := by rw [hset]; exact mem_insert _ _
            have hb_m : b ∈ ({γ e 0, γ e 1} : Set _) := by rw [hset]; exact mem_insert_of_mem _ rfl
            have hv0 : SR.vert (eEquiv.symm ⟨e, he⟩, false) =
                vEquiv.symm ⟨γ e 0, hγ.zero e he⟩ := by
              dsimp only [SR, dartEquiv, dartVertex, endOf]; simp
            have hv1 : SR.vert (eEquiv.symm ⟨e, he⟩, true) =
                vEquiv.symm ⟨γ e 1, hγ.one e he⟩ := by
              dsimp only [SR, dartEquiv, dartVertex, endOf]; simp
            rcases h0m with h0a | h0b
            · rcases h1m with h1a | h1b
              · exfalso
                rcases hb_m with hba | hbb
                · exact hab (h0a.symm.trans hba.symm)
                · exact hab (h1a.symm.trans hbb.symm)
              · left; exact ⟨by rw [hv0]; congr 1; exact Subtype.ext h0a,
                  by rw [hv1]; congr 1; exact Subtype.ext h1b⟩
            · rcases h1m with h1a | h1b
              · right; exact ⟨by rw [hv0]; congr 1; exact Subtype.ext h0b,
                  by rw [hv1]; congr 1; exact Subtype.ext h1a⟩
              · exfalso
                rcases ha_m with haa | hab'
                · exact hab (haa.trans h0b)
                · exact hab (hab'.trans h1b)
        exact hstep.trans (ih hb' hb)
    have hres := hwalk (vEquiv u).2 (vEquiv w).2 W
    simpa using hres
  -- Show `dartEquiv` conjugates `SR.facePerm` to `R.face`!
  have hface_conj : ∀ p : Fin SR.m × Bool, dartEquiv (SR.facePerm p) = R.face (dartEquiv p) := by
    intro ⟨i, b⟩
    change dartEquiv (SR.rot (i, !b)) = R.rot.symm (R.rev (dartEquiv (i, b)))
    rw [hRrev]
    dsimp only [SR, Equiv.trans_apply]
    rw [Equiv.apply_symm_apply]
    rfl
  -- Hence `Quotient SR.faceSetoid ≃ R.Faces`!
  let orbEquiv : Quotient SR.faceSetoid ≃ R.Faces :=
    Equiv.ofBijective
      (Quotient.lift (fun p => R.faceOf (dartEquiv p)) fun p q hpq => by
        apply Quotient.sound
        obtain ⟨k, -, rfl⟩ := hpq.exists_pow_eq'
        have hiter : ∀ t x, dartEquiv ((SR.facePerm ^ t) x) = (R.face ^ t) (dartEquiv x) := by
          intro t
          induction t with
          | zero => intro x; rfl
          | succ t ih =>
            intro x
            rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, hface_conj, ih]
        rw [hiter]
        exact ⟨(k : ℤ), by simp⟩)
      ⟨fun a b hab => by
        induction a using Quotient.inductionOn with
        | _ p =>
          induction b using Quotient.inductionOn with
          | _ q =>
            apply Quotient.sound
            have hsc : R.face.SameCycle (dartEquiv p) (dartEquiv q) := Quotient.exact hab
            obtain ⟨k, -, hk⟩ := hsc.exists_pow_eq'
            have hiter : ∀ t x, dartEquiv ((SR.facePerm ^ t) x) = (R.face ^ t) (dartEquiv x) := by
              intro t
              induction t with
              | zero => intro x; rfl
              | succ t ih =>
                intro x
                rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, hface_conj, ih]
            refine ⟨(k : ℤ), dartEquiv.injective ?_⟩
            rw [zpow_natCast, hiter, hk],
       fun O => by
        induction O using Quotient.inductionOn with
        | _ d =>
          refine ⟨Quotient.mk SR.faceSetoid (dartEquiv.symm d), ?_⟩
          change R.faceOf (dartEquiv (dartEquiv.symm d)) = R.faceOf d
          rw [Equiv.apply_symm_apply]⟩
  let fEquiv : Quot SR.toMap.fStep ≃ Γ.R :=
    (SignedRotation.fStepEquivFaceOrbs hSR_pos).trans (orbEquiv.trans (Equiv.ofBijective L hL_bij))
  -- Exact sphere Euler characteristic `2`!
  have hEuler : SR.toMap.eulerChar = 2 := by
    have hV_card : Nat.card (Quot SR.toMap.vStep) = Γ.V.ncard := by
      rw [SignedRotation.card_vStep_toMap hSR_valid]
      change Fintype.card Γ.V = Γ.V.ncard
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hE_card : Nat.card (Quot SR.toMap.eStep) = Γ.E.ncard := by
      rw [SignedRotation.card_eStep_toMap]
      change Fintype.card Γ.E = Γ.E.ncard
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hF_card : Nat.card (Quot SR.toMap.fStep) = Γ.R.ncard := by
      rw [Nat.card_congr fEquiv, Nat.card_coe_set_eq]
    have hF_card_R : Nat.card (Quot SR.toMap.fStep) = Nat.card R.Faces := by
      rw [SignedRotation.card_fStep_toMap_allPos hSR_pos, Nat.card_congr orbEquiv]
    have hlow : Γ.E.ncard + 2 ≤ Γ.V.ncard + Γ.R.ncard :=
      sphere_euler_lower_bound hinf hConn.1
    let _ : Fintype (DrawingDart Γ) := Fintype.ofFinite _
    have hup : Nat.card R.Faces + Nat.card R.Vertices ≤ Nat.card R.Edges + 2 :=
      R.card_faces_add_card_vertices_le hRconn
    rw [hR.card_vertices hγ hV_dart, hR.card_edges] at hup
    unfold Map.eulerChar
    omega
  refine ⟨⟨SR, hSR_valid, hSR_conn, hSR_pos, hEuler, vEquiv, eEquiv, fEquiv, ?_, ?_⟩⟩
  · intro e
    have h1 := edgePar_ends_eq hγ (eEquiv e).2
    rw [h1]
    dsimp only [SR, dartEquiv, dartVertex, endOf]
    simp
  · intro F e
    -- Compute `fEquiv` on `(e, false)` and `(e, true)`
    have hforb : ∀ d : Fin SR.m × Bool,
        SignedRotation.fStepEquivFaceOrbs hSR_pos
          (Quot.mk SR.toMap.fStep (SR.toMapEquiv.symm (d, false))) =
          Quotient.mk SR.faceSetoid d := by
      intro d
      change SR.faceOrbCls (SR.toMapEquiv.symm (d, false)) = _
      simp [SignedRotation.faceOrbCls]
    have hf_false : fEquiv (Quot.mk SR.toMap.fStep (SR.toMapEquiv.symm ((e, false), false))) =
        L (R.faceOf (dartEquiv (e, false))) := by
      change L (orbEquiv (SignedRotation.fStepEquivFaceOrbs hSR_pos _)) = _
      rw [hforb]
      rfl
    have hf_true : fEquiv (Quot.mk SR.toMap.fStep (SR.toMapEquiv.symm ((e, true), false))) =
        L (R.faceOf (R.rev (dartEquiv (e, false)))) := by
      change L (orbEquiv (SignedRotation.fStepEquivFaceOrbs hSR_pos _)) = _
      rw [hforb, hRrev]
      rfl
    obtain ⟨O, hO⟩ : ∃ O : R.Faces, L O = fEquiv F :=
      ⟨(Equiv.ofBijective L hL_bij).symm (fEquiv F),
       (Equiv.ofBijective L hL_bij).apply_symm_apply (fEquiv F)⟩
    have h1 := hL_edge O (dartEquiv (e, false))
    rw [hO] at h1
    change (eEquiv e).1 ⊆ closure (fEquiv F).1 ↔ _ at h1
    rw [h1]
    constructor
    · rintro (h | h)
      · left; apply fEquiv.injective; rw [hf_false, h, hO]
      · right; apply fEquiv.injective; rw [hf_true, h, hO]
    · rintro (rfl | rfl)
      · left; exact hL_bij.1 (hf_false.symm.trans hO.symm)
      · right; exact hL_bij.1 (hf_true.symm.trans hO.symm)

/-! ## Simple-cycle boundary face theorem (zero winding / corner-chart work!) -/

namespace SphereRotationData

/-- If a region `r ∈ Γ.R` has `e' ⊆ closure r` if and only if `e'` is one of the `k ≥ 3` edges of
a simple cycle `v 0 - e 0 - v 1 - … - v (k - 1) - e (k - 1) - v 0`, then the face `f_r` of `r`
traces the vertices `v 0, …, v (k - 1)` in exact cyclic order (either forward or backward). -/
theorem face_traces_simple_cycle {Γ : Drawing (OnePoint EuclideanPlane)}
    (D : SphereRotationData Γ) {r : Set (OnePoint EuclideanPlane)} (hr : r ∈ Γ.R)
    {k : ℕ} (hk : 3 ≤ k) (v : Fin k → Γ.V) (hv_inj : Function.Injective v)
    (e : Fin k → Γ.E)
    (he_ends : ∀ i : Fin k, closure (e i).1 ∩ Γ.V =
      {(v i).1, (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1})
    (hr_edges : ∀ e' : Γ.E, e'.1 ⊆ closure r ↔ ∃ i : Fin k, e i = e') :
    let F_r := D.fEquiv.symm ⟨r, hr⟩
    ∃ x : Fin D.SR.toMap.F, Quot.mk D.SR.toMap.fStep x = F_r ∧ D.SR.toMap.faceLength x = k ∧
      ((∀ i : Fin k, D.vEquiv (D.SR.vert (D.SR.toMapEquiv (D.SR.toMap.faceStep^[i.1] x)).1) = v i) ∨
       (∀ i : Fin k, D.vEquiv (D.SR.vert (D.SR.toMapEquiv (D.SR.toMap.faceStep^[i.1] x)).1) =
         v ⟨k - 1 - i.1, by omega⟩)) := by
  intro F_r
  let eFin : Fin k → Fin D.SR.m := fun i => D.eEquiv.symm (e i)
  have he_ends' : ∀ i : Fin k,
      ({(D.vEquiv (D.SR.vert (eFin i, false))).1, (D.vEquiv (D.SR.vert (eFin i, true))).1} : Set _) =
      {(v i).1, (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1} := by
    intro i
    have h1 := D.edge_ends (eFin i)
    simp only [eFin, Equiv.apply_symm_apply] at h1
    exact h1.symm.trans (he_ends i)
  have hvi_ne : ∀ i : Fin k, (v i).1 ≠ (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1 := by
    intro i h
    have hidx := hv_inj (Subtype.ext h)
    have hval := congrArg Fin.val hidx
    dsimp only at hval
    have hi := i.2
    by_cases hlast : i.1 + 1 = k
    · rw [hlast, Nat.mod_self] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
  -- Helper: for each `i`, there is a unique forward dart `fwd i` (starting at `v i`, ending at `v (i+1)`)
  -- and its flip `bwd i` (starting at `v (i+1)`, ending at `v i`)
  have hdart_pair : ∀ i : Fin k, ∃ b : Bool,
      D.vEquiv (D.SR.vert (eFin i, b)) = v i ∧
      D.vEquiv (D.SR.vert (eFin i, !b)) = v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
    intro i
    have hset := he_ends' i
    have h0 : (D.vEquiv (D.SR.vert (eFin i, false))).1 ∈ ({(v i).1, (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1} : Set _) := by
      rw [← hset]; exact mem_insert _ _
    have h1 : (D.vEquiv (D.SR.vert (eFin i, true))).1 ∈ ({(v i).1, (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1} : Set _) := by
      rw [← hset]; exact mem_insert_of_mem _ rfl
    have hvi_m : (v i).1 ∈ ({(D.vEquiv (D.SR.vert (eFin i, false))).1, (D.vEquiv (D.SR.vert (eFin i, true))).1} : Set _) := by
      rw [hset]; exact mem_insert _ _
    have hvs_m : (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1 ∈ ({(D.vEquiv (D.SR.vert (eFin i, false))).1, (D.vEquiv (D.SR.vert (eFin i, true))).1} : Set _) := by
      rw [hset]; exact mem_insert_of_mem _ rfl
    rcases h0 with h0a | h0b
    · rcases h1 with h1a | h1b
      · exfalso
        rcases hvs_m with h | h
        · exact hvi_ne i (h.trans h0a).symm
        · exact hvi_ne i (h.trans h1a).symm
      · exact ⟨false, Subtype.ext h0a, Subtype.ext h1b⟩
    · rcases h1 with h1a | h1b
      · exact ⟨true, Subtype.ext h1a, Subtype.ext h0b⟩
      · exfalso
        rcases hvi_m with h | h
        · exact hvi_ne i (h.trans h0b)
        · exact hvi_ne i (h.trans h1b)
  choose bFwd hbFwd_start hbFwd_end using hdart_pair
  let fwd : Fin k → Fin D.SR.m × Bool := fun i => (eFin i, bFwd i)
  let bwd : Fin k → Fin D.SR.m × Bool := fun i => (eFin i, !bFwd i)
  have hflip_fwd : ∀ i, SignedRotation.flipDart (fwd i) = bwd i := fun _ => rfl
  have hflip_bwd : ∀ i, SignedRotation.flipDart (bwd i) = fwd i := fun i => by
    simp [bwd, fwd, SignedRotation.flipDart]
  -- `eFin` is injective (since `k ≥ 3` and `v` is injective, distinct indices have distinct end pairs)
  have heFin_inj : Function.Injective eFin := by
    intro i j hij
    have hset : ({(v i).1, (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1} : Set _) =
        {(v j).1, (v ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1} := by
      rw [← he_ends' i, ← he_ends' j, hij]
    have hi1 : (v i).1 ∈ ({(v j).1, (v ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1} : Set _) := by
      rw [← hset]; exact mem_insert _ _
    have hi2 : (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1 ∈
        ({(v j).1, (v ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1} : Set _) := by
      rw [← hset]; exact mem_insert_of_mem _ rfl
    rcases hi1 with h1 | h1 <;> rcases hi2 with h2 | h2
    · exact hv_inj (Subtype.ext h1)
    · exact hv_inj (Subtype.ext h1)
    · -- `i = (j + 1) % k` and `(i + 1) % k = j` ⇒ `k ∣ 2`, impossible since `k ≥ 3`!
      have ha := congrArg Fin.val (hv_inj (Subtype.ext h1))
      have hb := congrArg Fin.val (hv_inj (Subtype.ext h2))
      dsimp only at ha hb
      have hi' := i.2; have hj' := j.2
      by_cases hi1 : i.1 + 1 < k <;> by_cases hj1 : j.1 + 1 < k
      · rw [Nat.mod_eq_of_lt hj1] at ha; rw [Nat.mod_eq_of_lt hi1] at hb; omega
      · have hj1' : j.1 + 1 = k := by omega
        rw [hj1', Nat.mod_self] at ha; rw [Nat.mod_eq_of_lt hi1] at hb; omega
      · have hi1' : i.1 + 1 = k := by omega
        rw [Nat.mod_eq_of_lt hj1] at ha; rw [hi1', Nat.mod_self] at hb; omega
      · have hi1' : i.1 + 1 = k := by omega
        have hj1' : j.1 + 1 = k := by omega
        rw [hj1', Nat.mod_self] at ha; rw [hi1', Nat.mod_self] at hb; omega
    · exfalso; exact hvi_ne i ((Subtype.ext (h1.trans h2.symm)) ▸ rfl)
  -- Characterization of darts whose edge lies in `closure r`
  have hdart_in_Fr : ∀ d : Fin D.SR.m × Bool,
      Quot.mk D.SR.toMap.fStep (D.SR.toMapEquiv.symm (d, false)) = F_r →
      ∃ i : Fin k, d = fwd i ∨ d = bwd i := by
    intro ⟨ed, bd⟩ hmk
    have hcl : (D.eEquiv ed).1 ⊆ closure r := by
      have h1 := (D.edge_subset_closure_iff F_r ed).mpr
      have h2 : (D.eEquiv ed).1 ⊆ closure (D.fEquiv F_r).1 := by
        apply h1
        cases bd
        · exact Or.inl hmk
        · exact Or.inr hmk
      simpa [F_r] using h2
    obtain ⟨i, hi⟩ := (hr_edges (D.eEquiv ed)).mp hcl
    have hed : ed = eFin i := by
      dsimp only [eFin]; rw [hi, Equiv.symm_apply_apply]
    subst hed
    refine ⟨i, ?_⟩
    cases hbf : bFwd i <;> cases bd <;> simp [fwd, bwd, hbf]
  -- Uniqueness of darts of `{fwd i, bwd i}` starting at `v j`!
  have hdart_at_v : ∀ (j : Fin k) (d : Fin D.SR.m × Bool),
      Quot.mk D.SR.toMap.fStep (D.SR.toMapEquiv.symm (d, false)) = F_r →
      D.vEquiv (D.SR.vert d) = v j →
      d = fwd j ∨ d = bwd ⟨(j.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩ := by
    intro j d hmk hvj
    obtain ⟨i, rfl | rfl⟩ := hdart_in_Fr d hmk
    · left
      have hij : i = j := hv_inj ((hbFwd_start i).symm.trans hvj)
      subst hij; rfl
    · right
      have hij : (⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j :=
        hv_inj ((hbFwd_end i).symm.trans hvj)
      have hval := congrArg Fin.val hij
      dsimp only at hval
      have hi' := i.2; have hj' := j.2
      have hieq : i = ⟨(j.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp only
        by_cases hi1 : i.1 + 1 < k
        · rw [Nat.mod_eq_of_lt hi1] at hval
          have : j.1 + k - 1 = i.1 + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi']
        · have hi1' : i.1 + 1 = k := by omega
          rw [hi1', Nat.mod_self] at hval
          have : j.1 + k - 1 = k - 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hieq]
  -- `D.SR.rot` has no fixed point at any vertex `v j` (since `fwd j ≠ bwd (j - 1)` both sit at `v j`)
  have hrot_ne_self : ∀ (j : Fin k) (d : Fin D.SR.m × Bool),
      D.vEquiv (D.SR.vert d) = v j → D.SR.rot d ≠ d := by
    intro j d hvd hfix
    let jPrev : Fin k := ⟨(j.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩
    have hjPrev_val : (j.1 = 0 ∧ jPrev.1 = k - 1) ∨ (0 < j.1 ∧ jPrev.1 = j.1 - 1) := by
      have hj2 := j.2
      by_cases hj0 : j.1 = 0
      · left; refine ⟨hj0, ?_⟩
        dsimp only [jPrev]; rw [hj0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      · right; refine ⟨by omega, ?_⟩
        dsimp only [jPrev]
        have : j.1 + k - 1 = (j.1 - 1) + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hjne : j ≠ jPrev := by
      intro h; have := congrArg Fin.val h; rcases hjPrev_val with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hne_darts : fwd j ≠ bwd jPrev := fun h =>
      hjne (heFin_inj (congrArg Prod.fst h))
    have hv_fwd : D.SR.vert (fwd j) = D.SR.vert d :=
      D.vEquiv.injective ((hbFwd_start j).trans hvd.symm)
    have hv_bwd : D.SR.vert (bwd jPrev) = D.SR.vert d := by
      apply D.vEquiv.injective
      have h1 := hbFwd_end jPrev
      have hmod : (jPrev.1 + 1) % k = j.1 := by
        have hj2 := j.2
        rcases hjPrev_val with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h2, show k - 1 + 1 = k by omega, Nat.mod_self, h1]
        · rw [h2, show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt hj2]
      have h2 : (⟨(jPrev.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j := Fin.ext hmod
      rw [h2] at h1
      exact h1.trans hvd.symm
    have hfixed_all : ∀ x, D.SR.vert x = D.SR.vert d → x = d := by
      intro x hx
      obtain ⟨t, ht⟩ := D.isValid.2.2 d x hx.symm
      have hiter : ∀ n, D.SR.rot^[n] d = d := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply', ih, hfix]
      rw [hiter] at ht; exact ht.symm
    exact hne_darts ((hfixed_all _ hv_fwd).trans (hfixed_all _ hv_bwd).symm)
  -- Pick a dart of `eFin 0` in `F_r`!
  let z0 : Fin k := ⟨0, by omega⟩
  have h0_in : (D.eEquiv (eFin z0)).1 ⊆ closure (D.fEquiv F_r).1 := by
    simpa [F_r, eFin] using (hr_edges (e z0)).mpr ⟨z0, rfl⟩
  have h0_face := (D.edge_subset_closure_iff F_r (eFin z0)).mp h0_in
  -- Either `fwd z0` is in `F_r` OR `bwd z0` is in `F_r`!
  have h0_fb : Quot.mk D.SR.toMap.fStep (D.SR.toMapEquiv.symm (fwd z0, false)) = F_r ∨
      Quot.mk D.SR.toMap.fStep (D.SR.toMapEquiv.symm (bwd z0, false)) = F_r := by
    cases hbf : bFwd z0 <;> simp only [fwd, bwd, hbf, Bool.not_false, Bool.not_true]
    · exact h0_face
    · exact h0_face.symm
  -- Helper: `faceStep` keeps flags in `F_r`
  have hface_pres : ∀ d : Fin D.SR.m × Bool,
      Quot.mk D.SR.toMap.fStep (D.SR.toMapEquiv.symm (d, false)) = F_r →
      Quot.mk D.SR.toMap.fStep (D.SR.toMapEquiv.symm (D.SR.facePerm d, false)) = F_r := by
    intro d hd
    rw [← SignedRotation.toMapEquiv_faceStep_false D.allPos]
    exact (D.SR.toMap.sameFace_faceStep_iterate _ 1).symm.trans hd
  rcases h0_fb with hfwd0 | hbwd0
  · -- **Forward case:** `facePerm^[t] (fwd z0) = fwd (t % k)`!
    have hstep_fwd : ∀ i : Fin k,
        Quot.mk D.SR.toMap.fStep (D.SR.toMapEquiv.symm (fwd i, false)) = F_r →
        D.SR.facePerm (fwd i) = fwd ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
      intro i hi
      let iNext : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
      have hmk := hface_pres (fwd i) hi
      have hvi : D.vEquiv (D.SR.vert (D.SR.facePerm (fwd i))) = v iNext := by
        change D.vEquiv (D.SR.vert (D.SR.rot (bwd i))) = v iNext
        rw [D.isValid.1]
        exact hbFwd_end i
      rcases hdart_at_v iNext (D.SR.facePerm (fwd i)) hmk hvi with h | h
      · exact h
      · exfalso
        have hprev : (⟨(iNext.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i := by
          apply Fin.ext; dsimp only [iNext]; have hi2 := i.2
          by_cases hi1 : i.1 + 1 < k
          · rw [Nat.mod_eq_of_lt hi1]
            have : i.1 + 1 + k - 1 = i.1 + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi2]
          · have hi1' : i.1 + 1 = k := by omega
            rw [hi1', Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        rw [hprev] at h
        exact hrot_ne_self iNext (bwd i) (hbFwd_end i) h
    have hiter_fwd : ∀ t : ℕ,
        D.SR.facePerm^[t] (fwd z0) = fwd ⟨t % k, Nat.mod_lt _ (by omega)⟩ ∧
        Quot.mk D.SR.toMap.fStep (D.SR.toMapEquiv.symm (fwd ⟨t % k, Nat.mod_lt _ (by omega)⟩, false)) = F_r := by
      intro t
      induction t with
      | zero => exact ⟨by simp [z0], by simpa [z0] using hfwd0⟩
      | succ t ih =>
        rw [Function.iterate_succ_apply', ih.1, hstep_fwd _ ih.2]
        have hmod : ((t % k + 1) % k) = (t + 1) % k := by simp [Nat.add_mod]
        have hfin : (⟨(t % k + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
            ⟨(t + 1) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
        rw [hfin]
        refine ⟨rfl, ?_⟩
        have h1 := hface_pres _ ih.2
        rw [hstep_fwd _ ih.2, hfin] at h1
        exact h1
    let x : Fin D.SR.toMap.F := D.SR.toMapEquiv.symm (fwd z0, false)
    have hfl : D.SR.toMap.faceLength x = k := by
      have hper : D.SR.toMap.faceStep^[k] x = x := by
        change D.SR.toMap.faceStep^[k] (D.SR.toMapEquiv.symm (fwd z0, false)) = _
        rw [SignedRotation.toMapEquiv_faceStep_false_iterate D.allPos, (hiter_fwd k).1]
        simp [x, z0]
      have hle := Function.IsPeriodicPt.minimalPeriod_le (by omega : 0 < k) hper
      have hpos : 0 < D.SR.toMap.faceLength x :=
        Function.minimalPeriod_pos_of_mem_periodicPts ⟨k, by omega, hper⟩
      by_contra hne
      have hlt : D.SR.toMap.faceLength x < k := lt_of_le_of_ne hle hne
      have hp := Map.faceStep_iterate_faceLength D.SR.toMap x
      change D.SR.toMap.faceStep^[D.SR.toMap.faceLength x] (D.SR.toMapEquiv.symm (fwd z0, false)) =
        D.SR.toMapEquiv.symm (fwd z0, false) at hp
      rw [SignedRotation.toMapEquiv_faceStep_false_iterate D.allPos, (hiter_fwd _).1] at hp
      have heq := congrArg (fun z => (D.SR.toMapEquiv z).1.1) hp
      simp only [Equiv.apply_symm_apply, fwd] at heq
      have hidx := congrArg Fin.val (heFin_inj heq)
      simp only [z0, Nat.mod_eq_of_lt hlt] at hidx
      omega
    refine ⟨x, hfwd0, hfl, Or.inl fun i => ?_⟩
    change D.vEquiv (D.SR.vert (D.SR.toMapEquiv
      (D.SR.toMap.faceStep^[i.1] (D.SR.toMapEquiv.symm (fwd z0, false)))).1) = v i
    rw [SignedRotation.toMapEquiv_faceStep_false_iterate D.allPos, (hiter_fwd i.1).1,
      Equiv.apply_symm_apply]
    have hfin : (⟨i.1 % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i :=
      Fin.ext (Nat.mod_eq_of_lt i.2)
    rw [hfin]
    exact hbFwd_start i
  · -- **Reverse case:** `facePerm^[t] (bwd (k - 1)) = bwd ((k - 1 - t) % k)` — first start at `bwd z0`!
    have hstep_bwd : ∀ i : Fin k,
        Quot.mk D.SR.toMap.fStep (D.SR.toMapEquiv.symm (bwd i, false)) = F_r →
        D.SR.facePerm (bwd i) = bwd ⟨(i.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩ := by
      intro i hi
      have hmk := hface_pres (bwd i) hi
      have hfb : D.SR.facePerm (bwd i) = D.SR.rot (fwd i) := by
        change D.SR.rot (SignedRotation.flipDart (bwd i)) = _
        rw [hflip_bwd]
      have hvi : D.vEquiv (D.SR.vert (D.SR.facePerm (bwd i))) = v i := by
        rw [hfb, D.isValid.1]
        exact hbFwd_start i
      rcases hdart_at_v i (D.SR.facePerm (bwd i)) hmk hvi with h | h
      · exfalso
        rw [hfb] at h
        exact hrot_ne_self i (fwd i) (hbFwd_start i) h
      · exact h
    -- Note `bwd (k - 1)` is reached in `1` step from `bwd z0`!
    let zLast : Fin k := ⟨k - 1, by omega⟩
    have hbwd_last : Quot.mk D.SR.toMap.fStep (D.SR.toMapEquiv.symm (bwd zLast, false)) = F_r := by
      have h1 := hface_pres (bwd z0) hbwd0
      rw [hstep_bwd z0 hbwd0] at h1
      have hfin : (⟨(z0.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = zLast := by
        apply Fin.ext; dsimp only [z0, zLast]
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      rwa [hfin] at h1
    have hiter_bwd : ∀ t : ℕ, t < k →
        D.SR.facePerm^[t] (bwd zLast) = bwd ⟨k - 1 - t, by omega⟩ ∧
        Quot.mk D.SR.toMap.fStep (D.SR.toMapEquiv.symm (bwd ⟨k - 1 - t, by omega⟩, false)) = F_r := by
      intro t
      induction t with
      | zero => intro _; exact ⟨rfl, hbwd_last⟩
      | succ t ih =>
        intro ht
        obtain ⟨h1, h2⟩ := ih (by omega)
        rw [Function.iterate_succ_apply', h1, hstep_bwd _ h2]
        have hfin : (⟨((k - 1 - t) + k - 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
            ⟨k - 1 - (t + 1), by omega⟩ := by
          apply Fin.ext; dsimp only
          have : (k - 1 - t) + k - 1 = (k - 1 - (t + 1)) + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hfin]
        refine ⟨rfl, ?_⟩
        have h3 := hface_pres _ h2
        rw [hstep_bwd _ h2, hfin] at h3
        exact h3
    -- One more step from `bwd z0` returns to `bwd zLast`, so period is `k`!
    have hper_bwd : D.SR.facePerm^[k] (bwd zLast) = bwd zLast := by
      have hk1 : k = (k - 1) + 1 := by omega
      rw [hk1, Function.iterate_succ_apply']
      obtain ⟨h1, h2⟩ := hiter_bwd (k - 1) (by omega)
      rw [h1, hstep_bwd _ h2]
      have hfin : (⟨((k - 1 - (k - 1)) + k - 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = zLast := by
        apply Fin.ext; dsimp only [zLast]
        rw [Nat.sub_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [hfin]
    let xStart : Fin D.SR.toMap.F :=
      D.SR.toMapEquiv.symm (bwd ⟨k - 2, by omega⟩, false)
    have hxStart_face : Quot.mk D.SR.toMap.fStep xStart = F_r := by
      have := (hiter_bwd 1 (by omega)).2
      simpa [xStart, show k - 1 - 1 = k - 2 by omega] using this
    have hiter_start : ∀ t : ℕ, t < k →
        D.SR.facePerm^[t] (bwd ⟨k - 2, by omega⟩) =
          bwd ⟨(k - 2 + k - t) % k, Nat.mod_lt _ (by omega)⟩ := by
      intro t ht
      have hx1 : bwd ⟨k - 2, by omega⟩ = D.SR.facePerm^[1] (bwd zLast) := by
        have := (hiter_bwd 1 (by omega)).1
        simpa [show k - 1 - 1 = k - 2 by omega] using this.symm
      rw [hx1, ← Function.iterate_add_apply]
      by_cases ht1 : t + 1 < k
      · rw [(hiter_bwd (t + 1) ht1).1]
        congr 1; apply Fin.ext; dsimp only
        have : k - 2 + k - t = (k - 1 - (t + 1)) + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have htk : t + 1 = k := by omega
        rw [htk, hper_bwd]
        congr 1; apply Fin.ext; dsimp only [zLast]
        have : k - 2 + k - t = k - 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
    have hper_xStart : D.SR.toMap.faceStep^[k] xStart = xStart := by
      have hx1 : xStart = D.SR.toMap.faceStep^[1] (D.SR.toMapEquiv.symm (bwd zLast, false)) := by
        rw [SignedRotation.toMapEquiv_faceStep_false_iterate D.allPos]
        have := (hiter_bwd 1 (by omega)).1
        simpa [xStart, show k - 1 - 1 = k - 2 by omega] using congrArg (fun d => D.SR.toMapEquiv.symm (d, false)) this.symm
      rw [hx1, ← Function.iterate_add_apply, Nat.add_comm k 1, Function.iterate_add_apply,
        SignedRotation.toMapEquiv_faceStep_false_iterate D.allPos, hper_bwd]
    have hfl : D.SR.toMap.faceLength xStart = k := by
      have hle := Function.IsPeriodicPt.minimalPeriod_le (by omega : 0 < k) hper_xStart
      have hpos : 0 < D.SR.toMap.faceLength xStart :=
        Function.minimalPeriod_pos_of_mem_periodicPts ⟨k, by omega, hper_xStart⟩
      by_contra hne
      have hlt : D.SR.toMap.faceLength xStart < k := lt_of_le_of_ne hle hne
      have hp := Map.faceStep_iterate_faceLength D.SR.toMap xStart
      change D.SR.toMap.faceStep^[D.SR.toMap.faceLength xStart]
        (D.SR.toMapEquiv.symm (bwd ⟨k - 2, by omega⟩, false)) = _ at hp
      rw [SignedRotation.toMapEquiv_faceStep_false_iterate D.allPos, hiter_start _ hlt] at hp
      have heq := congrArg (fun z => (D.SR.toMapEquiv z).1.1) hp
      simp only [xStart, Equiv.apply_symm_apply, bwd] at heq
      have hidx := congrArg Fin.val (heFin_inj heq)
      dsimp only at hidx
      by_cases hfl_le : D.SR.toMap.faceLength xStart ≤ k - 2
      · have h1 : k - 2 + k - D.SR.toMap.faceLength xStart =
            (k - 2 - D.SR.toMap.faceLength xStart) + k := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hidx
        omega
      · have h1 : k - 2 + k - D.SR.toMap.faceLength xStart = k - 1 := by omega
        rw [h1, Nat.mod_eq_of_lt (by omega)] at hidx
        omega
    refine ⟨xStart, hxStart_face, hfl, Or.inr fun i => ?_⟩
    change D.vEquiv (D.SR.vert (D.SR.toMapEquiv
      (D.SR.toMap.faceStep^[i.1] (D.SR.toMapEquiv.symm (bwd ⟨k - 2, by omega⟩, false)))).1) =
      v ⟨k - 1 - i.1, by omega⟩
    rw [SignedRotation.toMapEquiv_faceStep_false_iterate D.allPos, hiter_start i.1 i.2,
      Equiv.apply_symm_apply, hbFwd_end]
    congr 1; apply Fin.ext; dsimp only
    have hi2 := i.2
    by_cases hi_le : i.1 ≤ k - 2
    · have h1 : k - 2 + k - i.1 = (k - 2 - i.1) + k := by omega
      have hm : (k - 2 + k - i.1) % k = k - 2 - i.1 := by
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm, show k - 2 - i.1 + 1 = k - 1 - i.1 by omega, Nat.mod_eq_of_lt (by omega)]
    · have hi_eq : i.1 = k - 1 := by omega
      have h1 : k - 2 + k - i.1 = k - 1 := by omega
      have hm : (k - 2 + k - i.1) % k = k - 1 := by
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      rw [hm, show k - 1 + 1 = k by omega, Nat.mod_self]
      omega

/-- Corollary: if `ω : List ℕ` appears at strictly increasing indices `idx : Fin ω.length → Fin k`
around a simple-cycle region `r` (under vertex labelling `lab : Fin D.SR.n → Option ℕ`), then
`(D.SR.toNodeMap lab).AppearsAround f_r ω`. -/
theorem appearsAround_of_cycle_region {Γ : Drawing (OnePoint EuclideanPlane)}
    (D : SphereRotationData Γ) {r : Set (OnePoint EuclideanPlane)} (hr : r ∈ Γ.R)
    {k : ℕ} (hk : 3 ≤ k) (v : Fin k → Γ.V) (hv_inj : Function.Injective v)
    (e : Fin k → Γ.E)
    (he_ends : ∀ i : Fin k, closure (e i).1 ∩ Γ.V =
      {(v i).1, (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩).1})
    (hr_edges : ∀ e' : Γ.E, e'.1 ⊆ closure r ↔ ∃ i : Fin k, e i = e')
    (lab : Fin D.SR.n → Option ℕ)
    (hlab_inj : ∀ u₁ u₂ w, lab u₁ = some w → lab u₂ = some w → u₁ = u₂)
    (ω : List ℕ) (idx : Fin ω.length → Fin k) (hmono : StrictMono idx)
    (hlab : ∀ j : Fin ω.length, lab (D.vEquiv.symm (v (idx j))) = some ω[j])
    {f_r : Fin D.SR.toMap.F} (hf_r : Quot.mk D.SR.toMap.fStep f_r = D.fEquiv.symm ⟨r, hr⟩) :
    (D.SR.toNodeMap lab).AppearsAround f_r ω := by
  obtain ⟨x, hfx, hfl, htrace⟩ := D.face_traces_simple_cycle hr hk v hv_inj e he_ends hr_edges
  have hsf : D.SR.toMap.SameFace f_r x := hf_r.trans hfx.symm
  rcases htrace with hfwd | hbwd
  · refine ⟨x, hsf, fun j => (idx j).1, fun _ _ h => hmono h, fun j => ?_, fun j => ?_⟩
    · change (idx j).1 < D.SR.toMap.faceLength x
      rw [hfl]; exact (idx j).2
    · change lab (D.SR.vert (D.SR.toMapEquiv (D.SR.toMap.faceStep^[(idx j).1] x)).1) = some ω[j]
      have h1 : D.SR.vert (D.SR.toMapEquiv (D.SR.toMap.faceStep^[(idx j).1] x)).1 =
          D.vEquiv.symm (v (idx j)) := by
        apply D.vEquiv.injective; rw [Equiv.apply_symm_apply]; exact hfwd (idx j)
      rw [h1, hlab j]
  · -- Reverse order: prove `AppearsAround f_r ω.reverse`, then apply `IsValid.appearsAround_reverse_iff`!
    have hM_valid : (D.SR.toNodeMap lab).IsValid :=
      D.SR.toNodeMap_isValid D.isValid D.isConnected hlab_inj
    let f_r' : Fin (D.SR.toNodeMap lab).F := f_r
    change (D.SR.toNodeMap lab).AppearsAround f_r' ω
    rw [← hM_valid.appearsAround_reverse_iff]
    let pos : Fin ω.reverse.length → ℕ := fun j =>
      k - 1 - (idx ⟨ω.length - 1 - j.1, by have hj := j.2; simp at hj; omega⟩).1
    refine ⟨x, hsf, pos, ?_, ?_, ?_⟩
    · intro j₁ j₂ hj
      have hj1 : j₁.1 < ω.length := by simpa using j₁.2
      have hj2 : j₂.1 < ω.length := by simpa using j₂.2
      have hlt : (idx ⟨ω.length - 1 - j₂.1, by omega⟩).1 <
          (idx ⟨ω.length - 1 - j₁.1, by omega⟩).1 :=
        hmono (Fin.mk_lt_mk.mpr (by omega))
      have hle : (idx ⟨ω.length - 1 - j₁.1, by omega⟩).1 < k :=
        (idx ⟨ω.length - 1 - j₁.1, by omega⟩).2
      dsimp only [pos]; omega
    · intro j
      change pos j < D.SR.toMap.faceLength x
      rw [hfl]; dsimp only [pos]; omega
    · intro j
      have hj : j.1 < ω.length := by simpa using j.2
      let i_rev : Fin ω.length := ⟨ω.length - 1 - j.1, by omega⟩
      let idx_pos : Fin k := ⟨pos j, by dsimp only [pos]; omega⟩
      change lab (D.SR.vert (D.SR.toMapEquiv (D.SR.toMap.faceStep^[idx_pos.1] x)).1) =
        some ω.reverse[j]
      have h1 : D.SR.vert (D.SR.toMapEquiv (D.SR.toMap.faceStep^[idx_pos.1] x)).1 =
          D.vEquiv.symm (v (idx i_rev)) := by
        apply D.vEquiv.injective
        rw [Equiv.apply_symm_apply, hbwd idx_pos]
        congr 1; apply Fin.ext
        have hlt := (idx i_rev).2
        dsimp only [idx_pos, pos, i_rev]; omega
      rw [h1, hlab i_rev]
      simp [i_rev, List.getElem_reverse]

end SphereRotationData

end MinorDecomp
