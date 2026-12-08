module

public import MinorDecomp.Rendition.Surface
public import MinorDecomp.Torso.Torso
public import MinorDecomp.Torso.MapCompressAlgo
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Pure correctness and linear encoding-size bounds for the Lemma 7.1 Word-RAM algorithm

This file bridges the concrete Word-RAM construction of **Lemma 7.1** (`Lemma71Algo.lean`) to the
statement's `AlmostEmbedding.IsAlmostEmbedding`, surface invariants, structural bounds, and linear
encoding-size bound `E'.encode.length ≤ lemma71LinFactor a b w σ * (P.card + edges.length + 1)`.

## Main results
* `baseMapRestrict`: public executable restriction of a `BaseMap` by unlabeling `A'` and keeping
  only real edges in `F - A'`.
* `lemma71Algo_correct`: if `E'` is built from `E₀` by:
  1. computing `A'` (`Nodup`, `A'.toFinset = Z ∪ ⋃_{disc} W.verts`),
  2. restricting `E₀.map` to `baseMapRestrict E₀.map A'.toFinset F` and compressing via `mapCompress`
     (`MapCompressed`) to `(M', vFaces')`,
  3. building each surviving vortex `W'_k` with surviving society vertices `W.sites.filter (· ∉ Z)`,
     deduplicated surviving vertices (`W'_k.verts.Nodup`, `toFinset = W.verts.toFinset \ Z`),
     deduplicated surviving edges (`W'_k.edges` matching `W.edges ∩ (F - Z)` up to unordered pairs
     with `∑ W'_k.edges.length ≤ F_graph.m`), deduplicated merged bags (`b.Nodup`), and compressed
     face `vFaces'[k]`,
  then `E'` satisfies all guarantees of **Lemma 7.1** AND the linear encoding-size bound
  `E'.encode.length ≤ lemma71LinFactor a b w σ * (P.card + F_graph.m + 1)`.
-/

@[expose] public section

namespace MinorDecomp

/-! ## Concrete base-map restriction -/

/-- Public restriction of a `BaseMap` to vertices outside `A'` and real edges of `F` with neither
endpoint in `A'`. -/
noncomputable abbrev baseMapRestrict (M : BaseMap) (A' : Finset ℕ) (F : SimpleGraph ℕ) : BaseMap where
  toMap := M.toMap
  lab x :=
    match M.lab x with
    | none => none
    | some v => if v ∈ A' then none else some v
  real x :=
    M.real x &&
      match M.lab x, M.lab (M.t0 x) with
      | some u, some v =>
        letI := Classical.propDecidable (u ∉ A' ∧ v ∉ A' ∧ F.Adj u v)
        decide (u ∉ A' ∧ v ∉ A' ∧ F.Adj u v)
      | _, _ => false

theorem baseMapRestrict_lab_eq_some_iff {M : BaseMap} {A' : Finset ℕ} {F : SimpleGraph ℕ}
    {x : Fin M.F} {v : ℕ} :
    (baseMapRestrict M A' F).lab x = some v ↔ M.lab x = some v ∧ v ∉ A' := by
  dsimp [baseMapRestrict]
  cases h : M.lab x with
  | none => simp
  | some u =>
    by_cases hu : u ∈ A'
    · simp only [hu, ↓reduceIte, Option.some.injEq, reduceCtorEq, false_iff, not_and]
      rintro rfl; exact fun hnot => hnot hu
    · simp only [hu, ↓reduceIte, Option.some.injEq, iff_self_and]
      rintro rfl; exact hu

theorem baseMapRestrict_real_eq_true_iff {M : BaseMap} {A' : Finset ℕ} {F : SimpleGraph ℕ}
    {x : Fin M.F} :
    (baseMapRestrict M A' F).real x = true ↔
      M.real x = true ∧ ∃ u v, M.lab x = some u ∧ M.lab (M.t0 x) = some v ∧
        u ∉ A' ∧ v ∉ A' ∧ F.Adj u v := by
  classical
  dsimp [baseMapRestrict]
  rw [Bool.and_eq_true]
  refine and_congr_right fun _ => ?_
  cases hx : M.lab x <;> cases h0 : M.lab (M.t0 x) <;> simp

theorem baseMapRestrict_isValid {M : BaseMap} (hM : M.IsValid) (A' : Finset ℕ)
    (F : SimpleGraph ℕ) : (baseMapRestrict M A' F).IsValid := by
  have hC := hM.isClosed
  refine ⟨⟨hC, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x
    refine ⟨?_, ?_⟩
    · dsimp [baseMapRestrict]; rw [hM.lab_t1]
    · dsimp [baseMapRestrict]; rw [hM.lab_t2]
  · intro x y v hx hy
    rw [baseMapRestrict_lab_eq_some_iff] at hx hy
    exact hM.1.2.2 x y v hx.1 hy.1
  · intro x
    refine ⟨Bool.eq_iff_iff.mpr ?_, Bool.eq_iff_iff.mpr ?_⟩
    · rw [baseMapRestrict_real_eq_true_iff, baseMapRestrict_real_eq_true_iff, hM.real_t0]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨u, v, h1, h2, hu, hv, hadj⟩
        rw [hC.t0_t0] at h2
        exact ⟨v, u, h2, h1, hv, hu, F.adj_symm hadj⟩
      · rintro ⟨u, v, h1, h2, hu, hv, hadj⟩
        exact ⟨v, u, h2, by rw [hC.t0_t0]; exact h1, hv, hu, F.adj_symm hadj⟩
    · rw [baseMapRestrict_real_eq_true_iff, baseMapRestrict_real_eq_true_iff, hM.real_t2]
      refine and_congr_right fun _ => ?_
      have hlab2 : M.lab (M.t2 x) = M.lab x := hM.lab_t2 x
      have hlab02 : M.lab (M.t0 (M.t2 x)) = M.lab (M.t0 x) := by
        rw [hC.t0_t2, hM.lab_t2]
      simp only [hlab2, hlab02]
  · intro x hx
    rw [baseMapRestrict_real_eq_true_iff] at hx
    rcases hx with ⟨_, u, v, h1, h2, hu, hv, hadj⟩
    have h1' : (baseMapRestrict M A' F).lab x = some u :=
      baseMapRestrict_lab_eq_some_iff.mpr ⟨h1, hu⟩
    have h2' : (baseMapRestrict M A' F).lab ((baseMapRestrict M A' F).t0 x) = some v :=
      baseMapRestrict_lab_eq_some_iff.mpr ⟨h2, hv⟩
    rw [h1', h2']
    exact ⟨Option.some_ne_none u, Option.some_ne_none v,
      fun h => F.loopless.irrefl u (Option.some.inj h ▸ hadj)⟩
  · intro x y hx hy hpair
    rw [baseMapRestrict_real_eq_true_iff] at hx hy
    rcases hx with ⟨hrx, ux, vx, hx1, hx2, hux, hvx, _⟩
    rcases hy with ⟨hry, uy, vy, hy1, hy2, huy, hvy, _⟩
    have hx1' : (baseMapRestrict M A' F).lab x = some ux := baseMapRestrict_lab_eq_some_iff.mpr ⟨hx1, hux⟩
    have hx2' : (baseMapRestrict M A' F).lab ((baseMapRestrict M A' F).t0 x) = some vx :=
      baseMapRestrict_lab_eq_some_iff.mpr ⟨hx2, hvx⟩
    have hy1' : (baseMapRestrict M A' F).lab y = some uy := baseMapRestrict_lab_eq_some_iff.mpr ⟨hy1, huy⟩
    have hy2' : (baseMapRestrict M A' F).lab ((baseMapRestrict M A' F).t0 y) = some vy :=
      baseMapRestrict_lab_eq_some_iff.mpr ⟨hy2, hvy⟩
    rw [hx1', hx2', hy1', hy2'] at hpair
    exact hM.2.2.2 x y hrx hry (by rw [hx1, hx2, hy1, hy2]; exact hpair)

theorem baseMapRestrict_isNode_iff {M : BaseMap} {A' : Finset ℕ} {F : SimpleGraph ℕ} {v : ℕ} :
    (baseMapRestrict M A' F).IsNode v ↔ M.IsNode v ∧ v ∉ A' := by
  constructor
  · rintro ⟨x, hx⟩
    rw [baseMapRestrict_lab_eq_some_iff] at hx
    exact ⟨⟨x, hx.1⟩, hx.2⟩
  · rintro ⟨⟨x, hx⟩, hnot⟩
    exact ⟨x, baseMapRestrict_lab_eq_some_iff.mpr ⟨hx, hnot⟩⟩

theorem baseMapRestrict_baseAdj_iff {M : BaseMap} {A' : Finset ℕ} {F : SimpleGraph ℕ}
    {u v : ℕ} :
    (baseMapRestrict M A' F).BaseAdj u v ↔ M.BaseAdj u v ∧ u ∉ A' ∧ v ∉ A' ∧ F.Adj u v := by
  constructor
  · rintro ⟨x, hr, h1, h2⟩
    rw [baseMapRestrict_real_eq_true_iff] at hr
    rw [baseMapRestrict_lab_eq_some_iff] at h1 h2
    rcases hr with ⟨hr0, u', v', hu', hv', _, _, hadj⟩
    have hu_eq : u' = u := Option.some.inj (hu'.symm.trans h1.1)
    have hv_eq : v' = v := Option.some.inj (hv'.symm.trans h2.1)
    subst hu_eq; subst hv_eq
    exact ⟨⟨x, hr0, h1.1, h2.1⟩, h1.2, h2.2, hadj⟩
  · rintro ⟨⟨x, hr0, h1, h2⟩, hu, hv, hadj⟩
    exact ⟨x, baseMapRestrict_real_eq_true_iff.mpr ⟨hr0, u, v, h1, h2, hu, hv, hadj⟩,
      baseMapRestrict_lab_eq_some_iff.mpr ⟨h1, hu⟩,
      baseMapRestrict_lab_eq_some_iff.mpr ⟨h2, hv⟩⟩

private lemma sublist_strictMono_emb' {α : Type*} {ω' ω : List α} (h : List.Sublist ω' ω) :
    ∃ emb : Fin ω'.length → Fin ω.length, StrictMono emb ∧ ∀ i, ω[emb i] = ω'[i] := by
  induction h with
  | slnil => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | cons a _ ih =>
    rcases ih with ⟨emb, hmono, hget⟩
    refine ⟨fun i => (emb i).succ, fun i j hij => Fin.succ_lt_succ_iff.mpr (hmono hij), fun i => ?_⟩
    simpa using hget i
  | cons_cons a _ ih =>
    rcases ih with ⟨emb, hmono, hget⟩
    refine ⟨fun i => Fin.cases ⟨0, Nat.zero_lt_succ _⟩ (fun j => (emb j).succ) i, ?_, ?_⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (lt_irrefl _ hij).elim
        | succ j' => exact Fin.mk_lt_mk.mpr (Nat.zero_lt_succ _)
      | succ i' =>
        cases j using Fin.cases with
        | zero => exact (Nat.not_lt_zero _ (Fin.mk_lt_mk.mp hij)).elim
        | succ j' => exact Fin.succ_lt_succ_iff.mpr (hmono (Fin.succ_lt_succ_iff.mp hij))
    · intro i
      refine Fin.cases (by simp) (fun j => by simpa using hget j) i

theorem baseMapRestrict_appearsAround_sublist {M : BaseMap} {A' : Finset ℕ}
    {F : SimpleGraph ℕ} {f₀ : Fin M.F} {ω ω' : List ℕ}
    (ha : M.AppearsAround f₀ ω) (hsub : List.Sublist ω' ω) (havoid : ∀ v ∈ ω', v ∉ A') :
    (baseMapRestrict M A' F).AppearsAround f₀ ω' := by
  obtain ⟨x, hfx, pos, hmono, hlt, hlab⟩ := ha
  obtain ⟨emb, hemb_mono, hemb_get⟩ := sublist_strictMono_emb' hsub
  refine ⟨x, hfx, fun i => pos (emb i), hmono.comp hemb_mono, fun i => hlt (emb i), fun i => ?_⟩
  rw [baseMapRestrict_lab_eq_some_iff]
  exact ⟨by rw [hlab (emb i), hemb_get i], havoid ω'[i] (List.getElem_mem i.2)⟩

/-! ## Concrete surviving indices and merged bag blocks (computable over `markZ`) -/

/-- Surviving index positions in `W.sites` relative to `markZ`: those `j < W.sites.length` with
`markZ.getD W.sites[j] 0 = 0`. -/
def survIdxL (W : Vortex) (markZ : List ℕ) : List ℕ :=
  (List.range W.sites.length).filter fun j => decide (markZ.getD (W.sites.getD j 0) 0 = 0)

/-- Lower endpoint (inclusive) of the block of old bags assigned to surviving society vertex `r`. -/
def blockLoL (W : Vortex) (markZ : List ℕ) (r : ℕ) : ℕ :=
  if r = 0 then 0
  else if hr : r - 1 < (survIdxL W markZ).length then (survIdxL W markZ)[r - 1]'hr + 1
  else W.sites.length

/-- Upper endpoint (exclusive) of the block of old bags assigned to surviving society vertex `r`. -/
def blockHiL (W : Vortex) (markZ : List ℕ) (r : ℕ) : ℕ :=
  if hr : r + 1 < (survIdxL W markZ).length then
    (survIdxL W markZ)[r]'(Nat.lt_of_succ_lt hr) + 1
  else W.sites.length

/-- The merged bag finset at surviving position `r`: union of old bags over `[blockLoL r, blockHiL r)`
minus `Z`. -/
def mergedBagL (W : Vortex) (markZ : List ℕ) (Z : Finset ℕ) (r : ℕ) : Finset ℕ :=
  ((Finset.Ico (blockLoL W markZ r) (blockHiL W markZ r)).biUnion fun j =>
    (W.bags.getD j []).toFinset) \ Z

private lemma survIdxL_lt (W : Vortex) (markZ : List ℕ) {r : ℕ} (hr : r < (survIdxL W markZ).length) :
    (survIdxL W markZ)[r]'hr < W.sites.length := by
  have hmem := List.getElem_mem hr
  exact List.mem_range.mp (List.mem_filter.mp hmem).1

private lemma survIdxL_pairwise_lt (W : Vortex) (markZ : List ℕ) :
    (survIdxL W markZ).Pairwise (· < ·) := by
  unfold survIdxL
  refine List.Pairwise.filter _ ?_
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa using hij

private lemma survIdxL_strict {W : Vortex} {markZ : List ℕ} {r₁ r₂ : ℕ}
    (h₁ : r₁ < (survIdxL W markZ).length) (h₂ : r₂ < (survIdxL W markZ).length) (hlt : r₁ < r₂) :
    (survIdxL W markZ)[r₁]'h₁ < (survIdxL W markZ)[r₂]'h₂ :=
  (List.pairwise_iff_getElem.mp (survIdxL_pairwise_lt W markZ)) r₁ r₂ h₁ h₂ hlt

private lemma survIdxL_map_eq_filter (W : Vortex) (markZ : List ℕ) :
    (survIdxL W markZ).map (fun j => W.sites.getD j 0) =
      W.sites.filter (fun v => decide (markZ.getD v 0 = 0)) := by
  have hsites : W.sites = (List.range W.sites.length).map (fun j => W.sites.getD j 0) := by
    apply List.ext_getElem (by simp)
    intro k hk₁ hk₂
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hk₁]
  conv_rhs => rw [hsites]
  rw [List.filter_map]
  rfl

private lemma blockLoL_le_surv_lt_blockHiL (W : Vortex) (markZ : List ℕ) {r : ℕ}
    (hr : r < (survIdxL W markZ).length) :
    blockLoL W markZ r ≤ (survIdxL W markZ)[r]'hr ∧ (survIdxL W markZ)[r]'hr < blockHiL W markZ r := by
  constructor
  · unfold blockLoL
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hrm : r - 1 < (survIdxL W markZ).length := by wr_omega
      simp only [hr0, ↓reduceIte, hrm, ↓reduceDIte]
      exact Nat.succ_le_of_lt (survIdxL_strict hrm hr (by wr_omega))
  · unfold blockHiL
    by_cases hr1 : r + 1 < (survIdxL W markZ).length
    · simp only [hr1, ↓reduceDIte]; exact Nat.lt_succ_self _
    · simp only [hr1, ↓reduceDIte]; exact survIdxL_lt W markZ hr

private lemma blockHiL_le_sites_length (W : Vortex) (markZ : List ℕ) (r : ℕ) :
    blockHiL W markZ r ≤ W.sites.length := by
  unfold blockHiL
  split_ifs with hr
  · exact Nat.succ_le_of_lt (survIdxL_lt W markZ (Nat.lt_of_succ_lt hr))
  · exact le_rfl

private lemma blockHiL_eq_blockLoL_succ (W : Vortex) (markZ : List ℕ) {r : ℕ}
    (hr : r + 1 < (survIdxL W markZ).length) :
    blockHiL W markZ r = blockLoL W markZ (r + 1) := by
  unfold blockHiL blockLoL
  simp [hr, Nat.lt_of_succ_lt hr]

private lemma blockHiL_le_blockLoL_of_lt (W : Vortex) (markZ : List ℕ) {r₁ r₂ : ℕ}
    (h₁ : r₁ < (survIdxL W markZ).length) (h₂ : r₂ < (survIdxL W markZ).length) (hlt : r₁ < r₂) :
    blockHiL W markZ r₁ ≤ blockLoL W markZ r₂ := by
  have hr₁1 : r₁ + 1 < (survIdxL W markZ).length := by wr_omega
  have hr₂0 : r₂ ≠ 0 := by wr_omega
  have hr₂m : r₂ - 1 < (survIdxL W markZ).length := by wr_omega
  unfold blockHiL blockLoL
  simp only [hr₁1, hr₂0, ↓reduceIte, hr₂m, ↓reduceDIte]
  have hle : r₁ ≤ r₂ - 1 := by wr_omega
  rcases Nat.eq_or_lt_of_le hle with heq | hstrict
  · simp [heq]
  · exact Nat.succ_le_succ (le_of_lt (survIdxL_strict h₁ hr₂m hstrict))

private lemma exists_blockL_of_lt (W : Vortex) (markZ : List ℕ)
    (hne : 0 < (survIdxL W markZ).length) {j : ℕ} (hj : j < W.sites.length) :
    ∃ r, ∃ _hr : r < (survIdxL W markZ).length, blockLoL W markZ r ≤ j ∧ j < blockHiL W markZ r := by
  suffices h : ∀ k : ℕ, 0 < k → k ≤ (survIdxL W markZ).length → j < blockHiL W markZ (k - 1) →
      ∃ r, r < k ∧ blockLoL W markZ r ≤ j ∧ j < blockHiL W markZ r by
    have hlast : blockHiL W markZ ((survIdxL W markZ).length - 1) = W.sites.length := by
      unfold blockHiL
      have hnot : ¬ ((survIdxL W markZ).length - 1) + 1 < (survIdxL W markZ).length := by wr_omega
      simp [hnot]
    obtain ⟨r, hrk, hlo, hhi⟩ := h (survIdxL W markZ).length hne le_rfl (hlast.symm ▸ hj)
    exact ⟨r, hrk, hlo, hhi⟩
  intro k
  induction k with
  | zero => intro h0; wr_omega
  | succ k ih =>
    intro _ hle hlt
    by_cases hk0 : k = 0
    · subst hk0; exact ⟨0, Nat.zero_lt_one, by simp [blockLoL], hlt⟩
    · by_cases hlo : blockLoL W markZ k ≤ j
      · exact ⟨k, Nat.lt_succ_self k, hlo, hlt⟩
      · have hhi_prev : blockHiL W markZ (k - 1) = blockLoL W markZ k := by
          have := blockHiL_eq_blockLoL_succ W markZ (r := k - 1) (by wr_omega)
          rwa [Nat.sub_add_cancel (by wr_omega)] at this
        obtain ⟨r, hrk, h1, h2⟩ := ih (by wr_omega) (by wr_omega) (by wr_omega)
        exact ⟨r, Nat.lt_succ_of_lt hrk, h1, h2⟩

private lemma blockL_other_mem_Z {W : Vortex} {markZ : List ℕ} {Z : Finset ℕ}
    (hZiff : ∀ v ∈ W.sites, markZ.getD v 0 ≠ 0 ↔ v ∈ Z)
    {r : ℕ} (hr : r < (survIdxL W markZ).length) {j : ℕ}
    (hlo : blockLoL W markZ r ≤ j) (hhi : j < blockHiL W markZ r)
    (hne : j ≠ (survIdxL W markZ)[r]'hr) :
    ∃ hj : j < W.sites.length, W.sites[j]'hj ∈ Z := by
  have hj : j < W.sites.length := lt_of_lt_of_le hhi (blockHiL_le_sites_length W markZ r)
  refine ⟨hj, ?_⟩
  by_contra hnotZ
  have hzero : markZ.getD (W.sites.getD j 0) 0 = 0 := by
    rw [List.getD_eq_getElem _ _ hj]
    have := (hZiff _ (List.getElem_mem hj)).not.mpr hnotZ
    exact not_not.mp this
  have hmem : j ∈ survIdxL W markZ :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hj, decide_eq_true hzero⟩
  rcases List.mem_iff_getElem.mp hmem with ⟨q, hq, hqj⟩
  rcases lt_trichotomy q r with hlt | heq | hgt
  · have hr0 : r ≠ 0 := by wr_omega
    have hrm : r - 1 < (survIdxL W markZ).length := by wr_omega
    unfold blockLoL at hlo
    simp only [hr0, ↓reduceIte, hrm, ↓reduceDIte] at hlo
    have hq_le : q ≤ r - 1 := by wr_omega
    have hval_le : (survIdxL W markZ)[q]'hq ≤ (survIdxL W markZ)[r - 1]'hrm := by
      rcases Nat.eq_or_lt_of_le hq_le with hEq | hLt
      · simp [hEq]
      · exact le_of_lt (survIdxL_strict hq hrm hLt)
    wr_omega
  · subst heq; exact hne hqj.symm
  · have hr1 : r + 1 < (survIdxL W markZ).length := by wr_omega
    unfold blockHiL at hhi
    simp only [hr1, ↓reduceDIte] at hhi
    have hval_lt := survIdxL_strict hr hq hgt
    wr_omega

private lemma blockL_length_le {W : Vortex} {markZ : List ℕ} {Z : Finset ℕ}
    (hnd : W.sites.Nodup) (hZiff : ∀ v ∈ W.sites, markZ.getD v 0 ≠ 0 ↔ v ∈ Z)
    {r : ℕ} (hr : r < (survIdxL W markZ).length) :
    blockHiL W markZ r - blockLoL W markZ r ≤ Z.card + 1 := by
  let S : Finset ℕ := (Finset.Ico (blockLoL W markZ r) (blockHiL W markZ r)).erase ((survIdxL W markZ)[r]'hr)
  have hmem_s : (survIdxL W markZ)[r]'hr ∈ Finset.Ico (blockLoL W markZ r) (blockHiL W markZ r) :=
    Finset.mem_Ico.mpr (blockLoL_le_surv_lt_blockHiL W markZ hr)
  have hScard : S.card + 1 = blockHiL W markZ r - blockLoL W markZ r := by
    rw [Finset.card_erase_of_mem hmem_s, Nat.card_Ico]
    have := blockLoL_le_surv_lt_blockHiL W markZ hr; wr_omega
  have hS_le : S.card ≤ Z.card := by
    have hmaps : ∀ j ∈ S, W.sites.getD j 0 ∈ Z := by
      intro j hj
      rw [Finset.mem_erase, Finset.mem_Ico] at hj
      obtain ⟨hj_lt, hjZ⟩ := blockL_other_mem_Z hZiff hr hj.2.1 hj.2.2 hj.1
      rwa [List.getD_eq_getElem _ _ hj_lt]
    have hinj : Set.InjOn (fun j => W.sites.getD j 0) (S : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_Ico] at hj₁ hj₂
      have h1 : j₁ < W.sites.length := lt_of_lt_of_le hj₁.2.2 (blockHiL_le_sites_length W markZ r)
      have h2 : j₂ < W.sites.length := lt_of_lt_of_le hj₂.2.2 (blockHiL_le_sites_length W markZ r)
      dsimp only at heq
      rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at heq
      exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨j₁, h1⟩) (a₂ := ⟨j₂, h2⟩) heq)
    calc S.card = (S.image fun j => W.sites.getD j 0).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Z.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
  wr_omega

theorem mergedBagL_card_le {W : Vortex} {markZ : List ℕ} {Z : Finset ℕ} {w : ℕ}
    (hpd : W.IsPathDecomposition) (hnd : W.sites.Nodup)
    (hZiff : ∀ v ∈ W.sites, markZ.getD v 0 ≠ 0 ↔ v ∈ Z)
    (hbag : ∀ b ∈ W.bags, b.toFinset.card ≤ w) {r : ℕ} (hr : r < (survIdxL W markZ).length) :
    (mergedBagL W markZ Z r).card ≤ (Z.card + 1) * w := by
  have h1 : (mergedBagL W markZ Z r).card ≤
      ((Finset.Ico (blockLoL W markZ r) (blockHiL W markZ r)).biUnion fun j =>
        (W.bags.getD j []).toFinset).card := Finset.card_le_card Finset.sdiff_subset
  have h2 : ((Finset.Ico (blockLoL W markZ r) (blockHiL W markZ r)).biUnion fun j =>
      (W.bags.getD j []).toFinset).card ≤
      ∑ j ∈ Finset.Ico (blockLoL W markZ r) (blockHiL W markZ r), (W.bags.getD j []).toFinset.card :=
    Finset.card_biUnion_le
  have h3 : ∑ j ∈ Finset.Ico (blockLoL W markZ r) (blockHiL W markZ r), (W.bags.getD j []).toFinset.card ≤
      ∑ _j ∈ Finset.Ico (blockLoL W markZ r) (blockHiL W markZ r), w := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_lt : j < W.bags.length := by
      rw [hpd.1]
      exact lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 (blockHiL_le_sites_length W markZ r)
    rw [List.getD_eq_getElem _ _ hj_lt]
    exact hbag _ (List.getElem_mem hj_lt)
  rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul] at h3
  have h4 := Nat.mul_le_mul_right w (blockL_length_le hnd hZiff hr)
  wr_omega

/-! ## Concrete surviving vortex specification and linear encoding-size factor -/

/-- Specification of one surviving vortex `W'` produced by `Lemma71Algo` from an input vortex `W`
of `E₀` with `4 ≤ (survIdxL W markZ).length`, given `Z`, `F`, and the remapped face flag `face'`. -/
def SurvivingVortexSpec (W : Vortex) (markZ : List ℕ) (Z : Finset ℕ) (F : SimpleGraph ℕ)
    (face' : ℕ) (W' : Vortex) : Prop :=
  W'.sites = W.sites.filter (fun v => decide (markZ.getD v 0 = 0)) ∧
  W'.verts.Nodup ∧
  W'.verts.toFinset = W.verts.toFinset \ Z ∧
  (∀ e ∈ W'.edges, e ∈ W.edges ∧ e.1 ∉ Z ∧ e.2 ∉ Z ∧ F.Adj e.1 e.2) ∧
  (∀ u v, (∃ e ∈ W.edges, e.1 ∉ Z ∧ e.2 ∉ Z ∧ F.Adj e.1 e.2 ∧ Joins e u v) →
    ∃ e ∈ W'.edges, Joins e u v) ∧
  W'.bags.length = (survIdxL W markZ).length ∧
  (∀ r, ∀ hr : r < W'.bags.length, (W'.bags[r]'hr).Nodup ∧
    (W'.bags[r]'hr).toFinset = mergedBagL W markZ Z r) ∧
  W'.face = face'

/-- Linear encoding-size factor for Lemma 7.1's output almost embedding `E'` in terms of
`a = |A ∪ D|`, `b` (vortex count bound), `w` (input bag-order bound), and `σ` (genus + vortex bound):
`E'.encode.length ≤ lemma71LinFactor a b w σ * (P.card + edges.length + 1)`. -/
def lemma71LinFactor (a b w σ : ℕ) : ℕ :=
  a + (a + 3 * b) * w + (a + 1) * w + 5 * b + 40 * σ + 50

/-- Exact encoding length of `AlmostEmbedding.encode`. -/
theorem almostEmbedding_encode_length (E : AlmostEmbedding) :
    E.encode.length =
      (1 + E.apex.length) + (1 + 5 * E.map.F) + 1 +
      ((E.vortices.map Vortex.encode).map List.length).sum := by
  unfold AlmostEmbedding.encode encList BaseMap.encode NodeMap.encode Map.encode
  simp only [List.length_append, List.length_cons, List.length_ofFn, List.length_flatMap,
    List.map_map, Function.comp_def]
  wr_omega

/-- Exact encoding length of `Vortex.encode`. -/
theorem vortex_encode_length_51 (W : Vortex) :
    W.encode.length =
      5 + W.sites.length + W.verts.length + 2 * W.edges.length +
      W.bags.length + (W.bags.map List.length).sum := by
  unfold Vortex.encode encList encPairs encLists
  have hp : (W.edges.flatMap fun e => [e.1, e.2]).length = 2 * W.edges.length := by
    induction W.edges with
    | nil => simp
    | cons e es ih => simp [ih]; wr_omega
  have hl : (W.bags.flatMap encList).length = W.bags.length + (W.bags.map List.length).sum := by
    induction W.bags with
    | nil => simp
    | cons b bs ih => simp [encList, ih]; wr_omega
  simp only [List.length_append, List.length_cons, List.length_nil, hp, hl]
  wr_omega

private lemma deleteSet_torso_addClique_le' {J : Graph} {A K₀ D X : Finset ℕ}
    {L : SimpleGraph ℕ} (hXD : X ⊆ D) (hsub : deleteSet (J.torso K₀) A ≤ L) :
    deleteSet (addClique (J.torso (K₀ ∪ D)) X) (A ∪ D) ≤ L := by
  intro u v huv
  rcases huv with ⟨huZ, hvZ, hne, htorso | ⟨huX, _⟩⟩
  · have huA : u ∉ A := fun h => huZ (Finset.mem_union_left D h)
    have hvA : v ∉ A := fun h => hvZ (Finset.mem_union_left D h)
    have huD : u ∉ D := fun h => huZ (Finset.mem_union_right A h)
    have hvD : v ∉ D := fun h => hvZ (Finset.mem_union_right A h)
    rw [Graph.torso_adj_iff] at htorso
    rcases htorso with ⟨_, huP, hvP, hJuv | ⟨w, hwP, huN, hvN⟩⟩
    · have huK₀ : u ∈ K₀ := (Finset.mem_union.mp huP).resolve_right huD
      have hvK₀ : v ∈ K₀ := (Finset.mem_union.mp hvP).resolve_right hvD
      exact hsub ⟨huA, hvA, Graph.torso_adj_iff.mpr ⟨hne, huK₀, hvK₀, Or.inl hJuv⟩⟩
    · have huK₀ : u ∈ K₀ := (Finset.mem_union.mp huP).resolve_right huD
      have hvK₀ : v ∈ K₀ := (Finset.mem_union.mp hvP).resolve_right hvD
      have hw₀ : w < J.n ∧ w ∉ K₀ := ⟨hwP.1, fun h => hwP.2 (Finset.mem_union_left D h)⟩
      have hcomp_sub : J.compOff (K₀ ∪ D) w hwP ⊆ J.compOff K₀ w hw₀ := by
        intro w' hw'
        obtain ⟨hw'P, ⟨p⟩⟩ := Graph.mem_compOff_iff.mp hw'
        have hw'₀ : w' < J.n ∧ w' ∉ K₀ := ⟨hw'P.1, fun h => hw'P.2 (Finset.mem_union_left D h)⟩
        refine Graph.mem_compOff_iff.mpr ⟨hw'₀, ?_⟩
        have hlift : ∀ {a b : {x : ℕ // x < J.n ∧ x ∉ K₀ ∪ D}},
            (J.adj.induce {x : ℕ | x < J.n ∧ x ∉ K₀ ∪ D}).Walk a b →
            (J.adj.induce {x : ℕ | x < J.n ∧ x ∉ K₀}).Reachable
              ⟨a.1, a.2.1, fun h => a.2.2 (Finset.mem_union_left D h)⟩
              ⟨b.1, b.2.1, fun h => b.2.2 (Finset.mem_union_left D h)⟩ := by
          intro a b q
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a b c hab _ ih =>
            have hstep : (J.adj.induce {x : ℕ | x < J.n ∧ x ∉ K₀}).Adj
                ⟨a.1, a.2.1, fun h => a.2.2 (Finset.mem_union_left D h)⟩
                ⟨b.1, b.2.1, fun h => b.2.2 (Finset.mem_union_left D h)⟩ := hab
            exact hstep.reachable.trans ih
        exact hlift p
      have huN₀ : u ∈ J.compOffNbr K₀ w hw₀ := by
        obtain ⟨_, w₁, hw₁, hadj⟩ := Graph.mem_compOffNbr_iff.mp huN
        exact Graph.mem_compOffNbr_iff.mpr ⟨huK₀, w₁, hcomp_sub hw₁, hadj⟩
      have hvN₀ : v ∈ J.compOffNbr K₀ w hw₀ := by
        obtain ⟨_, w₂, hw₂, hadj⟩ := Graph.mem_compOffNbr_iff.mp hvN
        exact Graph.mem_compOffNbr_iff.mpr ⟨hvK₀, w₂, hcomp_sub hw₂, hadj⟩
      exact hsub ⟨huA, hvA, Graph.torso_adj_iff.mpr ⟨hne, huK₀, hvK₀, Or.inr ⟨w, hw₀, huN₀, hvN₀⟩⟩⟩
  · exact (huZ (Finset.mem_union_right A (hXD huX))).elim

private lemma vortex_verts_card_le' {W : Vortex} {w : ℕ}
    (hpd : W.IsPathDecomposition) (hbag : ∀ b ∈ W.bags, b.toFinset.card ≤ w) :
    W.verts.toFinset.card ≤ W.sites.length * w := by
  have hsub : W.verts.toFinset ⊆
      (Finset.range W.bags.length).biUnion fun j => (W.bags.getD j []).toFinset := by
    intro v hv
    obtain ⟨b, hb, hvb⟩ := hpd.2.2.2.1 v (List.mem_toFinset.mp hv)
    rcases List.mem_iff_getElem.mp hb with ⟨j, hj, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, ?_⟩
    rw [List.getD_eq_getElem _ _ hj, List.mem_toFinset]; exact hvb
  calc W.verts.toFinset.card
      ≤ ((Finset.range W.bags.length).biUnion fun j => (W.bags.getD j []).toFinset).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range W.bags.length, (W.bags.getD j []).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range W.bags.length, w := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        rw [List.getD_eq_getElem _ _ hj']
        exact hbag _ (List.getElem_mem hj')
    _ = W.sites.length * w := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, hpd.1]

set_option maxHeartbeats 1200000 in
/-- **Main correctness and linear-size theorem for the Word-RAM algorithm of Lemma 7.1.** -/
theorem lemma71Algo_correct {J : Graph} {A K₀ D X : Finset ℕ} {b w σ : ℕ}
    {L : SimpleGraph ℕ} {E₀ : AlmostEmbedding} {markZ : List ℕ}
    {edges : List (ℕ × ℕ)} {A' : List ℕ} {M' : BaseMap} {vFaces' : List ℕ}
    {vortices' : List Vortex}
    (hAK₀ : A ⊆ K₀) (hK₀V : K₀ ⊆ Finset.range J.n) (hDV : D ⊆ Finset.range J.n)
    (hsub : deleteSet (J.torso K₀) A ≤ L)
    (hAE : E₀.IsAlmostEmbedding L (K₀ \ A))
    (hapex : E₀.apex = [])
    (hvort : E₀.vortices.length ≤ b) (hb_le_σ : b ≤ σ)
    (hgenus : 2 - E₀.map.eulerChar ≤ (σ : ℤ))
    (hbag : ∀ W ∈ E₀.vortices, ∀ bag ∈ W.bags, bag.toFinset.card ≤ w)
    (hXD : X ⊆ D)
    (_hZlen : markZ.length = J.n)
    (hZiff : ∀ u < J.n, markZ.getD u 0 ≠ 0 ↔ u ∈ A ∪ D)
    (hedges : ∀ u v, (addClique (J.torso (K₀ ∪ D)) X).Adj u v ↔ ∃ e ∈ edges, Joins e u v)
    (hA'_nd : A'.Nodup)
    (hA'_fin : A'.toFinset =
      (A ∪ D) ∪ (Finset.univ.filter fun i : Fin E₀.vortices.length =>
        (survIdxL E₀.vortices[i] markZ).length < 4).biUnion fun i => E₀.vortices[i].verts.toFinset)
    -- Surviving vortex indices in order
    (hsurv_len : vortices'.length =
      ((List.finRange E₀.vortices.length).filter fun i =>
        decide (4 ≤ (survIdxL E₀.vortices[i] markZ).length)).length)
    (hvFaces_len : vFaces'.length = vortices'.length)
    -- Map compression relation on `baseMapRestrict E₀.map A'.toFinset F`
    (hM'_comp :
      let F := addClique (J.torso (K₀ ∪ D)) X
      let survFin := (List.finRange E₀.vortices.length).filter fun i =>
        decide (4 ≤ (survIdxL E₀.vortices[i] markZ).length)
      ∃ (faces0 : Fin survFin.length → Fin E₀.map.F) (vf0 : List ℕ),
        (∀ k : Fin survFin.length, (faces0 k).1 = E₀.vortices[survFin[k]].face) ∧
        MapCompressed
          ⟨baseMapRestrict E₀.map A'.toFinset F, survFin.length, faces0,
            fun k => E₀.vortices[survFin[k]].sites.filter (fun v => decide (markZ.getD v 0 = 0)),
            vf0⟩ M' vFaces')
    -- Each surviving vortex matches `SurvivingVortexSpec`
    (hsurv_spec :
      let F := addClique (J.torso (K₀ ∪ D)) X
      let survFin := (List.finRange E₀.vortices.length).filter fun i =>
        decide (4 ≤ (survIdxL E₀.vortices[i] markZ).length)
      ∀ k : Fin survFin.length,
        SurvivingVortexSpec E₀.vortices[survFin[k]] markZ (A ∪ D) F (vFaces'.getD k.1 0)
          (vortices'[k.1]'(hsurv_len.symm ▸ k.2)))
    -- Total edges across all surviving vortices ≤ `edges.length`
    (hsum_edges : (vortices'.map fun W => W.edges.length).sum ≤ edges.length) :
    let P := K₀ ∪ D
    let F := addClique (J.torso P) X
    let a := (A ∪ D).card
    let E' : AlmostEmbedding := ⟨A', M', vortices'⟩
    E'.IsAlmostEmbedding F P ∧
    E'.map.eulerChar = E₀.map.eulerChar ∧
    (E'.map.IsOrientable ↔ E₀.map.IsOrientable) ∧
    E'.apex.toFinset.card ≤ a + (a + 3 * b) * w ∧
    E'.vortices.length ≤ b ∧
    (∀ W ∈ E'.vortices, ∀ bag ∈ W.bags, bag.toFinset.card ≤ (a + 1) * w) ∧
    E'.encode.length ≤ lemma71LinFactor a b w σ * (P.card + edges.length + 1) := by
  dsimp only
  wr_set P : Finset ℕ := K₀ ∪ D
  wr_set Z : Finset ℕ := A ∪ D
  wr_set a : ℕ := Z.card
  wr_set F : SimpleGraph ℕ := addClique (J.torso P) X
  wr_set survFin : List (Fin E₀.vortices.length) :=
    (List.finRange E₀.vortices.length).filter fun i => decide (4 ≤ (survIdxL E₀.vortices[i] markZ).length)
  wr_set discSet : Finset (Fin E₀.vortices.length) :=
    Finset.univ.filter fun i => (survIdxL E₀.vortices[i] markZ).length < 4
  wr_set E' : AlmostEmbedding := ⟨A', M', vortices'⟩
  rcases hAE with ⟨hM₀_valid, _, hM₀_node, hM₀_adj, hV_props, hcov, hedge_cov, hV_disj,
    hV_sites, hV_pd, hV_app, hV_faces⟩
  obtain ⟨faces0, vf0, hfaces0_eq, hcomp⟩ := hM'_comp
  have hcomp_copy := hcomp
  obtain ⟨hM'_val, _, hM'_chi, hM'_ori, hM'_node, hM'_adj, _, _, faces', hfaces'_val,
    hfaces'_app, hfaces'_disj, _⟩ := hcomp
  have hPV : P ⊆ Finset.range J.n := Finset.union_subset hK₀V hDV
  have hFZ_le_L : deleteSet F Z ≤ L := deleteSet_torso_addClique_le' hXD hsub
  have hZiff_V : ∀ W ∈ E₀.vortices, ∀ v ∈ W.verts, markZ.getD v 0 ≠ 0 ↔ v ∈ Z := fun W hW v hv => by
    have hvK : v ∈ K₀ \ A := ((hV_props W hW).1 v hv).1
    exact hZiff v (Finset.mem_range.mp (hK₀V (Finset.mem_sdiff.mp hvK).1))
  have hZiff_S : ∀ W ∈ E₀.vortices, ∀ v ∈ W.sites, markZ.getD v 0 ≠ 0 ↔ v ∈ Z := fun W hW v hv =>
    hZiff_V W hW v (((hV_sites W hW).2 v).mp hv).2
  have hsurv_not_disc : ∀ i : Fin E₀.vortices.length, 4 ≤ (survIdxL E₀.vortices[i] markZ).length →
      ∀ v ∈ E₀.vortices[i].verts, v ∉ Z → v ∉ A'.toFinset := by
    intro i hi v hvW hvZ hvA'
    rw [hA'_fin] at hvA'
    rcases Finset.mem_union.mp hvA' with hvZ' | hvDisc
    · exact hvZ hvZ'
    · rcases Finset.mem_biUnion.mp hvDisc with ⟨j, hj, hvj⟩
      have hjlt : (survIdxL E₀.vortices[j] markZ).length < 4 := (Finset.mem_filter.mp hj).2
      have hij : i ≠ j := fun heq => by subst heq; wr_omega
      exact hV_disj i j hij v hvW (List.mem_toFinset.mp hvj)
  have hsurv_mem_A'_iff : ∀ i : Fin E₀.vortices.length, 4 ≤ (survIdxL E₀.vortices[i] markZ).length →
      ∀ v ∈ E₀.vortices[i].verts, v ∉ A'.toFinset ↔ v ∉ Z := fun i hi v hvW =>
    ⟨fun h hvZ => h (hA'_fin ▸ Finset.mem_union_left _ hvZ), hsurv_not_disc i hi v hvW⟩
  -- 1. Bound `A'.toFinset.card ≤ a + (a + 3 * b) * w`
  have hA'_card : A'.toFinset.card ≤ a + (a + 3 * b) * w := by
    rw [hA'_fin]
    have hvac_sum : ∑ i ∈ discSet, (E₀.vortices[i].sites.toFinset ∩ Z).card ≤ a := by
      have hpw_disj : Set.PairwiseDisjoint (discSet : Set (Fin E₀.vortices.length))
          fun i => E₀.vortices[i].sites.toFinset ∩ Z := by
        intro i _ j _ hij
        rw [Function.onFun, Finset.disjoint_left]
        intro v hv1 hv2
        have h1 : v ∈ E₀.vortices[i].verts :=
          ((hV_sites _ (List.getElem_mem i.2)).2 v).mp (List.mem_toFinset.mp (Finset.mem_inter.mp hv1).1) |>.2
        have h2 : v ∈ E₀.vortices[j].verts :=
          ((hV_sites _ (List.getElem_mem j.2)).2 v).mp (List.mem_toFinset.mp (Finset.mem_inter.mp hv2).1) |>.2
        exact hV_disj i j hij v h1 h2
      rw [← Finset.card_biUnion hpw_disj]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
    have hpos_sum : ∑ i ∈ discSet, E₀.vortices[i].sites.length ≤ a + 3 * b := by
      have hterm : ∀ i ∈ discSet,
          E₀.vortices[i].sites.length ≤ 3 + (E₀.vortices[i].sites.toFinset ∩ Z).card := by
        intro i hi
        have hlt4 : (survIdxL E₀.vortices[i] markZ).length ≤ 3 := by
          have := (Finset.mem_filter.mp hi).2; wr_omega
        have hnd : E₀.vortices[i].sites.Nodup := (hV_sites _ (List.getElem_mem i.2)).1
        have hsurv_eq : (survIdxL E₀.vortices[i] markZ).length = (E₀.vortices[i].sites.toFinset \ Z).card := by
          have hm := survIdxL_map_eq_filter E₀.vortices[i] markZ
          have h1 : (survIdxL E₀.vortices[i] markZ).length =
              (E₀.vortices[i].sites.filter fun v => decide (markZ.getD v 0 = 0)).length := by
            rw [← hm, List.length_map]
          have hnd_f : (E₀.vortices[i].sites.filter fun v => decide (markZ.getD v 0 = 0)).Nodup :=
            hnd.filter _
          rw [h1, ← List.toFinset_card_of_nodup hnd_f]
          congr 1; ext v
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_sdiff]
          constructor
          · rintro ⟨hv, hz⟩
            exact ⟨hv, fun hvZ => (hZiff_S _ (List.getElem_mem i.2) v hv).mpr hvZ hz⟩
          · rintro ⟨hv, hnotZ⟩
            exact ⟨hv, not_not.mp fun hne => hnotZ ((hZiff_S _ (List.getElem_mem i.2) v hv).mp hne)⟩
        have htot : E₀.vortices[i].sites.length =
            (E₀.vortices[i].sites.toFinset \ Z).card + (E₀.vortices[i].sites.toFinset ∩ Z).card := by
          rw [← List.toFinset_card_of_nodup hnd, Finset.card_sdiff_add_card_inter]
        wr_omega
      have hdisc_card : discSet.card ≤ b :=
        le_trans (Finset.card_le_univ discSet) (by simpa using hvort)
      calc ∑ i ∈ discSet, E₀.vortices[i].sites.length
          ≤ ∑ i ∈ discSet, (3 + (E₀.vortices[i].sites.toFinset ∩ Z).card) := Finset.sum_le_sum hterm
        _ = discSet.card * 3 + ∑ i ∈ discSet, (E₀.vortices[i].sites.toFinset ∩ Z).card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        _ ≤ b * 3 + a := Nat.add_le_add (Nat.mul_le_mul_right 3 hdisc_card) hvac_sum
        _ = a + 3 * b := by wr_omega
    have hdisc_verts : (discSet.biUnion fun i => E₀.vortices[i].verts.toFinset).card ≤ (a + 3 * b) * w := by
      calc (discSet.biUnion fun i => E₀.vortices[i].verts.toFinset).card
          ≤ ∑ i ∈ discSet, E₀.vortices[i].verts.toFinset.card := Finset.card_biUnion_le
        _ ≤ ∑ i ∈ discSet, E₀.vortices[i].sites.length * w :=
            Finset.sum_le_sum fun i _ =>
              vortex_verts_card_le' (hV_pd _ (List.getElem_mem i.2)) (hbag _ (List.getElem_mem i.2))
        _ = (∑ i ∈ discSet, E₀.vortices[i].sites.length) * w := (Finset.sum_mul _ _ _).symm
        _ ≤ (a + 3 * b) * w := Nat.mul_le_mul_right w hpos_sum
    exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left hdisc_verts a)
  -- 2. Vortex count bound
  have hE'_vort_le : vortices'.length ≤ b := by
    calc vortices'.length = survFin.length := hsurv_len
      _ ≤ (List.finRange E₀.vortices.length).length := List.length_filter_le _ _
      _ = E₀.vortices.length := List.length_finRange
      _ ≤ b := hvort
  -- 3. Bag order bound
  have hE'_bag : ∀ W ∈ vortices', ∀ bag ∈ W.bags, bag.toFinset.card ≤ (a + 1) * w := by
    intro W hW bag hbagW
    rcases List.mem_iff_getElem.mp hW with ⟨k, hk, rfl⟩
    have hks : k < survFin.length := by wr_omega
    have hsp := hsurv_spec ⟨k, hks⟩
    rcases List.mem_iff_getElem.mp hbagW with ⟨r, hr, rfl⟩
    have hr' : r < (survIdxL E₀.vortices[survFin[k]'hks] markZ).length := hsp.2.2.2.2.2.1 ▸ hr
    rw [(hsp.2.2.2.2.2.2.1 r hr).2]
    exact mergedBagL_card_le (hV_pd _ (List.getElem_mem _)) (hV_sites _ (List.getElem_mem _)).1
      (hZiff_S _ (List.getElem_mem _)) (hbag _ (List.getElem_mem _)) hr'
  -- 4. `E'.IsAlmostEmbedding F P`
  have hA'_sub_P : A'.toFinset ⊆ P := by
    rw [hA'_fin]
    refine Finset.union_subset (Finset.union_subset (hAK₀.trans Finset.subset_union_left) Finset.subset_union_right) ?_
    refine Finset.biUnion_subset.mpr fun i _ v hv => ?_
    have hvK := ((hV_props _ (List.getElem_mem i.2)).1 v (List.mem_toFinset.mp hv)).1
    exact Finset.mem_union_left D (Finset.mem_sdiff.mp hvK).1
  have hM'_node_sub : ∀ v, M'.IsNode v → v ∈ P ∧ v ∉ A'.toFinset := by
    intro v hv
    rw [hM'_node v, baseMapRestrict_isNode_iff] at hv
    exact ⟨Finset.mem_union_left D (Finset.mem_sdiff.mp (hM₀_node v hv.1).1).1, hv.2⟩
  have hM'_adj_F : ∀ u v, M'.BaseAdj u v → F.Adj u v := by
    intro u v huv
    rw [hM'_adj u v, baseMapRestrict_baseAdj_iff] at huv
    exact huv.2.2.2
  have hsurvFin_ge4 : ∀ k : Fin survFin.length, 4 ≤ (survIdxL E₀.vortices[survFin[k]] markZ).length := by
    intro k
    have hmem : survFin[k] ∈ survFin := List.getElem_mem k.2
    exact decide_eq_true_eq.mp (List.mem_filter.mp hmem).2
  have hsurvFin_inj : ∀ k₁ k₂ : Fin survFin.length, survFin[k₁] = survFin[k₂] → k₁ = k₂ := by
    intro k₁ k₂ heq
    have hnd : survFin.Nodup := (List.nodup_finRange E₀.vortices.length).filter _
    exact (List.nodup_iff_injective_getElem.mp hnd) heq
  have hE'_ae : E'.IsAlmostEmbedding F P := by
    dsimp only [E', AlmostEmbedding.IsAlmostEmbedding]
    refine ⟨hM'_val, fun v hv => hA'_sub_P (List.mem_toFinset.mpr hv),
      fun v hv => let ⟨hp, ha⟩ := hM'_node_sub v hv; ⟨hp, fun h => ha (List.mem_toFinset.mpr h)⟩,
      hM'_adj_F, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Every vortex vertex ∈ P \ A', every vortex edge in F
      intro W hW
      rcases List.mem_iff_getElem.mp hW with ⟨k, hk, rfl⟩
      have hks : k < survFin.length := hsurv_len ▸ hk
      have hsp := hsurv_spec ⟨k, hks⟩
      wr_set i := survFin[k]'hks
      have hiW : E₀.vortices[i] ∈ E₀.vortices := List.getElem_mem i.2
      refine ⟨fun v hv => ?_, fun e he => ?_⟩
      · have hvf : v ∈ E₀.vortices[i].verts.toFinset \ Z := hsp.2.2.1 ▸ List.mem_toFinset.mpr hv
        rcases Finset.mem_sdiff.mp hvf with ⟨hvW, hvZ⟩
        have hvK := ((hV_props _ hiW).1 v (List.mem_toFinset.mp hvW)).1
        exact ⟨Finset.mem_union_left D (Finset.mem_sdiff.mp hvK).1,
          fun h => hsurv_not_disc i (hsurvFin_ge4 ⟨k, hks⟩) v (List.mem_toFinset.mp hvW) hvZ (List.mem_toFinset.mpr h)⟩
      · obtain ⟨heW, h1Z, h2Z, hFadj⟩ := hsp.2.2.2.1 e he
        exact ⟨List.mem_toFinset.mp (hsp.2.2.1.symm ▸ Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr ((hV_props _ hiW).2 e heW).1, h1Z⟩),
               List.mem_toFinset.mp (hsp.2.2.1.symm ▸ Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr ((hV_props _ hiW).2 e heW).2.1, h2Z⟩),
               hFadj⟩
    · -- Vertex coverage of `P \ A'`
      intro v hvP hvA'
      have hvA'_fin : v ∉ A'.toFinset := fun h => hvA' (List.mem_toFinset.mp h)
      have hvZ : v ∉ Z := fun h => hvA'_fin (hA'_fin ▸ Finset.mem_union_left _ h)
      have hvA : v ∉ A := fun h => hvZ (Finset.mem_union_left D h)
      have hvD : v ∉ D := fun h => hvZ (Finset.mem_union_right A h)
      have hvK₀ : v ∈ K₀ \ A := Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hvP).resolve_right hvD, hvA⟩
      rcases hcov v hvK₀ (by simp [hapex]) with hnode0 | ⟨W, hW, hvW⟩
      · left; rw [hM'_node v, baseMapRestrict_isNode_iff]; exact ⟨hnode0, hvA'_fin⟩
      · right
        rcases List.mem_iff_getElem.mp hW with ⟨i, hi, rfl⟩
        have hisurv : 4 ≤ (survIdxL E₀.vortices[i] markZ).length := by
          by_contra hlt4
          have hlt4' : (survIdxL E₀.vortices[(⟨i, hi⟩ : Fin E₀.vortices.length)] markZ).length < 4 := by
            dsimp only [Fin.getElem_fin]; wr_omega
          have hmem_disc : (⟨i, hi⟩ : Fin E₀.vortices.length) ∈ discSet :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt4'⟩
          exact hvA'_fin (hA'_fin ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨⟨i, hi⟩, hmem_disc, List.mem_toFinset.mpr hvW⟩))
        have hmem_sf : (⟨i, hi⟩ : Fin E₀.vortices.length) ∈ survFin :=
          List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hisurv⟩
        rcases List.mem_iff_getElem.mp hmem_sf with ⟨k, hk, hkeq⟩
        have hsp := hsurv_spec ⟨k, hk⟩
        dsimp only at hsp
        have hkv : k < vortices'.length := hsurv_len.symm ▸ hk
        refine ⟨vortices'[k]'hkv, List.getElem_mem hkv, ?_⟩
        rw [← List.mem_toFinset, hsp.2.2.1, Finset.mem_sdiff, List.mem_toFinset]
        refine ⟨?_, hvZ⟩
        exact (congrArg (fun j : Fin E₀.vortices.length => v ∈ E₀.vortices[j].verts) hkeq).mpr hvW
    · -- Edge coverage of `F - A'`
      intro u v huv huA' hvA'
      have huA'_fin : u ∉ A'.toFinset := fun h => huA' (List.mem_toFinset.mp h)
      have hvA'_fin : v ∉ A'.toFinset := fun h => hvA' (List.mem_toFinset.mp h)
      have huZ : u ∉ Z := fun h => huA'_fin (hA'_fin ▸ Finset.mem_union_left _ h)
      have hvZ : v ∉ Z := fun h => hvA'_fin (hA'_fin ▸ Finset.mem_union_left _ h)
      have hLuv : L.Adj u v := hFZ_le_L ⟨huZ, hvZ, huv⟩
      rcases hedge_cov u v hLuv (by simp [hapex]) (by simp [hapex]) with hadj0 | ⟨W, hW, e, heW, hJ⟩
      · left; rw [hM'_adj u v, baseMapRestrict_baseAdj_iff]; exact ⟨hadj0, huA'_fin, hvA'_fin, huv⟩
      · right
        rcases List.mem_iff_getElem.mp hW with ⟨i, hi, rfl⟩
        have huW : u ∈ E₀.vortices[i].verts := by
          have := (hV_props _ (List.getElem_mem hi)).2 e heW
          rcases hJ with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact this.1
          · exact this.2.1
        have hisurv : 4 ≤ (survIdxL E₀.vortices[i] markZ).length := by
          by_contra hlt4
          have hlt4' : (survIdxL E₀.vortices[(⟨i, hi⟩ : Fin E₀.vortices.length)] markZ).length < 4 := by
            dsimp only [Fin.getElem_fin]; wr_omega
          have hmem_disc : (⟨i, hi⟩ : Fin E₀.vortices.length) ∈ discSet :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt4'⟩
          exact huA'_fin (hA'_fin ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨⟨i, hi⟩, hmem_disc, List.mem_toFinset.mpr huW⟩))
        have hmem_sf : (⟨i, hi⟩ : Fin E₀.vortices.length) ∈ survFin :=
          List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hisurv⟩
        rcases List.mem_iff_getElem.mp hmem_sf with ⟨k, hk, hkeq⟩
        have hsp := hsurv_spec ⟨k, hk⟩
        dsimp only at hsp
        have he_cond : e.1 ∉ Z ∧ e.2 ∉ Z ∧ F.Adj e.1 e.2 := by
          rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨huZ, hvZ, huv⟩
          · exact ⟨hvZ, huZ, huv.symm⟩
        have heW' : e ∈ E₀.vortices[survFin[k]'hk].edges :=
          (congrArg (fun j : Fin E₀.vortices.length => e ∈ E₀.vortices[j].edges) hkeq).mpr heW
        obtain ⟨e', he', hJ'⟩ := hsp.2.2.2.2.1 u v
          ⟨e, heW', he_cond.1, he_cond.2.1, he_cond.2.2, hJ⟩
        have hkv : k < vortices'.length := hsurv_len.symm ▸ hk
        exact ⟨vortices'[k]'hkv, List.getElem_mem hkv, e', he', hJ'⟩
    · -- Pairwise vertex-disjoint vortices
      intro k₁ k₂ hne v hv1 hv2
      have hk1 : k₁.1 < survFin.length := hsurv_len ▸ k₁.2
      have hk2 : k₂.1 < survFin.length := hsurv_len ▸ k₂.2
      have hsp1 := hsurv_spec ⟨k₁.1, hk1⟩; dsimp only at hsp1
      have hsp2 := hsurv_spec ⟨k₂.1, hk2⟩; dsimp only at hsp2
      have h1 : v ∈ E₀.vortices[survFin[k₁.1]'hk1].verts :=
        List.mem_toFinset.mp (Finset.mem_sdiff.mp (hsp1.2.2.1 ▸ List.mem_toFinset.mpr hv1)).1
      have h2 : v ∈ E₀.vortices[survFin[k₂.1]'hk2].verts :=
        List.mem_toFinset.mp (Finset.mem_sdiff.mp (hsp2.2.2.1 ▸ List.mem_toFinset.mpr hv2)).1
      have hi_ne : survFin[k₁.1]'hk1 ≠ survFin[k₂.1]'hk2 := fun heq => by
        have hval : k₁.1 = k₂.1 :=
          congrArg (fun x : Fin survFin.length => x.1) (hsurvFin_inj ⟨k₁.1, hk1⟩ ⟨k₂.1, hk2⟩ heq)
        exact hne (Fin.ext hval)
      exact hV_disj _ _ hi_ne v h1 h2
    · -- Society vertices `Nodup` and `v ∈ W'.sites ↔ M'.IsNode v ∧ v ∈ W'.verts`
      intro W hW
      rcases List.mem_iff_getElem.mp hW with ⟨k, hk, rfl⟩
      have hks : k < survFin.length := hsurv_len ▸ hk
      have hsp := hsurv_spec ⟨k, hks⟩; dsimp only at hsp
      wr_set i := survFin[k]'hks
      have hiW : E₀.vortices[i] ∈ E₀.vortices := List.getElem_mem i.2
      refine ⟨hsp.1 ▸ (hV_sites _ hiW).1.filter _, fun v => ?_⟩
      rw [hsp.1, List.mem_filter, decide_eq_true_eq, hM'_node v, baseMapRestrict_isNode_iff]
      constructor
      · rintro ⟨hvs, hvz0⟩
        have hvZ : v ∉ Z := fun h => (hZiff_S _ hiW v hvs).mpr h hvz0
        obtain ⟨hn0, hvv⟩ := ((hV_sites _ hiW).2 v).mp hvs
        refine ⟨⟨hn0, hsurv_not_disc i (hsurvFin_ge4 ⟨k, hks⟩) v hvv hvZ⟩, ?_⟩
        rw [← List.mem_toFinset, hsp.2.2.1, Finset.mem_sdiff, List.mem_toFinset]
        exact ⟨hvv, hvZ⟩
      · rintro ⟨⟨hn0, _⟩, hvv'⟩
        rw [← List.mem_toFinset, hsp.2.2.1, Finset.mem_sdiff, List.mem_toFinset] at hvv'
        have hvs := ((hV_sites _ hiW).2 v).mpr ⟨hn0, hvv'.1⟩
        exact ⟨hvs, not_not.mp fun hne => hvv'.2 ((hZiff_S _ hiW v hvs).mp hne)⟩
    · -- Path decomposition of each surviving vortex
      intro W hW
      rcases List.mem_iff_getElem.mp hW with ⟨k, hk, rfl⟩
      have hks : k < survFin.length := hsurv_len ▸ hk
      wr_set i := survFin[k]'hks
      wr_set W0 := E₀.vortices[i]
      have hsp := hsurv_spec ⟨k, hks⟩
      change (vortices'[k]'hk).sites = W0.sites.filter (fun v => decide (markZ.getD v 0 = 0)) ∧
        (vortices'[k]'hk).verts.Nodup ∧
        (vortices'[k]'hk).verts.toFinset = W0.verts.toFinset \ Z ∧
        (∀ e ∈ (vortices'[k]'hk).edges, e ∈ W0.edges ∧ e.1 ∉ Z ∧ e.2 ∉ Z ∧ F.Adj e.1 e.2) ∧
        (∀ u v, (∃ e ∈ W0.edges, e.1 ∉ Z ∧ e.2 ∉ Z ∧ F.Adj e.1 e.2 ∧ Joins e u v) →
          ∃ e' ∈ (vortices'[k]'hk).edges, Joins e' u v) ∧
        (vortices'[k]'hk).bags.length = (survIdxL W0 markZ).length ∧
        (∀ r (hr : r < (vortices'[k]'hk).bags.length),
          ((vortices'[k]'hk).bags[r]'hr).Nodup ∧
          ((vortices'[k]'hk).bags[r]'hr).toFinset = mergedBagL W0 markZ Z r) ∧
        (vortices'[k]'hk).face = vFaces'.getD k 0 at hsp
      have hiW : W0 ∈ E₀.vortices := List.getElem_mem i.2
      have hpd0 := hV_pd W0 hiW
      have hge4 : 4 ≤ (survIdxL W0 markZ).length := hsurvFin_ge4 ⟨k, hks⟩
      have hge4' : 0 < (survIdxL W0 markZ).length := by wr_omega
      have hslen : (vortices'[k]'hk).sites.length = (survIdxL W0 markZ).length := by
        rw [hsp.1, ← survIdxL_map_eq_filter W0 markZ, List.length_map]
      have hblen : (vortices'[k]'hk).bags.length = (vortices'[k]'hk).sites.length := by
        rw [hsp.2.2.2.2.2.1, hslen]
      have hbag_fin : ∀ r (hr : r < (survIdxL W0 markZ).length),
          ((vortices'[k]'hk).bags.getD r []).toFinset = mergedBagL W0 markZ Z r := fun r hr => by
        have hr' : r < (vortices'[k]'hk).bags.length := by rw [hsp.2.2.2.2.2.1]; exact hr
        rw [List.getD_eq_getElem _ _ hr']
        exact (hsp.2.2.2.2.2.2.1 r hr').2
      refine ⟨hblen, ?_, ?_, ?_, ?_, ?_⟩
      · intro r
        have hrs : r.1 < (survIdxL W0 markZ).length := by wr_omega
        rw [← List.mem_toFinset, hbag_fin r.1 hrs]
        have hsite_eq : (vortices'[k]'hk).sites[r] = W0.sites.getD ((survIdxL W0 markZ)[r.1]'hrs) 0 := by
          have hm := survIdxL_map_eq_filter W0 markZ
          have h1 : (vortices'[k]'hk).sites = (survIdxL W0 markZ).map (fun j => W0.sites.getD j 0) :=
            hsp.1.trans hm.symm
          simp only [Fin.getElem_fin, h1, List.getElem_map]
        rw [hsite_eq]
        have hlt := survIdxL_lt W0 markZ hrs
        have hzero : markZ.getD (W0.sites.getD ((survIdxL W0 markZ)[r.1]'hrs) 0) 0 = 0 :=
          decide_eq_true_eq.mp (List.mem_filter.mp (List.getElem_mem hrs)).2
        have hnotZ : W0.sites.getD ((survIdxL W0 markZ)[r.1]'hrs) 0 ∉ Z := fun hZ => by
          rw [List.getD_eq_getElem _ _ hlt] at hZ hzero
          exact (hZiff_S W0 hiW _ (List.getElem_mem hlt)).mpr hZ hzero
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨(survIdxL W0 markZ)[r.1]'hrs,
          Finset.mem_Ico.mpr (blockLoL_le_surv_lt_blockHiL W0 markZ hrs), ?_⟩, hnotZ⟩
        rw [List.getD_eq_getElem _ _ hlt, List.mem_toFinset]
        exact hpd0.2.1 ⟨(survIdxL W0 markZ)[r.1]'hrs, hlt⟩
      · intro bag hbagW v hv
        rcases List.mem_iff_getElem.mp hbagW with ⟨r, hr, rfl⟩
        have hrs : r < (survIdxL W0 markZ).length := hsp.2.2.2.2.2.1 ▸ hr
        have hvf : v ∈ mergedBagL W0 markZ Z r := (hsp.2.2.2.2.2.2.1 r hr).2 ▸ List.mem_toFinset.mpr hv
        rcases Finset.mem_sdiff.mp hvf with ⟨hvU, hvZ⟩
        rcases Finset.mem_biUnion.mp hvU with ⟨j, hjIco, hvj⟩
        have hj_lt : j < W0.bags.length := by
          rw [hpd0.1]; exact lt_of_lt_of_le (Finset.mem_Ico.mp hjIco).2 (blockHiL_le_sites_length W0 markZ r)
        rw [List.mem_toFinset, List.getD_eq_getElem _ _ hj_lt] at hvj
        rw [← List.mem_toFinset, hsp.2.2.1]
        exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (hpd0.2.2.1 _ (List.getElem_mem hj_lt) v hvj), hvZ⟩
      · intro v hv
        rcases Finset.mem_sdiff.mp (hsp.2.2.1 ▸ List.mem_toFinset.mpr hv) with ⟨hvW0, hvZ⟩
        obtain ⟨b0, hb0, hvb0⟩ := hpd0.2.2.2.1 v (List.mem_toFinset.mp hvW0)
        rcases List.mem_iff_getElem.mp hb0 with ⟨j, hj, rfl⟩
        obtain ⟨r, hr, hlo, hhi⟩ := exists_blockL_of_lt W0 markZ hge4' (hpd0.1 ▸ hj)
        have hr' : r < (vortices'[k]'hk).bags.length := hsp.2.2.2.2.2.1.symm ▸ hr
        refine ⟨(vortices'[k]'hk).bags[r]'hr', List.getElem_mem hr', ?_⟩
        rw [← List.mem_toFinset, (hsp.2.2.2.2.2.2.1 r hr').2]
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_Ico.mpr ⟨hlo, hhi⟩, ?_⟩, hvZ⟩
        rw [List.getD_eq_getElem _ _ hj, List.mem_toFinset]; exact hvb0
      · intro e he
        obtain ⟨heW0, h1Z, h2Z, _⟩ := hsp.2.2.2.1 e he
        obtain ⟨b0, hb0, h1b, h2b⟩ := hpd0.2.2.2.2.1 e heW0
        rcases List.mem_iff_getElem.mp hb0 with ⟨j, hj, rfl⟩
        obtain ⟨r, hr, hlo, hhi⟩ := exists_blockL_of_lt W0 markZ hge4' (hpd0.1 ▸ hj)
        have hr' : r < (vortices'[k]'hk).bags.length := hsp.2.2.2.2.2.1.symm ▸ hr
        refine ⟨(vortices'[k]'hk).bags[r]'hr', List.getElem_mem hr', ?_, ?_⟩
        · rw [← List.mem_toFinset, (hsp.2.2.2.2.2.2.1 r hr').2]
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_Ico.mpr ⟨hlo, hhi⟩, ?_⟩, h1Z⟩
          rw [List.getD_eq_getElem _ _ hj, List.mem_toFinset]; exact h1b
        · rw [← List.mem_toFinset, (hsp.2.2.2.2.2.2.1 r hr').2]
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_Ico.mpr ⟨hlo, hhi⟩, ?_⟩, h2Z⟩
          rw [List.getD_eq_getElem _ _ hj, List.mem_toFinset]; exact h2b
      · intro v i₁ j₁ l₁ hij hjl hi₁ hl₁
        by_cases h1 : i₁ = j₁; · exact h1 ▸ hi₁
        by_cases h2 : j₁ = l₁; · exact h2.symm ▸ hl₁
        have hl_lt : l₁ < (vortices'[k]'hk).bags.length := by
          by_contra hge
          rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hge)] at hl₁
          exact List.not_mem_nil hl₁
        have hl_s : l₁ < (survIdxL W0 markZ).length := hsp.2.2.2.2.2.1 ▸ hl_lt
        have hi_s : i₁ < (survIdxL W0 markZ).length := by wr_omega
        have hj_s : j₁ < (survIdxL W0 markZ).length := by wr_omega
        rw [← List.mem_toFinset, hbag_fin i₁ hi_s] at hi₁
        rw [← List.mem_toFinset, hbag_fin l₁ hl_s] at hl₁
        rw [← List.mem_toFinset, hbag_fin j₁ hj_s]
        rcases Finset.mem_sdiff.mp hi₁ with ⟨hiU, hvZ⟩
        rcases Finset.mem_sdiff.mp hl₁ with ⟨hlU, _⟩
        rcases Finset.mem_biUnion.mp hiU with ⟨p₁, hp₁, hvp₁⟩
        rcases Finset.mem_biUnion.mp hlU with ⟨p₃, hp₃, hvp₃⟩
        rw [List.mem_toFinset] at hvp₁ hvp₃
        have hmid := blockLoL_le_surv_lt_blockHiL W0 markZ hj_s
        have hle1 := blockHiL_le_blockLoL_of_lt W0 markZ hi_s hj_s (by wr_omega)
        have hle2 := blockHiL_le_blockLoL_of_lt W0 markZ hj_s hl_s (by wr_omega)
        have hp₁_le : p₁ ≤ (survIdxL W0 markZ)[j₁]'hj_s := by have := (Finset.mem_Ico.mp hp₁).2; wr_omega
        have hp₃_ge : (survIdxL W0 markZ)[j₁]'hj_s ≤ p₃ := by have := (Finset.mem_Ico.mp hp₃).1; wr_omega
        have hvmid : v ∈ W0.bags.getD ((survIdxL W0 markZ)[j₁]'hj_s) [] :=
          hpd0.2.2.2.2.2 v p₁ ((survIdxL W0 markZ)[j₁]'hj_s) p₃ hp₁_le hp₃_ge hvp₁ hvp₃
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨(survIdxL W0 markZ)[j₁]'hj_s,
          Finset.mem_Ico.mpr hmid, List.mem_toFinset.mpr hvmid⟩, hvZ⟩
    · -- Face appearance `M'.AppearsAround`
      intro W hW
      rcases List.mem_iff_getElem.mp hW with ⟨k, hk, rfl⟩
      have hks : k < survFin.length := hsurv_len ▸ hk
      have hsp := hsurv_spec ⟨k, hks⟩; dsimp only at hsp
      refine ⟨by rw [hsp.2.2.2.2.2.2.2, ← hfaces'_val ⟨k, hks⟩]; exact (faces' ⟨k, hks⟩).2, ?_⟩
      have hfeq : (⟨(vortices'[k]'hk).face, by rw [hsp.2.2.2.2.2.2.2, ← hfaces'_val ⟨k, hks⟩]; exact (faces' ⟨k, hks⟩).2⟩ : Fin M'.F) =
          faces' ⟨k, hks⟩ := Fin.ext (hsp.2.2.2.2.2.2.2.trans (hfaces'_val ⟨k, hks⟩).symm)
      rw [hfeq, hsp.1]
      exact hfaces'_app ⟨k, hks⟩
    · -- Pairwise distinct vortex faces
      intro k₁ k₂ hne hf1 hf2
      have hk1 : k₁.1 < survFin.length := hsurv_len ▸ k₁.2
      have hk2 : k₂.1 < survFin.length := hsurv_len ▸ k₂.2
      have hsp1 := hsurv_spec ⟨k₁.1, hk1⟩; dsimp only at hsp1
      have hsp2 := hsurv_spec ⟨k₂.1, hk2⟩; dsimp only at hsp2
      have hf1_eq : (⟨(vortices'[k₁.1]'k₁.2).face, hf1⟩ : Fin M'.F) = faces' ⟨k₁.1, hk1⟩ :=
        Fin.ext (hsp1.2.2.2.2.2.2.2.trans (hfaces'_val ⟨k₁.1, hk1⟩).symm)
      have hf2_eq : (⟨(vortices'[k₂.1]'k₂.2).face, hf2⟩ : Fin M'.F) = faces' ⟨k₂.1, hk2⟩ :=
        Fin.ext (hsp2.2.2.2.2.2.2.2.trans (hfaces'_val ⟨k₂.1, hk2⟩).symm)
      simp only [Fin.getElem_fin]
      rw [hf1_eq, hf2_eq]
      exact hfaces'_disj ⟨k₁.1, hk1⟩ ⟨k₂.1, hk2⟩
        (fun h => hne (Fin.ext (congrArg (fun x : Fin survFin.length => x.1) h)))
  -- 5. Linear encoding-size bound!
  have hM'_F_le : M'.F ≤ 4 * (P.card + 2 * edges.length + 2 * σ + 1) := by
    have hnodes_res : ∀ v, (baseMapRestrict E₀.map A'.toFinset F).IsNode v → v ∈ P := fun v hv =>
      (hM'_node_sub v ((hM'_node v).mpr hv)).1
    have hreal_res : ∀ u v, (baseMapRestrict E₀.map A'.toFinset F).BaseAdj u v →
        ∃ e ∈ edges, Joins e u v := fun u v huv =>
      (hedges u v).mp (hM'_adj_F u v ((hM'_adj u v).mpr huv))
    have hsb : survFin.length ≤ σ := by wr_omega
    exact mapCompressed_F_le hcomp_copy hgenus hnodes_res hreal_res hsb
  -- Sum of `|W'.verts|` over `vortices'` ≤ `P.card` (pairwise disjoint subsets of `P`)
  have hsum_verts_le : (vortices'.map fun W => W.verts.length).sum ≤ P.card := by
    have hnd_v : ∀ k : Fin vortices'.length, (vortices'[k]).verts.Nodup := fun k =>
      (hsurv_spec ⟨k.1, by wr_omega⟩).2.1
    have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin vortices'.length)) : Set (Fin vortices'.length))
        fun k => (vortices'[k]).verts.toFinset := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv1 hv2
      exact hE'_ae.2.2.2.2.2.2.2.1 k₁ k₂ hne v (List.mem_toFinset.mp hv1) (List.mem_toFinset.mp hv2)
    have hsum_eq : (vortices'.map fun W => W.verts.length).sum =
        ∑ k : Fin vortices'.length, (vortices'[k]).verts.toFinset.card := by
      have h1 : (vortices'.map fun W => W.verts.length) =
          List.ofFn fun k : Fin vortices'.length => (vortices'[k]).verts.toFinset.card := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_ofFn]
        exact (List.toFinset_card_of_nodup (hnd_v ⟨i, by simpa using hi1⟩)).symm
      rw [h1, List.sum_ofFn]
    rw [hsum_eq, ← Finset.card_biUnion hpw]
    refine Finset.card_le_card (Finset.biUnion_subset.mpr fun k _ v hv => ?_)
    exact ((hE'_ae.2.2.2.2.1 _ (List.getElem_mem k.2)).1 v (List.mem_toFinset.mp hv)).1
  -- Sum of `W'.encode.length` over `vortices'`
  have hsum_vort_enc : (vortices'.map fun W => W.encode.length).sum ≤
      5 * b + (3 + (a + 1) * w) * P.card + 2 * edges.length := by
    have hcell : ∀ k : Fin vortices'.length,
        (vortices'[k]).encode.length ≤
          5 + (3 + (a + 1) * w) * (vortices'[k]).verts.length + 2 * (vortices'[k]).edges.length := by
      intro k
      wr_set Wk := vortices'[k]
      have hsp := hsurv_spec ⟨k.1, by wr_omega⟩; dsimp only at hsp
      have hs_nd := (hE'_ae.2.2.2.2.2.2.2.2.1 Wk (List.getElem_mem k.2)).1
      have hs_sub : Wk.sites.toFinset ⊆ Wk.verts.toFinset := fun v hv =>
        List.mem_toFinset.mpr (((hE'_ae.2.2.2.2.2.2.2.2.1 Wk (List.getElem_mem k.2)).2 v).mp
          (List.mem_toFinset.mp hv)).2
      have hWk_nd : Wk.verts.Nodup := hsp.2.1
      have hs_le_v : Wk.sites.length ≤ Wk.verts.length := by
        rw [← List.toFinset_card_of_nodup hs_nd, ← List.toFinset_card_of_nodup hWk_nd]
        exact Finset.card_le_card hs_sub
      have hbl_eq : Wk.bags.length = Wk.sites.length := (hE'_ae.2.2.2.2.2.2.2.2.2.1 Wk (List.getElem_mem k.2)).1
      have hbags_sum : (Wk.bags.map List.length).sum ≤ Wk.bags.length * ((a + 1) * w) := by
        have haux : ∀ i (hi : i < Wk.bags.length), (Wk.bags[i]'hi).length ≤ (a + 1) * w := fun i hi => by
          have hnd_b : (Wk.bags[i]'hi).Nodup := (hsp.2.2.2.2.2.2.1 i hi).1
          rw [← List.toFinset_card_of_nodup hnd_b]
          exact hE'_bag Wk (List.getElem_mem k.2) _ (List.getElem_mem hi)
        have hgen : ∀ l : List (List ℕ), (∀ x ∈ l, x.length ≤ (a + 1) * w) →
            (l.map List.length).sum ≤ l.length * ((a + 1) * w) := by
          intro l hl
          induction l with
          | nil => simp
          | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            rw [Nat.add_mul, one_mul]
            have h1 := hl x (List.mem_cons_self ..)
            have h2 := ih fun y hy => hl y (List.mem_cons_of_mem x hy); wr_omega
        exact hgen Wk.bags fun x hx => by
          rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩; exact haux i hi
      have hbags_le_v : (Wk.bags.map List.length).sum ≤ ((a + 1) * w) * Wk.verts.length := by
        calc (Wk.bags.map List.length).sum ≤ Wk.bags.length * ((a + 1) * w) := hbags_sum
          _ = ((a + 1) * w) * Wk.sites.length := by rw [hbl_eq, Nat.mul_comm]
          _ ≤ ((a + 1) * w) * Wk.verts.length := Nat.mul_le_mul_left _ hs_le_v
      rw [vortex_encode_length_51 Wk, hbl_eq]
      have hring : (3 + (a + 1) * w) * Wk.verts.length =
          3 * Wk.verts.length + ((a + 1) * w) * Wk.verts.length := by ring
      wr_omega
    have hsum_gen : ∀ (l : List Vortex),
        (∀ W ∈ l, W.encode.length ≤ 5 + (3 + (a + 1) * w) * W.verts.length + 2 * W.edges.length) →
        (l.map fun W => W.encode.length).sum ≤
          5 * l.length + (3 + (a + 1) * w) * (l.map fun W => W.verts.length).sum +
            2 * (l.map fun W => W.edges.length).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons W ws ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hl W (List.mem_cons_self ..)
        have h2 := ih fun W' hW' => hl W' (List.mem_cons_of_mem W hW')
        have hdist : (3 + (a + 1) * w) * (W.verts.length + (ws.map fun x => x.verts.length).sum) =
            (3 + (a + 1) * w) * W.verts.length +
            (3 + (a + 1) * w) * (ws.map fun x => x.verts.length).sum := Nat.mul_add ..
        wr_omega
    have htot := hsum_gen vortices' fun W hW => by
      rcases List.mem_iff_getElem.mp hW with ⟨k, hk, rfl⟩; exact hcell ⟨k, hk⟩
    have hv_mul := Nat.mul_le_mul_left (3 + (a + 1) * w) hsum_verts_le
    wr_omega
  refine ⟨hE'_ae, hM'_chi, hM'_ori, hA'_card, hE'_vort_le, hE'_bag, ?_⟩
  rw [almostEmbedding_encode_length E', List.map_map]
  simp only [E', Function.comp_def]
  have hA'_len : A'.length ≤ a + (a + 3 * b) * w := by
    rw [← List.toFinset_card_of_nodup hA'_nd]; exact hA'_card
  wr_set C := lemma71LinFactor a b w σ
  have hM5 : 5 * M'.F ≤ 20 * P.card + 40 * edges.length + 40 * σ + 20 := by wr_omega
  have h1 : (3 + (a + 1) * w) * P.card + 20 * P.card ≤ C * P.card := by
    have : 3 + (a + 1) * w + 20 ≤ C := by dsimp [C, lemma71LinFactor]; wr_omega
    calc (3 + (a + 1) * w) * P.card + 20 * P.card = (3 + (a + 1) * w + 20) * P.card := by ring
      _ ≤ C * P.card := Nat.mul_le_mul_right P.card this
  have h2 : 42 * edges.length ≤ C * edges.length :=
    Nat.mul_le_mul_right edges.length (by dsimp [C, lemma71LinFactor]; wr_omega)
  have h3 : A'.length + 5 * b + 40 * σ + 24 ≤ C * 1 := by dsimp [C, lemma71LinFactor]; wr_omega
  have h4 : C * P.card + C * edges.length + C * 1 = C * (P.card + edges.length + 1) := by ring
  wr_omega

end MinorDecomp
