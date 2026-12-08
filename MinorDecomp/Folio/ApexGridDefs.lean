module

public import MinorDecomp.Drivers.AlmostLinear
public import MinorDecomp.Drivers.Contracts
public import MinorDecomp.Folio.Basic
public import MinorDecomp.Grid.ApexGrid
public import MinorDecomp.Lean.Defs
public import MinorDecomp.Wram.Induced
public import MinorDecomp.Planar.Statement
public import MinorDecomp.Bridge.GM13Wall
public import MinorDecomp.Flpsz.Patch
public import MinorDecomp.Dyn.Interface
public import WordRAM.Module
public import WordRAM.Sep.Layouts
public import WordRAM.Sep.Spec
import Mathlib.Computability.Primrec.Basic
import Mathlib.Computability.Primrec.List
import MinorDecomp.Wram.FastArithHook

/-!
# The apex-or-folio step of Lemma 14.1: statement, parameters, and contract

This file defines the mathematical statement, induced-subgraph folio helpers, explicit computable
parameter tower, and Word-RAM module contract for the apex-or-folio step used in our formalization
of **Lemma 14.1** (Section 14) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in
Almost-Linear Time* (version of November 27, 2026): given `G`, `X ⊆ V(G)`, detail `d`, and
`p ≥ 2`, the algorithm returns either bounded-width bags on an induced subgraph containing `X` with
the same detail-`d` folio or an `apexGrid p` minor model in `G - X`, in deterministic
`O_{p,|X|,d}(s^{1+o(1)})` time with computable bounds.

## Main definitions
* **Induced subgraphs and restricted folios:**
  - `inducedSubgraph G U`: the induced subgraph `G[U]` renumbered on `0, …, |U| - 1` via
    `Wram.subGraph`, together with `inducedOrigV` and `inducedNewId`.
  - `Row.HasModelOn G U R` and `folioOn G U X d`: models of detail-`d` rows whose branches stay
    inside `U`, proved equivalent to `folioVia (inducedSubgraph G U) X (inducedNewId U) _ d`
    (`folioVia_inducedSubgraph_eq_folioOn`).
  - `D.IsInducedTreeDecomp G U`: a tree decomposition of `G[U]` in the original vertex names.
* **Apex-grid minors off `X`:**
  - `HasApexGridMinorOff G X p`: a `MinorModel` of `apexGrid p` in `G` with all branches disjoint
    from `X`.
* **Computable parameter tower:**
  - `folioApexD0`, `folioApexDeltaStar`, `folioApexT`, `folioApexQ`, `folioApexGridN`,
    `folioApexInnerWallH`, `folioApexCompassWallH`, `folioApexFlatWallH`, `folioApexBigWallH`,
    `folioApexSweepWidth`, `folioApexWidth`, with `computable_folioApexWidth`.
* **Word-RAM contract:**
  - `FolioApexContract`: the Word-RAM contract for the apex-or-folio step of Lemma 14.1 (one
    deterministic module for all `(p, |X|, d)` with `AlmostLinear` time bound, runtime width-bound
    evaluator, and 3-parameter threshold tester).
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-! ## Induced subgraphs and restricted folios -/

/-- The induced subgraph `G[U]` renumbered on `0, …, |U ∩ {0, …, G.n - 1}| - 1` in strictly
increasing order of original vertex IDs (using `Wram.subGraph`). -/
def inducedSubgraph (G : Graph) (U : Finset ℕ) : Graph :=
  Wram.subGraph G (fun v => decide (v ∈ U)) (fun e => decide (e.1 ∈ U ∧ e.2 ∈ U))

/-- The strictly increasing list of original vertex IDs `< G.n` belonging to `U`. -/
def inducedOrigV (G : Graph) (U : Finset ℕ) : List ℕ :=
  Wram.subOrigV G.n (fun v => decide (v ∈ U))

/-- The renumbered vertex ID of `v` in `inducedSubgraph G U`. -/
def inducedNewId (U : Finset ℕ) (v : ℕ) : ℕ :=
  Wram.subNewId (fun x => decide (x ∈ U)) v

theorem inducedSubgraph_isValid {G : Graph} (hG : G.IsValid) (U : Finset ℕ) :
    (inducedSubgraph G U).IsValid :=
  Wram.subGraph_isValid hG fun _ he => by
    simp only [decide_eq_true_eq] at he ⊢; exact he

theorem inducedSubgraph_n (G : Graph) (U : Finset ℕ) :
    (inducedSubgraph G U).n = (inducedOrigV G U).length := rfl

theorem inducedNewId_lt {G : Graph} {U : Finset ℕ} {v : ℕ} (hv : v < G.n) (hvU : v ∈ U) :
    inducedNewId U v < (inducedSubgraph G U).n :=
  Wram.subNewId_lt hv (decide_eq_true hvU)

theorem inducedOrigV_getD_newId {G : Graph} {U : Finset ℕ} {v : ℕ} (hv : v < G.n) (hvU : v ∈ U) :
    (inducedOrigV G U).getD (inducedNewId U v) 0 = v :=
  Wram.subOrigV_getD_subNewId hv (decide_eq_true hvU)

theorem inducedOrigV_getD_mem {G : Graph} {U : Finset ℕ} {i : ℕ}
    (hi : i < (inducedSubgraph G U).n) :
    (inducedOrigV G U).getD i 0 < G.n ∧ (inducedOrigV G U).getD i 0 ∈ U := by
  have h := Wram.subOrigV_getD_lt_and_pred hi
  exact ⟨h.1, of_decide_eq_true h.2⟩

theorem inducedNewId_origV_getD {G : Graph} {U : Finset ℕ} {i : ℕ}
    (hi : i < (inducedSubgraph G U).n) :
    inducedNewId U ((inducedOrigV G U).getD i 0) = i :=
  Wram.subNewId_subOrigV_getD hi

theorem inducedNewId_injOn {G : Graph} {U S : Finset ℕ}
    (hU : U ⊆ Finset.range G.n) (hSU : S ⊆ U) :
    Set.InjOn (inducedNewId U) (S : Set ℕ) := by
  intro u hu v hv hEq
  have huU : u ∈ U := hSU hu
  have hvU : v ∈ U := hSU hv
  have huG : u < G.n := Finset.mem_range.mp (hU huU)
  have hvG : v < G.n := Finset.mem_range.mp (hU hvU)
  have h1 := inducedOrigV_getD_newId huG huU
  have h2 := inducedOrigV_getD_newId hvG hvU
  rw [← h1, ← h2, hEq]

theorem inducedSubgraph_adj_iff {G : Graph} (hG : G.IsValid) {U : Finset ℕ}
    {i j : ℕ} (hi : i < (inducedSubgraph G U).n) (hj : j < (inducedSubgraph G U).n) :
    (inducedSubgraph G U).adj.Adj i j ↔
      G.adj.Adj ((inducedOrigV G U).getD i 0) ((inducedOrigV G U).getD j 0) := by
  have h := Wram.subGraph_adj_iff hG
    (P := fun v => decide (v ∈ U)) (Q := fun e => decide (e.1 ∈ U ∧ e.2 ∈ U))
    (fun _ he => by simp only [decide_eq_true_eq] at he ⊢; exact he)
    (fun _ _ he => by simp only [decide_eq_true_eq] at he ⊢; exact he.symm) hi hj
  obtain ⟨_, hiU⟩ := inducedOrigV_getD_mem hi
  obtain ⟨_, hjU⟩ := inducedOrigV_getD_mem hj
  unfold inducedSubgraph inducedOrigV
  rw [h]
  constructor
  · rintro ⟨hne, e, he, _, hj'⟩
    exact ⟨hne, e, he, hj'⟩
  · rintro ⟨hne, e, he, hj'⟩
    refine ⟨hne, e, he, ?_, hj'⟩
    simp only [decide_eq_true_eq]
    rcases hj' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ hiU, h2 ▸ hjU⟩
    · exact ⟨h1 ▸ hjU, h2 ▸ hiU⟩

theorem inducedSubgraph_adj_newId_iff {G : Graph} (hG : G.IsValid) {U : Finset ℕ}
    {u v : ℕ} (hu : u < G.n) (hv : v < G.n) (huU : u ∈ U) (hvU : v ∈ U) :
    (inducedSubgraph G U).adj.Adj (inducedNewId U u) (inducedNewId U v) ↔ G.adj.Adj u v := by
  rw [inducedSubgraph_adj_iff hG (inducedNewId_lt hu huU) (inducedNewId_lt hv hvU),
    inducedOrigV_getD_newId hu huU, inducedOrigV_getD_newId hv hvU]

/-- A row `R` on names `X` has a model in `G` whose branches stay inside `U`. -/
def Row.HasModelOn (G : Graph) (U : Finset ℕ) {X : Finset ℕ} (R : Row X) : Prop :=
  ∃ M : RowModel G R, ∀ u, M.branch u ⊆ U

/-- Isomorphic rows have the same `HasModelOn` truth value. -/
theorem RowIso.hasModelOn_iff {G : Graph} {U X : Finset ℕ} {R₁ R₂ : Row X} (e : RowIso R₁ R₂) :
    R₁.HasModelOn G U ↔ R₂.HasModelOn G U := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨e.mapModel M, fun u => hM _⟩
  · rintro ⟨M, hM⟩
    exact ⟨e.symm.mapModel M, fun u => hM _⟩

/-- Whether a row class has a model in `G` staying inside `U`. -/
def RowClass.HasModelOn (G : Graph) (U : Finset ℕ) {X : Finset ℕ} : RowClass X → Prop :=
  Quotient.lift (Row.HasModelOn G U) fun _ _ ⟨e⟩ => propext e.hasModelOn_iff

/-- The detail-`d` folio of the induced subgraph `G[U]` on names `X` (original vertex IDs). -/
def folioOn (G : Graph) (U X : Finset ℕ) (d : ℕ) : Set (RowClass X) :=
  {c | c.detail ≤ d ∧ c.HasModelOn G U}

theorem folioOn_eq_iff {G₁ G₂ : Graph} {U₁ U₂ X : Finset ℕ} {d : ℕ} :
    folioOn G₁ U₁ X d = folioOn G₂ U₂ X d ↔
      ∀ R : Row X, R.detail ≤ d → (R.HasModelOn G₁ U₁ ↔ R.HasModelOn G₂ U₂) := by
  constructor
  · intro h R hdet
    have hc : (⟦R⟧ : RowClass X) ∈ folioOn G₁ U₁ X d ↔ (⟦R⟧ : RowClass X) ∈ folioOn G₂ U₂ X d := by
      rw [h]
    simpa [folioOn, RowClass.detail, RowClass.HasModelOn, hdet] using hc
  · intro h
    ext c
    refine Quotient.inductionOn c fun R => ?_
    change (R.detail ≤ d ∧ R.HasModelOn G₁ U₁) ↔ (R.detail ≤ d ∧ R.HasModelOn G₂ U₂)
    exact and_congr_right fun hdet => h R hdet

/-- On `U = Finset.range G.n`, `folioOn G (Finset.range G.n) X d` coincides with `folio G X d`. -/
theorem folioOn_range_eq_folio (G : Graph) (X : Finset ℕ) (d : ℕ) :
    folioOn G (Finset.range G.n) X d = folio G X d := by
  ext c
  refine Quotient.inductionOn c fun R => ?_
  change (R.detail ≤ d ∧ R.HasModelOn G (Finset.range G.n)) ↔ (R.detail ≤ d ∧ R.HasModel G)
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨M, _⟩; exact ⟨M⟩
  · rintro ⟨M⟩; exact ⟨M, fun u v hv => Finset.mem_range.mpr (M.branch_subset u v hv)⟩

/-- Monotonicity of `Row.HasModelOn` in the vertex subset `U`. -/
theorem Row.HasModelOn.mono {G : Graph} {U₁ U₂ X : Finset ℕ} {R : Row X}
    (hsub : U₁ ⊆ U₂) (h : R.HasModelOn G U₁) : R.HasModelOn G U₂ := by
  rcases h with ⟨M, hM⟩
  exact ⟨M, fun u => (hM u).trans hsub⟩

private lemma reachable_map_induce' {G H : SimpleGraph ℕ} {S T : Finset ℕ}
    (f : ℕ → ℕ)
    (hf_mem : ∀ v ∈ S, f v ∈ T)
    (hf_adj : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → H.Adj (f a) (f b))
    {a b : (S : Set ℕ)}
    (hr : (G.induce (S : Set ℕ)).Reachable a b) :
    (H.induce (T : Set ℕ)).Reachable ⟨f a.1, hf_mem a.1 a.2⟩ ⟨f b.1, hf_mem b.1 b.2⟩ := by
  rcases hr with ⟨w⟩
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w hadj _ ih =>
    have hadj' : (H.induce (T : Set ℕ)).Adj ⟨f u.1, hf_mem u.1 u.2⟩ ⟨f v.1, hf_mem v.1 v.2⟩ :=
      hf_adj u.1 u.2 v.1 v.2 hadj
    exact SimpleGraph.Reachable.trans hadj'.reachable ih

/-- `folioVia` of the renumbered `inducedSubgraph G U` agrees with `folioOn G U X d`. -/
theorem folioVia_inducedSubgraph_eq_folioOn {G : Graph} (hG : G.IsValid)
    {U X : Finset ℕ} (hU : U ⊆ Finset.range G.n) (hXU : X ⊆ U) (d : ℕ) :
    folioVia (inducedSubgraph G U) X (inducedNewId U) (inducedNewId_injOn hU hXU) d =
      folioOn G U X d := by
  classical
  ext c
  refine Quotient.inductionOn c fun R => ?_
  change (R.detail ≤ d ∧ (R.map (inducedNewId U) (inducedNewId_injOn hU hXU)).HasModel
      (inducedSubgraph G U)) ↔ (R.detail ≤ d ∧ R.HasModelOn G U)
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨M⟩
    let φ : ℕ → ℕ := fun i => (inducedOrigV G U).getD i 0
    refine ⟨{
      branch := fun u => (M.branch u).image φ
      branch_subset := fun u v hv => by
        rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
        exact (inducedOrigV_getD_mem (M.branch_subset u i hi)).1
      branch_connected := fun u => by
        obtain ⟨i₀, hi₀⟩ := M.branch_nonempty u
        have : Nonempty ((M.branch u).image φ : Set ℕ) :=
          ⟨⟨φ i₀, Finset.mem_image_of_mem φ hi₀⟩⟩
        refine ⟨fun a b => ?_⟩
        rcases Finset.mem_image.mp a.2 with ⟨ia, hia, haeq⟩
        rcases Finset.mem_image.mp b.2 with ⟨ib, hib, hbeq⟩
        have hr := (M.branch_connected u).preconnected ⟨ia, hia⟩ ⟨ib, hib⟩
        have hr' := reachable_map_induce' φ (fun i hi => Finset.mem_image_of_mem φ hi)
          (fun x hx y hy hxy => (inducedSubgraph_adj_iff hG
            (M.branch_subset u x hx) (M.branch_subset u y hy)).mp hxy) hr
        simpa [Subtype.ext_iff, haeq, hbeq] using hr'
      branch_disjoint := fun u v huv => by
        rw [Finset.disjoint_left]
        intro w hwu hwv
        rcases Finset.mem_image.mp hwu with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hwv with ⟨j, hj, hji⟩
        have hij : i = j := by
          have h1 := inducedNewId_origV_getD (M.branch_subset u i hi)
          have h2 := inducedNewId_origV_getD (M.branch_subset v j hj)
          dsimp only [φ] at hji
          rw [← h1, ← h2, hji]
        subst hij
        exact Finset.disjoint_left.mp (M.branch_disjoint u v huv) hi hj
      branch_inter_names := fun u => by
        ext x
        simp only [Finset.mem_inter, Finset.mem_image]
        constructor
        · rintro ⟨⟨i, hi, rfl⟩, hxX⟩
          have hi_lt := M.branch_subset u i hi
          have hnew_mem : inducedNewId U (φ i) ∈ M.branch u ∩ X.image (inducedNewId U) :=
            Finset.mem_inter.mpr ⟨by rwa [inducedNewId_origV_getD hi_lt],
              Finset.mem_image_of_mem _ hxX⟩
          rw [M.branch_inter_names u] at hnew_mem
          rcases Finset.mem_image.mp hnew_mem with ⟨y, hy, hyEq⟩
          have hyX := R.label_subset u hy
          have hxy : y = φ i := inducedNewId_injOn hU hXU hyX hxX hyEq
          exact hxy ▸ hy
        · intro hx
          have hxX := R.label_subset u hx
          have hxU := hXU hxX
          have hxG := Finset.mem_range.mp (hU hxU)
          have hmem : inducedNewId U x ∈ (R.map (inducedNewId U) (inducedNewId_injOn hU hXU)).label u :=
            Finset.mem_image_of_mem _ hx
          rw [← M.branch_inter_names u] at hmem
          exact ⟨⟨inducedNewId U x, (Finset.mem_inter.mp hmem).1,
            inducedOrigV_getD_newId hxG hxU⟩, hxX⟩
      has_join := fun u v huv => by
        obtain ⟨a, ha, b, hb, hab⟩ := M.exists_adj_join huv
        obtain ⟨_, e, he, hj⟩ := (inducedSubgraph_adj_iff hG
          (M.branch_subset u a ha) (M.branch_subset v b hb)).mp hab
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
        exact ⟨⟨idx, hidx⟩, φ a, Finset.mem_image_of_mem φ ha, φ b, Finset.mem_image_of_mem φ hb, hj⟩ },
      fun u v hv => by
        rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
        exact (inducedOrigV_getD_mem (M.branch_subset u i hi)).2⟩
  · rintro ⟨M, hMU⟩
    refine ⟨RowModel.mkOfAdj
      (branch := fun u => (M.branch u).image (inducedNewId U))
      (branch_subset := fun u i hi => by
        rcases Finset.mem_image.mp hi with ⟨v, hv, rfl⟩
        exact inducedNewId_lt (M.branch_subset u v hv) (hMU u hv))
      (branch_connected := fun u => by
        obtain ⟨v₀, hv₀⟩ := M.branch_nonempty u
        have : Nonempty ((M.branch u).image (inducedNewId U) : Set ℕ) :=
          ⟨⟨inducedNewId U v₀, Finset.mem_image_of_mem _ hv₀⟩⟩
        refine ⟨fun a b => ?_⟩
        rcases Finset.mem_image.mp a.2 with ⟨va, hva, haeq⟩
        rcases Finset.mem_image.mp b.2 with ⟨vb, hvb, hbeq⟩
        have hr := (M.branch_connected u).preconnected ⟨va, hva⟩ ⟨vb, hvb⟩
        have hr' := reachable_map_induce' (inducedNewId U)
          (fun v hv => Finset.mem_image_of_mem _ hv)
          (fun x hx y hy hxy => (inducedSubgraph_adj_newId_iff hG
            (M.branch_subset u x hx) (M.branch_subset u y hy) (hMU u hx) (hMU u hy)).mpr hxy) hr
        simpa [Subtype.ext_iff, haeq, hbeq] using hr')
      (branch_disjoint := fun u v huv => by
        rw [Finset.disjoint_left]
        intro i hiu hiv
        rcases Finset.mem_image.mp hiu with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hiv with ⟨b, hb, hba⟩
        have hab : b = a := inducedNewId_injOn hU Finset.Subset.rfl (hMU v hb) (hMU u ha) hba
        subst hab
        exact Finset.disjoint_left.mp (M.branch_disjoint u v huv) ha hb)
      (branch_inter_names := fun u => by
        ext i
        simp only [Row.map, Finset.mem_inter, Finset.mem_image]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hbX, hba⟩⟩
          have hab : b = a := inducedNewId_injOn hU Finset.Subset.rfl (hXU hbX) (hMU u ha) hba
          subst hab
          have haL : b ∈ R.label u := by rw [← M.branch_inter_names u]; exact Finset.mem_inter.mpr ⟨ha, hbX⟩
          exact ⟨b, haL, rfl⟩
        · rintro ⟨a, haL, rfl⟩
          have haX := R.label_subset u haL
          have haM : a ∈ M.branch u := by
            have : a ∈ M.branch u ∩ X := by rw [M.branch_inter_names u]; exact haL
            exact (Finset.mem_inter.mp this).1
          exact ⟨⟨a, haM, rfl⟩, ⟨a, haX, rfl⟩⟩)
      (has_adj := fun u v huv => by
        obtain ⟨a, ha, b, hb, hab⟩ := M.exists_adj_join huv
        exact ⟨inducedNewId U a, Finset.mem_image_of_mem _ ha,
          inducedNewId U b, Finset.mem_image_of_mem _ hb,
          (inducedSubgraph_adj_newId_iff hG
            (M.branch_subset u a ha) (M.branch_subset v b hb) (hMU u ha) (hMU v hb)).mpr hab⟩)⟩

/-! ## Apex-grid minors off `X` and quotient expansion -/

/-- `G` contains an `apexGrid p`-minor model whose branches are all disjoint from `X`
(i.e. an `apexGrid p`-minor model in `G - X`). -/
def HasApexGridMinorOff (G : Graph) (X : Finset ℕ) (p : ℕ) : Prop :=
  ∃ M : MinorModel, M.IsModel (apexGrid p) G ∧
    ∀ x < (apexGrid p).n, Disjoint (M.branchSet x) (X : Set ℕ)

/-- Helper: build a `MinorModel` from finite branch sets and `G.adj` joins. -/
noncomputable def mkMinorModelOfAdj {H G : Graph} (hH : H.IsValid)
    (B : ℕ → Finset ℕ)
    (hB_lt : ∀ x < H.n, ∀ v ∈ B x, v < G.n)
    (hB_conn : ∀ x < H.n, G.IsConnectedSet (B x : Set ℕ))
    (hB_disj : ∀ x < H.n, ∀ y < H.n, x ≠ y → Disjoint (B x) (B y))
    (hB_join : ∀ j : Fin H.m, ∃ a ∈ B (H.edge j).1, ∃ b ∈ B (H.edge j).2, G.adj.Adj a b) :
    { M : MinorModel // M.IsModel H G ∧ ∀ x < H.n, M.branchSet x = (B x : Set ℕ) } := by
  classical
  have hedge : ∀ j : Fin H.m, ∃ eid : ℕ, ∃ h : eid < G.m,
      ∃ a ∈ B (H.edge j).1, ∃ b ∈ B (H.edge j).2, Joins (G.edge ⟨eid, h⟩) a b := by
    intro j
    obtain ⟨a, ha, b, hb, _, e, he, hj⟩ := hB_join j
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
    exact ⟨idx, hidx, a, ha, b, hb, hj⟩
  let M : MinorModel :=
    { branch := (List.range H.n).map fun x => (B x).toList
      edge := (List.finRange H.m).map fun j => (hedge j).choose }
  have hbset : ∀ x < H.n, M.branchSet x = (B x : Set ℕ) := by
    intro x hx
    ext v
    change v ∈ M.branch.getD x [] ↔ v ∈ B x
    rw [List.getD_eq_getElem M.branch [] (by simp [M, hx])]
    simp [M]
  refine ⟨M, ⟨by simp [M], by simp [M], ?_, ?_, ?_, ?_⟩, hbset⟩
  · intro x hx v hv; rw [hbset x hx] at hv; exact hB_lt x hx v hv
  · intro x hx; rw [hbset x hx]; exact hB_conn x hx
  · intro x hx y hy hxy
    rw [hbset x hx, hbset y hy, Finset.disjoint_coe]
    exact hB_disj x hx y hy hxy
  · intro j
    have hget : M.edge.getD j.1 0 = (hedge j).choose := by
      rw [List.getD_eq_getElem M.edge 0 (by simp [M, j.2])]
      simp [M]
    obtain ⟨h, a, ha, b, hb, hj⟩ := (hedge j).choose_spec
    have hev : (H.edge j).1 < H.n ∧ (H.edge j).2 < H.n := hH _ (List.getElem_mem j.2)
    rw [hget]
    exact ⟨h, a, by rw [hbset _ hev.1]; exact ha, b, by rw [hbset _ hev.2]; exact hb, hj⟩

/-! ## Explicit computable parameter tower for the apex-or-folio step of Lemma 14.1 -/

/-- Rooted topological minor bound `d_0 = 8 (|X| + d + 1)^2` (the apex-or-folio step of Lemma 14.1).
-/
def folioApexD0 (a d : ℕ) : ℕ :=
  8 * (a + d + 1) ^ 2

/-- `δ_star = d_0 + |X|` for the `FlpszInstance` (ensuring `|X| ≤ δ_star` and `1 ≤ δ_star`). -/
def folioApexDeltaStar (a d : ℕ) : ℕ :=
  folioApexD0 a d + a

/-- Apex bound `t = max 1 (|X| + C(p^2 + 1, 2))` for `T = X ∪ A_wall`. -/
def folioApexT (p a : ℕ) : ℕ :=
  max 1 (a + (p * p + 1).choose 2)

/-- Workspace half-width `q = flpszQ GM22.hBound δ_star t`. -/
def folioApexQ (p a d : ℕ) : ℕ :=
  FlpszInstance.flpszQ GraphMinor.GM22.hBound (folioApexDeltaStar a d) (folioApexT p a)

/-- Public grid side `N = 8 (q + 2)` inside the component `D ⊆ S - Marks` (yielding a
`(2q + 4) × (2q + 4)` block `M'` avoiding `B`, with room for the 2-cell ambient collar). -/
def folioApexGridN (p a d : ℕ) : ℕ :=
  8 * (folioApexQ p a d + 2)

/-- Height of the inner subwall `W_in` inside the compass wall `W` (supplying `N × N` disjoint
`3 × 3` bricks for the public grid minor in `S - Marks`). -/
def folioApexInnerWallH (p a d : ℕ) : ℕ :=
  3 * folioApexGridN p a d + 2

/-- Height of the flat compass wall `W` (adding margin `≥ 6` on each side of `W_in` so four
disjoint separating layers `L₁, L₂, L₃, L₄` sit strictly between `per(W)` and `W_in`). -/
def folioApexCompassWallH (p a d : ℕ) : ℕ :=
  folioApexInnerWallH p a d + 14

/-- Height of the flat wall `W₀` returned by `claim_13_A` (holding `p × p` disjoint blocks, each
containing a strictly interior proper subwall of height `folioApexCompassWallH p a d`). -/
def folioApexFlatWallH (p a d : ℕ) : ℕ :=
  p * (folioApexCompassWallH p a d + 4) + 4

/-- Height of the supplied wall passed to `claim_13_A` (`p^2 + 1` apex/clique parameter). -/
def folioApexBigWallH (p a d : ℕ) : ℕ :=
  claim13AHeight (p * p + 1) (folioApexFlatWallH p a d)

/-- Treewidth threshold `k` for Lemma 11.4's sweep on `Q = F / U` (and final bag-width bound for
the apex-or-folio step of Lemma 14.1):
`planarForcingBound ((2 * folioApexBigWallH p a d)^2) + a + 2`. -/
def folioApexWidth (p a d : ℕ) : ℕ :=
  planarForcingBound ((2 * folioApexBigWallH p a d) ^ 2) + a + 2

theorem one_le_folioApexD0 (a d : ℕ) : 1 ≤ folioApexD0 a d := by
  unfold folioApexD0
  have h1 : 1 ≤ (a + d + 1) ^ 2 := Nat.one_le_pow _ _ (by wr_omega)
  wr_omega

theorem one_le_folioApexDeltaStar (a d : ℕ) : 1 ≤ folioApexDeltaStar a d := by
  unfold folioApexDeltaStar; have := one_le_folioApexD0 a d; wr_omega

theorem le_folioApexDeltaStar (a d : ℕ) : a ≤ folioApexDeltaStar a d := by
  unfold folioApexDeltaStar; wr_omega

theorem one_le_folioApexT (p a : ℕ) : 1 ≤ folioApexT p a :=
  le_max_left _ _

theorem computable_folioApexWidth :
    Computable (fun x : ℕ × ℕ × ℕ => folioApexWidth x.1 x.2.1 x.2.2) := by
  have h1 : Computable (fun x : ℕ × ℕ × ℕ => x.1) := Computable.fst
  have h2 : Computable (fun x : ℕ × ℕ × ℕ => x.2.1) := Computable.fst.comp Computable.snd
  have h3 : Computable (fun x : ℕ × ℕ × ℕ => x.2.2) := Computable.snd.comp Computable.snd
  have hadd {f g : ℕ × ℕ × ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
      Computable (fun x => f x + g x) := Primrec.nat_add.to_comp.comp hf hg
  have hsub {f g : ℕ × ℕ × ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
      Computable (fun x => f x - g x) := Primrec.nat_sub.to_comp.comp hf hg
  have hmul {f g : ℕ × ℕ × ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
      Computable (fun x => f x * g x) := Primrec.nat_mul.to_comp.comp hf hg
  have hpow {f g : ℕ × ℕ × ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
      Computable (fun x => f x ^ g x) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
  have hmax {f g : ℕ × ℕ × ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
      Computable (fun x => max (f x) (g x)) := by
    have heq : (fun x => max (f x) (g x)) = fun x => f x + (g x - f x) := by
      funext x; wr_omega
    rw [heq]; exact hadd hf (hsub hg hf)
  have hdiv2 : Computable (fun n : ℕ => n / 2) :=
    Primrec.nat_div.to_comp.comp Computable.id (Computable.const 2)
  have hchoose2 : Computable (fun n : ℕ => n.choose 2) := by
    have heq : (fun n : ℕ => n.choose 2) = fun n => n * (n - 1) / 2 := by
      funext n; exact Nat.choose_two_right n
    rw [heq]
    exact hdiv2.comp (Primrec.nat_mul.to_comp.comp Computable.id
      (Primrec.nat_sub.to_comp.comp Computable.id (Computable.const 1)))
  have hD0 : Computable (fun x : ℕ × ℕ × ℕ => folioApexD0 x.2.1 x.2.2) :=
    hmul (Computable.const 8) (hpow (hadd (hadd h2 h3) (Computable.const 1)) (Computable.const 2))
  have hDelta : Computable (fun x : ℕ × ℕ × ℕ => folioApexDeltaStar x.2.1 x.2.2) :=
    hadd hD0 h2
  have hT : Computable (fun x : ℕ × ℕ × ℕ => folioApexT x.1 x.2.1) :=
    hmax (Computable.const 1) (hadd h2 (hchoose2.comp (hadd (hmul h1 h1) (Computable.const 1))))
  have hR : Computable (fun x : ℕ × ℕ × ℕ =>
      FlpszInstance.flpszR GraphMinor.GM22.hBound (folioApexDeltaStar x.2.1 x.2.2) (folioApexT x.1 x.2.1)) :=
    hadd (GraphMinor.GM22.hBound_computable.comp (hmul (Computable.const 2) (hadd hDelta hT)))
      (Computable.const 1)
  have hEta : Computable (fun x : ℕ × ℕ × ℕ =>
      FlpszInstance.flpszEta GraphMinor.GM22.hBound (folioApexDeltaStar x.2.1 x.2.2) (folioApexT x.1 x.2.1)) :=
    hmul (Computable.const 48) (hadd hR (Computable.const 2))
  have hLam : Computable (fun x : ℕ × ℕ × ℕ =>
      FlpszInstance.flpszLambda GraphMinor.GM22.hBound (folioApexDeltaStar x.2.1 x.2.2) (folioApexT x.1 x.2.1)) :=
    hmax (hmul (Computable.const 50) (hadd hR (Computable.const 5)))
      (hadd (hmul (Computable.const 2) hEta) (Computable.const 3))
  have hMu : Computable (fun x : ℕ × ℕ × ℕ =>
      FlpszInstance.flpszMu (folioApexDeltaStar x.2.1 x.2.2) (folioApexT x.1 x.2.1)) :=
    hadd (hmul (hpow (Computable.const 2)
      (hmul (Computable.const 13) (hpow hDelta (Computable.const 2)))) hT) (Computable.const 1)
  have hQ : Computable (fun x : ℕ × ℕ × ℕ => folioApexQ x.1 x.2.1 x.2.2) :=
    hmul hLam (hadd
      (hmul (hmul (hpow (hadd hT hDelta) (hmul (Computable.const 33) (hadd (hpow hT (Computable.const 2)) (hmul hT hDelta))))
        (hpow hEta (hmul (Computable.const 33) hEta))) (hmul (Computable.const 2) hMu)) hMu)
  have hGridN : Computable (fun x : ℕ × ℕ × ℕ => folioApexGridN x.1 x.2.1 x.2.2) :=
    hmul (Computable.const 8) (hadd hQ (Computable.const 2))
  have hInner : Computable (fun x : ℕ × ℕ × ℕ => folioApexInnerWallH x.1 x.2.1 x.2.2) :=
    hadd (hmul (Computable.const 3) hGridN) (Computable.const 2)
  have hComp : Computable (fun x : ℕ × ℕ × ℕ => folioApexCompassWallH x.1 x.2.1 x.2.2) :=
    hadd hInner (Computable.const 14)
  have hFlat : Computable (fun x : ℕ × ℕ × ℕ => folioApexFlatWallH x.1 x.2.1 x.2.2) :=
    hadd (hmul h1 (hadd hComp (Computable.const 4))) (Computable.const 4)
  have hBig : Computable (fun x : ℕ × ℕ × ℕ => folioApexBigWallH x.1 x.2.1 x.2.2) :=
    claim13AHeight_computable.comp (Computable.pair (hadd (hmul h1 h1) (Computable.const 1)) hFlat)
  exact hadd (hadd (computable_planarForcingBound.comp
    (hpow (hmul (Computable.const 2) hBig) (Computable.const 2))) h2) (Computable.const 2)

/-! ## Word-RAM contract for the apex-or-folio step of Lemma 14.1 (`FolioApexContract`) -/

/-- Valid encoded output of the apex-or-folio step of Lemma 14.1 for width bound
`b : ℕ × ℕ × ℕ → ℕ`, input graph `G`, named list `X`, detail `d`, and grid order `p ≥ 2`:
* `0 :: encList U ++ D.encode`: bounded-width tree decomposition `D` of the induced subgraph `G[U]`
  (`X ⊆ U ⊆ V(G)`) with width `≤ b (p, X.length, d)` and `folioOn G U.toFinset X.toFinset d = folio G X.toFinset d`;
* `1 :: M.encode`: an `apexGrid p`-minor model `M` in `G - X`. -/
def IsFolioApexAnswer (b : ℕ × ℕ × ℕ → ℕ) (G : Graph) (X : List ℕ) (d p : ℕ)
    (out : List ℕ) : Prop :=
  (∃ (U : List ℕ) (D : TreeDecomp),
    out = 0 :: encList U ++ D.encode ∧
    U.Nodup ∧ (∀ v ∈ U, v < G.n) ∧ X.toFinset ⊆ U.toFinset ∧
    D.IsInducedTreeDecomp G U.toFinset ∧
    D.WidthAtMost (b (p, X.length, d)) ∧
    folioOn G U.toFinset X.toFinset d = folio G X.toFinset d) ∨
  (∃ M : MinorModel,
    out = 1 :: M.encode ∧
    M.IsModel (apexGrid p) G ∧
    ∀ x < (apexGrid p).n, Disjoint (M.branchSet x) (X.toFinset : Set ℕ))

/-- Word-RAM specification of the apex-or-folio step of Lemma 14.1 (`folioApexSpec`).
Arguments: `[p, d, g, xPtr, X.length, hp]`, budget `T (p, X.length, d) G.size`. -/
def folioApexSpec (w : ℕ) (b : ℕ × ℕ × ℕ → ℕ) (T : ℕ × ℕ × ℕ → ℕ → ℕ) :
    Spec (Graph × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (G, X, d, p, r) args => ⨆ (g : ℕ) (xPtr : ℕ) (hp : ℕ),
    ⌜args = [p, d, g, xPtr, X.length, hp] ∧
      2 ≤ p ∧ G.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
      g + G.encode.length < 2 ^ w ∧
      xPtr + X.length < 2 ^ w ∧
      hp + T (p, X.length, d) G.size + r < 2 ^ w⌝ *
    Assn.list g G.encode * Assn.list xPtr X *
    Assn.free hp (T (p, X.length, d) G.size + r) * $ (T (p, X.length, d) G.size : ℤ)
  post := fun (G, X, d, p, r) args v => ⨆ (g : ℕ) (xPtr : ℕ) (hp : ℕ) (outPtr : ℕ) (out : List ℕ),
    ⌜args = [p, d, g, xPtr, X.length, hp] ∧
      hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ v ∧
      v ≤ hp + T (p, X.length, d) G.size ∧
      IsFolioApexAnswer b G X d p out⌝ *
    Assn.list g G.encode * Assn.list xPtr X *
    (hp ↦ outPtr) * (hp + 1 ↦ out.length) *
    Assn.block (hp + 2) (outPtr - (hp + 2)) *
    Assn.list outPtr out *
    Assn.block (outPtr + out.length) (v - (outPtr + out.length)) *
    Assn.free v r

/-- Word-RAM specification of the runtime width-bound evaluator for the apex-or-folio step of Lemma
14.1: given `[p, a, d, hp]`, writes `b (p, a, d)` at `hp`. -/
def folioApexBoundSpec (w : ℕ) (b T_b : ℕ × ℕ × ℕ → ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (p, a, d, r) args => ⨆ hp : ℕ,
    ⌜args = [p, a, d, hp] ∧ b (p, a, d) < 2 ^ w ∧ hp + T_b (p, a, d) + r < 2 ^ w⌝ *
    Assn.free hp (T_b (p, a, d) + r) * $ (T_b (p, a, d) : ℤ)
  post := fun (p, a, d, r) args v => ⨆ hp : ℕ,
    ⌜args = [p, a, d, hp] ∧ hp + 1 ≤ v ∧ v ≤ hp + T_b (p, a, d)⌝ *
    (hp ↦ b (p, a, d)) * Assn.block (hp + 1) (v - (hp + 1)) * Assn.free v r

/-- Space budget of a capped-evaluation threshold tester for a 3-parameter routine. -/
def fitsSpace3 (dFits p a d N : ℕ) : ℕ :=
  (p + a + d + N + 2) ^ (dFits + 1)

/-- Specification of a capped-evaluation threshold tester for a 3-parameter threshold
`θ : ℕ × ℕ × ℕ → ℕ`. -/
def thresholdFitsSpec3 (w : ℕ) (θ : ℕ × ℕ × ℕ → ℕ) (dFits : ℕ) (T_f : ℕ × ℕ × ℕ → ℕ → ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (p, a, d, N, r) args => ⨆ hp : ℕ,
    ⌜args = [p, a, d, N, hp] ∧ hp + fitsSpace3 dFits p a d N + r < 2 ^ w⌝ *
    Assn.free hp (fitsSpace3 dFits p a d N + r) * $ (T_f (p, a, d) N : ℤ)
  post := fun (p, a, d, N, r) args v => ⨆ hp : ℕ,
    ⌜args = [p, a, d, N, hp] ∧ hp + 1 ≤ v ∧ v ≤ hp + fitsSpace3 dFits p a d N⌝ *
    (hp ↦ (if θ (p, a, d) ≤ N then 1 else 0)) *
    Assn.block (hp + 1) (v - (hp + 1)) *
    Assn.free v r

/-- **Word-RAM module contract for the apex-or-folio step of Lemma 14.1 (`FolioApexContract`):**
one deterministic `Module String` `mod` for all `(p, |X|, d)` with `AlmostLinear` time bound `T`,
computable width bound `b`, runtime evaluator `boundEntry`, and 3-parameter threshold tester
`fitsEntry`. -/
def FolioApexContract : Prop :=
  ∃ (T : ℕ × ℕ × ℕ → ℕ → ℕ) (b T_b θ : ℕ × ℕ × ℕ → ℕ) (dSpace dFits : ℕ)
    (T_f : ℕ × ℕ × ℕ → ℕ → ℕ),
    AlmostLinear T ∧ Computable b ∧ Computable T_b ∧ Computable θ ∧ AlmostLinear T_f ∧
    (∀ p a d N, θ (p, a, d) ≤ N →
      T (p, a, d) N ≤ (N + 2) ^ dSpace ∧
      b (p, a, d) ≤ (N + 2) ^ dSpace ∧
      T_b (p, a, d) ≤ (N + 2) ^ dSpace) ∧
    ∃ (mod : Module String) (mainEntry boundEntry fitsEntry : String),
      mod.NoRand ∧ mod.names.Nodup ∧
      mainEntry ∈ mod.names ∧ boundEntry ∈ mod.names ∧ fitsEntry ∈ mod.names ∧
      ∀ (w : ℕ) (prog : Program) (idx : String → ℕ), mod.Placed prog idx →
        Meets w prog (idx mainEntry) (folioApexSpec w b T) ∧
        Meets w prog (idx boundEntry) (folioApexBoundSpec w b T_b) ∧
        Meets w prog (idx fitsEntry) (thresholdFitsSpec3 w θ dFits T_f)

end MinorDecomp
