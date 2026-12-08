module

public import MinorDecomp.Flpsz.FrameDefs
public import MinorDecomp.Flpsz.CrossingGrid
public import MinorDecomp.Flpsz.FourWallMain
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import MinorDecomp.Wram.FastArithHook

/-!
# Section 11.2 of `[FLPSZ]`: Few Crossings (Lemma 11.3)

This file formalizes **Lemma 11.3** (`lem:fewCrossingsFrame`, `[FLPSZ]`, p. 57): given an
`(ℓ, d)`-terminal-free folio solution `S` on a `2q`-workspace `W` with
`ℓ + d < q`, `d₂ < d₁`, `d₁ + α < d < ℓ`, `r < α`, `r < d - d₁`, and
`24 * (r + 1) < 2 * β < d₁ - d₂ - 1` (where `r = h (2 * (δ_star + t)) + 1`), there exists an
`(ℓ, d₁)`-terminal-free, `(ℓ, d₁, α)`-vacant folio solution `S'` having `(ℓ, d₁, d₂, β)`-few
crossings, with identical branch vertices (`phi`) and preserving all vertices and edges outside
`I.extRegion (W.frameBandVerts ℓ d)`.

The proof keeps all hypotheses and constants of Lemma 11.3. Two points of the proof:
- **Margins**: the bands `ℬ₁, …, ℬ₄` use the margin `r + 1` around `𝒜₁, …, 𝒜₄` (valid because
  `r < α` and `r < d - d₁`). This gives `ℬ_i ⊆ Frame[ℓ - d .. ℓ + d]` and `ℬ_i ∩ 𝒜_j = ∅` for all
  `i ≠ j` on all four sides.
- **Crossing segments**: distinct crossing segments on the same edge walk `φ(e)` may share an
  endpoint on `Frame[ℓ ± d₁]`. Trimming each crossing segment `(e, a, b)` to its strictly internal
  subpath `walkSlice w (a + 1) (b - 1)` yields pairwise vertex-disjoint simple paths (via
  `crossingSegs_intern_disjoint`) that still intersect every interior alternate column (via
  `lemma_11_1`), feeding directly into our 4-wall theorem
  `Workspace.exists_concentric_cycles_of_crossing_paths`.
-/

namespace MinorDecomp

open Classical

/-! ## Part 1: Rectangles, Frame Containment, and Wrap Regions -/

section Helpers

/-- The vertex set of all cells of `W` in rectangle `[r_lo, r_hi] × [c_lo, c_hi]`. -/
noncomputable def Workspace.rectVerts {Γ : PlaneGraph} {m : ℕ} (W : Workspace Γ m)
    (r_lo r_hi c_lo c_hi : ℕ) : Finset ℕ :=
  ((Finset.univ : Finset (Fin m × Fin m)).filter fun p =>
    r_lo ≤ p.1.1 ∧ p.1.1 ≤ r_hi ∧ c_lo ≤ p.2.1 ∧ p.2.1 ≤ c_hi).biUnion fun p => W.cell p.1 p.2

private theorem Workspace.mem_rectVerts_iff {Γ : PlaneGraph} {m : ℕ} (W : Workspace Γ m)
    (r_lo r_hi c_lo c_hi v : ℕ) :
    v ∈ W.rectVerts r_lo r_hi c_lo c_hi ↔
      ∃ i j : Fin m, r_lo ≤ i.1 ∧ i.1 ≤ r_hi ∧ c_lo ≤ j.1 ∧ j.1 ≤ c_hi ∧ v ∈ W.cell i j := by
  simp only [Workspace.rectVerts, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, Prod.exists, and_assoc]

private theorem Workspace.rectVerts_sub_verts {Γ : PlaneGraph} {m : ℕ} (W : Workspace Γ m)
    (r_lo r_hi c_lo c_hi : ℕ) : W.rectVerts r_lo r_hi c_lo c_hi ⊆ W.verts := by
  intro v hv
  rcases (W.mem_rectVerts_iff r_lo r_hi c_lo c_hi v).mp hv with ⟨i, j, _, _, _, _, hvij⟩
  exact W.cell_sub_verts i j hvij

/-- The unique frame index `t < q` of cell `(i, j)` in a `2q`-workspace (`0 < q`). -/
private def frameIdx (q : ℕ) (i j : Fin (2 * q)) : ℕ :=
  max (if i.1 < q then q - 1 - i.1 else i.1 - q) (if j.1 < q then q - 1 - j.1 else j.1 - q)

private theorem inFrame_frameIdx {q : ℕ} (i j : Fin (2 * q)) :
    Workspace.inFrame q (frameIdx q i j) i j := by
  dsimp only [Workspace.inFrame, frameIdx]
  set a := if i.1 < q then q - 1 - i.1 else i.1 - q
  set b := if j.1 < q then q - 1 - j.1 else j.1 - q
  have ha_lt : a < q := by dsimp only [a]; split_ifs <;> omega
  have hb_lt : b < q := by dsimp only [b]; split_ifs <;> omega
  refine ⟨max_lt ha_lt hb_lt, ?_⟩
  by_cases hab : b ≤ a
  · rw [max_eq_left hab]
    by_cases hi : i.1 < q
    · left
      by_cases hj : j.1 < q <;> simp only [a, b, hi, hj, ↓reduceIte] at hab ⊢ <;> omega
    · right; left
      by_cases hj : j.1 < q <;> simp only [a, b, hi, hj, ↓reduceIte] at hab ⊢ <;> omega
  · have hba : a ≤ b := by omega
    rw [max_eq_right hba]
    by_cases hj : j.1 < q
    · right; right; left
      by_cases hi : i.1 < q <;> simp only [a, b, hi, hj, ↓reduceIte] at hba ⊢ <;> omega
    · right; right; right
      by_cases hi : i.1 < q <;> simp only [a, b, hi, hj, ↓reduceIte] at hba ⊢ <;> omega

private theorem mem_frameBandVerts_of_cell {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ (2 * q))
    {ℓ d : ℕ} {i j : Fin (2 * q)} {v : ℕ} (hv : v ∈ W.cell i j)
    (hlo : ℓ - d ≤ frameIdx q i j) (hhi : frameIdx q i j ≤ ℓ + d) :
    v ∈ W.frameBandVerts ℓ d :=
  (W.mem_frameBandVerts_iff ℓ d v).mpr
    ⟨frameIdx q i j, hlo, hhi, (W.mem_frameVerts_iff _ v).mpr ⟨i, j, inFrame_frameIdx i j, hv⟩⟩

/-- If `D.wrapBase Cs ⊆ U`, then `D.wrapRegion Cs ⊆ I.extRegion U`. -/
private theorem wrapRegion_sub_extRegion (I : FlpszInstance)
    {Cs : List (Fin I.D.plane.map.F)} {U : Finset ℕ}
    (hbase : I.D.wrapBase Cs ⊆ U) :
    I.D.wrapRegion Cs ⊆ I.extRegion U := by
  intro x hx
  rw [CFlatDecomp.wrapRegion, Finset.mem_union] at hx
  rcases hx with hxB | hxF
  · exact (I.mem_extRegion_iff U x).mpr (Or.inl (hbase hxB))
  · rcases Finset.mem_biUnion.mp hxF with ⟨idx, _, hxidx⟩
    split_ifs at hxidx with hne
    · rcases hne with ⟨y, hy⟩
      rcases Finset.mem_inter.mp hy with ⟨hyF, hyB⟩
      exact (I.mem_extRegion_iff U x).mpr
        (Or.inr ⟨I.D.flaps[idx], List.getElem_mem idx.2,
          ⟨y, Finset.mem_inter.mpr ⟨hyF, hbase hyB⟩⟩, hxidx⟩)
    · exact absurd hxidx (Finset.notMem_empty _)

/-- Any real cycle `C` supported inside `W.verts` has `InsideFlag C ⊆ InsideFlag C_amb` for the
ambient collar cycle `C_amb` on `[1, m + 2] × [1, m + 2]`, so every vertex outside `W.verts`
and outside all ambient cells lies outside `InClosedInner C`. -/
private theorem wrapBase_sub_rectVerts (I : FlpszInstance) {m : ℕ} (W : Workspace I.D.plane m)
    (hm : 0 < m) {C : List (Fin I.D.plane.map.F)} (hC : I.D.plane.IsRealCycle C)
    {r_lo r_hi c_lo c_hi : ℕ} (hr_hi : r_hi < m) (hc_hi : c_hi < m)
    (hC_box : ∀ v, I.D.plane.OnCycleVert C v →
      ∃ i j : Fin m, r_lo ≤ i.1 ∧ i.1 ≤ r_hi ∧ c_lo ≤ j.1 ∧ j.1 ≤ c_hi ∧ v ∈ W.cell i j)
    (hv0_out : ∀ v ∈ W.ambient.cell ⟨0, by omega⟩ ⟨0, by omega⟩, ¬ I.D.plane.InClosedInner C v) :
    I.D.wrapBase C ⊆ W.rectVerts r_lo r_hi c_lo c_hi := by
  let Γ := I.D.plane
  -- Ambient collar cycle `C_amb` on `[1, m + 2] × [1, m + 2]`.
  let ar₁ : Fin (m + 4) := ⟨1, by omega⟩
  let ar₂ : Fin (m + 4) := ⟨m + 2, by omega⟩
  obtain ⟨C_amb, hCamb_real, _, _, _, _, hCamb_in, _, hCamb_un⟩ :=
    W.ambient.exists_rectCycle_separates ar₁ ar₂ ar₁ ar₂
      (by dsimp only [ar₁]; omega) (by dsimp only [ar₁, ar₂]; omega) (by dsimp only [ar₂]; omega)
      (by dsimp only [ar₁]; omega) (by dsimp only [ar₁, ar₂]; omega) (by dsimp only [ar₂]; omega)
  -- `InsideFlag C z → InsideFlag C_amb z` (equivalently `SameFaceSide C_amb outer z → SameFaceSide C outer z`).
  have hsub_amb : ∀ z, Γ.InsideFlag C z → Γ.InsideFlag C_amb z := by
    have htrans : ∀ x y,
        Relation.EqvGen (Γ.map.toMap.faceStepOff (Γ.map.toMap.OnCycle C_amb)) x y →
        Γ.map.toMap.SameFaceSide C_amb Γ.outerFace x →
        Γ.map.toMap.SameFaceSide C x y := by
      intro x y h
      induction h with
      | rel a b hstep =>
        intro ha_out
        rcases hstep with hf | ⟨rfl, _⟩
        · exact Relation.EqvGen.rel a b (Or.inl hf)
        · refine Relation.EqvGen.rel a (Γ.map.t2 a) (Or.inr ⟨rfl, fun haC => ?_⟩)
          have hreal_a : Γ.map.real a = true := by
            rcases haC with ⟨c, hc, hse⟩
            have hrc := hC.2 c hc
            rcases (Γ.map.toMap.sameEdge_iff Γ.map_valid.1.1).mp hse with rfl | rfl | rfl | rfl
            · exact hrc
            · exact (Γ.map_valid.2.1 _).1.trans hrc
            · exact (Γ.map_valid.2.1 _).2.trans hrc
            · exact (Γ.map_valid.2.1 _).1.trans ((Γ.map_valid.2.1 _).2.trans hrc)
          obtain ⟨v, hlab_a⟩ := Option.ne_none_iff_exists'.mp (Γ.map_valid.2.2.1 a hreal_a).1
          have hvC : Γ.OnCycleVert C v := Γ.onCycleVert_of_onCycle hC.1 haC hlab_a
          obtain ⟨i, j, _, _, _, _, hvij⟩ := hC_box v hvC
          have hv_in : Γ.InStrictInner C_amb v :=
            hCamb_in ⟨i.1 + 2, by omega⟩ ⟨j.1 + 2, by omega⟩
              (by dsimp only [ar₁]; omega) (by dsimp only [ar₂]; omega)
              (by dsimp only [ar₁]; omega) (by dsimp only [ar₂]; omega) v hvij
          exact Γ.inStrictInner_forall hCamb_real.1 hv_in hlab_a ha_out
      | refl _ => intro _; exact Relation.EqvGen.refl _
      | symm a b h ih =>
        intro hb_out
        have ha_out : Γ.map.toMap.SameFaceSide C_amb Γ.outerFace a :=
          Relation.EqvGen.trans _ _ _ hb_out (Relation.EqvGen.symm _ _ h)
        exact Relation.EqvGen.symm _ _ (ih ha_out)
      | trans a b c h1 _ ih1 ih2 =>
        intro ha_out
        have hb_out : Γ.map.toMap.SameFaceSide C_amb Γ.outerFace b :=
          Relation.EqvGen.trans _ _ _ ha_out h1
        exact Relation.EqvGen.trans _ _ _ (ih1 ha_out) (ih2 hb_out)
    intro z hzC hnotAmb
    exact hzC (htrans Γ.outerFace z hnotAmb (Relation.EqvGen.refl _))
  -- Also exclude all ambient cells strictly outside `[r_lo + 2, r_hi + 2] × [c_lo + 2, c_hi + 2]`.
  obtain ⟨v₀, hv₀⟩ := W.ambient.cell_nonempty ⟨0, by omega⟩ ⟨0, by omega⟩
  have hOut_amb := W.not_inClosedInner_outside_ambient_rect hC
    (ar_lo := r_lo + 2) (ar_hi := r_hi + 2) (ac_lo := c_lo + 2) (ac_hi := c_hi + 2)
    (by omega) (by omega) (by omega) (by omega)
    (fun v hv => by
      obtain ⟨i, j, h1, h2, h3, h4, hvij⟩ := hC_box v hv
      exact ⟨(⟨i.1 + 2, by omega⟩, ⟨j.1 + 2, by omega⟩), by dsimp only; omega, by dsimp only; omega,
        by dsimp only; omega, by dsimp only; omega, hvij⟩)
    ⟨v₀, hv₀, hv0_out v₀ hv₀⟩
  -- Now prove membership in `W.rectVerts r_lo r_hi c_lo c_hi` for any `v ∈ I.D.wrapBase C`.
  intro v hv
  obtain ⟨hv_verts, hv_cl⟩ := Finset.mem_filter.mp hv
  -- First show `v` must lie in some ambient cell `W.ambient.cell r c`.
  have hex_rc : ∃ r c : Fin (m + 4), v ∈ W.ambient.cell r c := by
    by_contra hnone; push Not at hnone
    have hout_amb : ¬ Γ.InClosedInner C_amb v := hCamb_un v hv_verts hnone
    rcases hv_cl with hon | ⟨_, _, x, hlabx, hinx⟩
    · obtain ⟨i, j, _, _, _, _, hvij⟩ := hC_box v hon
      exact hnone ⟨i.1 + 2, by omega⟩ ⟨j.1 + 2, by omega⟩ hvij
    · exact Γ.not_insideFlag_of_not_inClosedInner hout_amb hlabx (hsub_amb x hinx)
  obtain ⟨r, c, hvrc⟩ := hex_rc
  have hrc_in : r_lo + 2 ≤ r.1 ∧ r.1 ≤ r_hi + 2 ∧ c_lo + 2 ≤ c.1 ∧ c.1 ≤ c_hi + 2 := by
    by_contra hnot
    exact hOut_amb (r, c) (by dsimp only; omega) v hvrc hv_cl
  refine (W.mem_rectVerts_iff r_lo r_hi c_lo c_hi v).mpr
    ⟨⟨r.1 - 2, by omega⟩, ⟨c.1 - 2, by omega⟩, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega, by dsimp only; omega, ?_⟩
  dsimp only [Workspace.cell]
  have hr_eq : (⟨r.1 - 2 + 2, by omega⟩ : Fin (m + 4)) = r := Fin.ext (by dsimp only; omega)
  have hc_eq : (⟨c.1 - 2 + 2, by omega⟩ : Fin (m + 4)) = c := Fin.ext (by dsimp only; omega)
  rwa [hr_eq, hc_eq]

/-- Wrap a workspace rectangle `[r_lo, r_hi] × [c_lo, c_hi]` by `s + 1` concentric cycles inside
the expanded rectangle `[r_lo - (s + 1), r_hi + (s + 1)] × [c_lo - (s + 1), c_hi + (s + 1)]`. -/
private theorem wrapRect (I : FlpszInstance) {m : ℕ} (W : Workspace I.D.plane m) (s : ℕ)
    (r_lo r_hi c_lo c_hi : ℕ)
    (hr_le : r_lo ≤ r_hi) (hc_le : c_lo ≤ c_hi)
    (hr_lo_ge : s + 1 ≤ r_lo) (hr_hi_lt : r_hi + s + 1 < m)
    (hc_lo_ge : s + 1 ≤ c_lo) (hc_hi_lt : c_hi + s + 1 < m) :
    ∃ C : Fin (s + 1) → List (Fin I.D.plane.map.F),
      I.D.plane.IsConcentric s C ∧
      (∀ z ∈ W.rectVerts r_lo r_hi c_lo c_hi, I.D.plane.InStrictInner (C ⟨0, Nat.zero_lt_succ s⟩) z) ∧
      (∀ k : Fin (s + 1), ∀ v, I.D.plane.OnCycleVert (C k) v →
        v ∈ W.rectVerts (r_lo - (s + 1)) (r_hi + s + 1) (c_lo - (s + 1)) (c_hi + s + 1)) ∧
      I.D.wrapBase (C ⟨s, by omega⟩) ⊆
        W.rectVerts (r_lo - (s + 1)) (r_hi + s + 1) (c_lo - (s + 1)) (c_hi + s + 1) := by
  let r₁ : Fin (s + 1) → Fin m := fun k => ⟨r_lo - 1 - k.1, by omega⟩
  let r₂ : Fin (s + 1) → Fin m := fun k => ⟨r_hi + 1 + k.1, by omega⟩
  let c₁ : Fin (s + 1) → Fin m := fun k => ⟨c_lo - 1 - k.1, by omega⟩
  let c₂ : Fin (s + 1) → Fin m := fun k => ⟨c_hi + 1 + k.1, by omega⟩
  obtain ⟨C, hconc, hOn, hIn, hOut, hUn⟩ :=
    W.exists_concentric_of_nested_rects s r₁ r₂ c₁ c₂
      (by dsimp only [r₁, r₂]; omega) (by dsimp only [c₁, c₂]; omega)
      (fun k hk => by dsimp only [r₁, r₂, c₁, c₂]; omega)
  refine ⟨C, hconc, ?_, ?_, ?_⟩
  · intro z hz
    rcases (W.mem_rectVerts_iff r_lo r_hi c_lo c_hi z).mp hz with ⟨i, j, h1, h2, h3, h4, hzij⟩
    exact hIn i j (by dsimp only [r₁]; omega) (by dsimp only [r₂]; omega)
      (by dsimp only [c₁]; omega) (by dsimp only [c₂]; omega) z hzij
  · intro k v hv
    rcases hOn k v hv with ⟨i, j, h1, h2, h3, h4, hvij⟩
    refine (W.mem_rectVerts_iff _ _ _ _ v).mpr ⟨i, j, ?_, ?_, ?_, ?_, hvij⟩ <;>
      dsimp only [r₁, r₂, c₁, c₂] at h1 h2 h3 h4 <;> omega
  · intro v hv
    obtain ⟨hv_verts, hv_cl⟩ := Finset.mem_filter.mp hv
    have hvW : v ∈ W.verts := by
      by_contra hnotW; exact hUn v hv_verts hnotW hv_cl
    rcases (W.mem_verts_iff v).mp hvW with ⟨i, j, hvij⟩
    have hbounds : r_lo - (s + 1) ≤ i.1 ∧ i.1 ≤ r_hi + s + 1 ∧
        c_lo - (s + 1) ≤ j.1 ∧ j.1 ≤ c_hi + s + 1 := by
      by_contra hnot
      have hO : i.1 < (r₁ ⟨s, by omega⟩).1 ∨ (r₂ ⟨s, by omega⟩).1 < i.1 ∨
          j.1 < (c₁ ⟨s, by omega⟩).1 ∨ (c₂ ⟨s, by omega⟩).1 < j.1 := by
        dsimp only [r₁, r₂, c₁, c₂]; omega
      exact hOut i j hO v hvij hv_cl
    exact (W.mem_rectVerts_iff _ _ _ _ v).mpr ⟨i, j, hbounds.1, hbounds.2.1, hbounds.2.2.1, hbounds.2.2.2, hvij⟩

private theorem deleteVerts_adj_le (G : RootedGraph) (Z : Finset ℕ) :
    (G.deleteVerts Z).graph.adj ≤ G.graph.adj :=
  (G.graph.deleteVerts_le Z).2

/-- Lift a `RootedTopoMinor H (G.deleteVerts Z)` back to `G` with exposed fields so realization
vertices and edges are immediately equal. -/
private def liftFromDeleteVerts {H G : RootedGraph} {Z : Finset ℕ}
    (M : RootedTopoMinor H (G.deleteVerts Z)) : RootedTopoMinor H G where
  phi := M.phi
  phi_maps h hh := (FinSimpleGraph.mem_deleteVerts_verts.mp (M.phi_maps h hh)).1
  phi_inj := M.phi_inj
  phi_roots h hh := ⟨(Finset.mem_sdiff.mp (M.phi_roots h hh).1).1, (M.phi_roots h hh).2⟩
  varphi u v hlt hadj := (M.varphi u v hlt hadj).map (SimpleGraph.Hom.ofLE (deleteVerts_adj_le G Z))
  varphi_isPath u v hlt hadj := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
    simpa using (M.varphi_isPath u v hlt hadj).support_nodup
  intern_avoid_branch u v hlt hadj h hh := by
    rw [SimpleGraph.Walk.support_map]; simpa using M.intern_avoid_branch u v hlt hadj h hh
  intern_disjoint u₁ v₁ h1 ha1 u₂ v₂ h2 ha2 hne x := by
    rw [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_map]
    simpa using M.intern_disjoint u₁ v₁ h1 ha1 u₂ v₂ h2 ha2 hne x

private theorem liftFromDeleteVerts_verts {H G : RootedGraph} {Z : Finset ℕ}
    (M : RootedTopoMinor H (G.deleteVerts Z)) :
    (liftFromDeleteVerts M).realization.verts = M.realization.verts := by
  ext x
  have hfn : (SimpleGraph.Hom.ofLE (deleteVerts_adj_le G Z) : ℕ → ℕ) = id := rfl
  simp only [RootedTopoMinor.realization, RootedTopoMinor.terminals, liftFromDeleteVerts,
    Finset.mem_union, Finset.mem_biUnion, SimpleGraph.Walk.support_map, hfn, List.map_id]

private theorem liftFromDeleteVerts_adj {H G : RootedGraph} {Z : Finset ℕ}
    (M : RootedTopoMinor H (G.deleteVerts Z)) {u w : ℕ} :
    (liftFromDeleteVerts M).realization.adj.Adj u w ↔ M.realization.adj.Adj u w := by
  simp only [RootedTopoMinor.realization, liftFromDeleteVerts]
  constructor
  · rintro ⟨e, hp, he⟩
    rw [SimpleGraph.Walk.edges_map] at he
    have hmap : Sym2.map (SimpleGraph.Hom.ofLE (deleteVerts_adj_le G Z)) = id := by
      funext s; induction s using Sym2.ind with | _ a b => rfl
    rw [hmap, List.map_id] at he
    exact ⟨e, hp, he⟩
  · rintro ⟨e, hp, he⟩
    refine ⟨e, hp, ?_⟩
    rw [SimpleGraph.Walk.edges_map]
    have hmap : Sym2.map (SimpleGraph.Hom.ofLE (deleteVerts_adj_le G Z)) = id := by
      funext s; induction s using Sym2.ind with | _ a b => rfl
    rw [hmap, List.map_id]
    exact he

/-- Every walk edge of `M'.varphi e` is an edge of `M'.realization`. -/
private theorem mem_edges_realization_of_varphi {H G : RootedGraph}
    (M' : RootedTopoMinor H G) {e : ℕ × ℕ} (hp : e.1 < e.2 ∧ H.graph.adj.Adj e.1 e.2)
    {x y : ℕ} (he : s(x, y) ∈ (M'.varphi e.1 e.2 hp.1 hp.2).edges) :
    M'.realization.adj.Adj x y :=
  ⟨e, hp, he⟩

/-- Extract `k` distinct elements from a finset `s` of cardinality `≥ k`. -/
private theorem exists_inj_of_card_ge {α : Type*} {s : Finset α} {k : ℕ} (hk : k ≤ s.card) :
    ∃ f : Fin k → α, Function.Injective f ∧ ∀ i, f i ∈ s := by
  obtain ⟨L, hL_nd, hL_mem⟩ := Finset.exists_list_nodup_eq s
  have hlen : k ≤ L.length := by
    have hc : s.card = L.length := by
      rw [← hL_mem, List.toFinset_card_of_nodup hL_nd]
    omega
  refine ⟨fun i => L[i.1]'(by omega), ?_, ?_⟩
  · intro i j heq
    have hinj := List.nodup_iff_injective_getElem.mp hL_nd
    exact Fin.ext (Fin.mk.inj (hinj (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) heq))
  · intro i
    rw [← hL_mem, List.mem_toFinset]
    exact List.getElem_mem _

end Helpers

/-! ## Part 2: Four Crossing Bands and Main Proof of Lemma 11.3 -/

namespace FlpszInstance

/-- Band index `0, 1, 2, 3` for the four crossing column bands:
- `0`: `(exterior, left)`  → columns `(q - 1 - ℓ - d₁) + 1 + 2 * m`
- `1`: `(interior, left)`  → columns `(q - 1 - ℓ + d₂) + 1 + 2 * m`
- `2`: `(exterior, right)` → columns `(q + ℓ + d₂) + 1 + 2 * m`
- `3`: `(interior, right)` → columns `(q + ℓ - d₁) + 1 + 2 * m` -/
private def bandColStart (q ℓ d₁ d₂ : ℕ) (side : Workspace.SegmentSide)
    (y : Workspace.Quadrant) : ℕ :=
  match side, y with
  | .exterior, .upLeft | .exterior, .downLeft => q - 1 - ℓ - d₁ + 1
  | .interior, .upLeft | .interior, .downLeft => q - 1 - ℓ + d₂ + 1
  | .exterior, .upRight | .exterior, .downRight => q + ℓ + d₂ + 1
  | .interior, .upRight | .interior, .downRight => q + ℓ - d₁ + 1

private def bandRowLo (q ℓ d₁ α : ℕ) (y : Workspace.Quadrant) : ℕ :=
  match y with
  | .upLeft | .upRight => q - ℓ + d₁
  | .downLeft | .downRight => q + ℓ - d₁ - α

private def bandRowHi (q ℓ d₁ α : ℕ) (y : Workspace.Quadrant) : ℕ :=
  match y with
  | .upLeft | .upRight => q - ℓ + d₁ + α - 1
  | .downLeft | .downRight => q + ℓ - d₁ - 1

private theorem bandCol_disj {q ℓ d₁ d₂ r : ℕ}
    (hℓd : ℓ + d₁ < q) (hd₁ℓ : d₁ < ℓ) (hd₂d₁ : d₂ < d₁) (hr_gap : 4 * r + 7 < d₁ - d₂)
    (side side' : Workspace.SegmentSide) (y y' : Workspace.Quadrant)
    (hne : bandColStart q ℓ d₁ d₂ side' y' ≠ bandColStart q ℓ d₁ d₂ side y)
    (c : ℕ) (m' : Fin (2 * r + 4))
    (hc1 : bandColStart q ℓ d₁ d₂ side y < c)
    (hc2 : c < bandColStart q ℓ d₁ d₂ side y + 2 * (2 * r + 3)) :
    c ≠ bandColStart q ℓ d₁ d₂ side' y' + 2 * m'.1 := by
  have hband : ∀ s qd,
      (bandColStart q ℓ d₁ d₂ s qd = q - 1 - ℓ - d₁ + 1) ∨
      (bandColStart q ℓ d₁ d₂ s qd = q - 1 - ℓ + d₂ + 1) ∨
      (bandColStart q ℓ d₁ d₂ s qd = q + ℓ - d₁ + 1) ∨
      (bandColStart q ℓ d₁ d₂ s qd = q + ℓ + d₂ + 1) := by
    intro s qd; cases s <;> cases qd <;> dsimp only [bandColStart] <;> simp
  rcases hband side y with h1 | h1 | h1 | h1 <;>
    rcases hband side' y' with h2 | h2 | h2 | h2 <;>
    rw [h1] at hne hc1 hc2 <;> rw [h2] at hne ⊢ <;> omega

private theorem bandBox_frameIdx {q ℓ d d₁ d₂ α r : ℕ}
    (hℓd : ℓ + d < q) (hd₂d₁ : d₂ < d₁) (hd₁α : d₁ + α < d) (hdℓ : d < ℓ)
    (hr_gap : 4 * r + 7 < d₁ - d₂)
    (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    (i j' : Fin (2 * q))
    (h1 : bandRowLo q ℓ d₁ α y ≤ i.1) (h2 : i.1 ≤ bandRowHi q ℓ d₁ α y)
    (h3 : bandColStart q ℓ d₁ d₂ side y ≤ j'.1)
    (h4 : j'.1 ≤ bandColStart q ℓ d₁ d₂ side y + 2 * (2 * r + 3)) :
    ℓ - d ≤ frameIdx q i j' ∧ frameIdx q i j' ≤ ℓ + d := by
  dsimp only [frameIdx]
  cases side <;> cases y <;>
    dsimp only [bandRowLo, bandRowHi, bandColStart] at h1 h2 h3 h4 <;>
    split_ifs <;> constructor <;> omega

/-- Given a crossing segment `(e, st, en)` of an `(ℓ, d₁)`-terminal-free and `(ℓ, d₁, α)`-vacant
witness `M`, its strictly internal subpath `walkSlice w (st + 1) (en - 1)` lifts to a simple path
`Q` in `I.D.plane` staying in rows `[bandRowLo, bandRowHi]`, hitting `Pcol (jCol 0)` and
`Pcol (jCol (2 * r + 3))`, with all vertices in `M.realization.verts`. -/
private theorem crossingSeg_internal_walk (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) (ℓ d₁ d₂ α r : ℕ)
    (hℓd₁ : ℓ + d₁ < q) (hd₂d₁ : d₂ < d₁) (hd₁α : d₁ + α < ℓ)
    {H : RootedGraph} {M : RootedTopoMinor H I.G}
    (htf : I.IsWitnessTermFree W ℓ d₁ M) (hvac : I.IsWitnessVacant W ℓ d₁ α M)
    (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    (jCol : Fin (2 * r + 4) → Fin (2 * q))
    (hj_range : ∀ m : Fin (2 * r + 4),
      match side, y with
      | .exterior, .upLeft | .exterior, .downLeft => q - 1 - ℓ - d₁ < (jCol m).1 ∧ (jCol m).1 < q - 1 - ℓ - d₂
      | .interior, .upLeft | .interior, .downLeft => q - 1 - ℓ + d₂ < (jCol m).1 ∧ (jCol m).1 < q - 1 - ℓ + d₁
      | .exterior, .upRight | .exterior, .downRight => q + ℓ + d₂ < (jCol m).1 ∧ (jCol m).1 < q + ℓ + d₁
      | .interior, .upRight | .interior, .downRight => q + ℓ - d₁ < (jCol m).1 ∧ (jCol m).1 < q + ℓ - d₂)
    {uCol vCol : Fin (2 * q) → ℕ}
    (Pcol : ∀ j : Fin (2 * q), I.D.plane.adj.Walk (uCol j) (vCol j))
    (hPcol : ∀ j : Fin (2 * q), W.IsOrientedColumn (by omega : 0 < 2 * q) j (Pcol j))
    (e : ℕ × ℕ) (st en : ℕ)
    (hcross : I.IsCrossingSeg W ℓ d₁ d₂ side y (I.repWitness M) e st en) :
    ∃ (u v : ℕ) (Q : I.D.plane.adj.Walk u v),
      Q.IsPath ∧
      (∀ x ∈ Q.support,
        ∃ (hp : e.1 < e.2 ∧ H.graph.adj.Adj e.1 e.2)
          (k : ℕ) (hk : k ≤ ((I.repWitness M).varphi e.1 e.2 hp.1 hp.2).length),
          st < k ∧ k < en ∧
          ((I.repWitness M).varphi e.1 e.2 hp.1 hp.2).support[k]'(by
            rw [SimpleGraph.Walk.length_support]; omega) = x) ∧
      (∀ x ∈ Q.support, ∃ rw cl : Fin (2 * q),
        bandRowLo q ℓ d₁ α y ≤ rw.1 ∧ rw.1 ≤ bandRowHi q ℓ d₁ α y ∧ x ∈ W.cell rw cl) ∧
      (∃ x ∈ Q.support, x ∈ (Pcol (jCol ⟨0, by omega⟩)).support) ∧
      (∃ x ∈ Q.support, x ∈ (Pcol (jCol ⟨2 * r + 3, by omega⟩)).support) ∧
      (∀ x ∈ Q.support, x ∈ M.realization.verts) := by
  let M' := I.repWitness M
  have ⟨⟨hp, hab, hb, _, ha_end, hb_end, _, hintern⟩, ⟨_, _, hquad⟩, _⟩ := hcross
  set w := M'.varphi e.1 e.2 hp.1 hp.2
  have hhit_strict : ∀ m : Fin (2 * r + 4),
      ∃ (k : ℕ) (hk : k ≤ w.length), st < k ∧ k < en ∧
        w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ (Pcol (jCol m)).support := by
    intro m
    obtain ⟨hp', k, hk, h1, h2, hmemP⟩ :=
      lemma_11_1 I W ℓ d₁ d₂ α hℓd₁ hd₂d₁ hd₁α htf hvac
        side y hcross (jCol m) (Pcol (jCol m)) (hPcol (jCol m))
        (by cases side <;> cases y <;> exact hj_range m)
    have hkne : ∀ idx (hidx : idx ≤ w.length),
        w.support[idx]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ - d₁) ∪ W.frameVerts (ℓ + d₁) →
        w.support[idx]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ (Pcol (jCol m)).support := by
      intro idx hidx hend hPmem
      obtain ⟨ri, hri⟩ := (hPcol (jCol m)).1.2.1 _ hPmem
      have hvM' : w.support[idx]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ M'.realization.verts := by
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, ?_, ?_⟩)
        · simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨(H.graph.adj_verts e.1 e.2 hp.2).1, (H.graph.adj_verts e.1 e.2 hp.2).2⟩, hp⟩
        · rw [dite_eq_left_of_eq_true (eq_true hp), List.mem_toFinset]; exact List.getElem_mem _
      have hband_idx : ∃ t, ℓ - d₁ ≤ t ∧ t ≤ ℓ + d₁ ∧ Workspace.inFrame q t ri (jCol m) := by
        rcases Finset.mem_union.mp hend with hlo | hhi
        · rcases (W.mem_frameVerts_iff _ _).mp hlo with ⟨r', c', hfr', hrc'⟩
          have heq : (ri, jCol m) = (r', c') := by
            by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hri hrc'
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨ℓ - d₁, le_refl _, by omega, hfr'⟩
        · rcases (W.mem_frameVerts_iff _ _).mp hhi with ⟨r', c', hfr', hrc'⟩
          have heq : (ri, jCol m) = (r', c') := by
            by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hri hrc'
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨ℓ + d₁, by omega, le_refl _, hfr'⟩
      have hvac_ri := hvac _ hvM' ri (jCol m) hband_idx hri
      rcases Finset.mem_union.mp hend with hlo | hhi
      · rcases (W.mem_frameVerts_iff _ _).mp hlo with ⟨r', c', hfr', hrc'⟩
        have heq : (ri, jCol m) = (r', c') := by
          by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hri hrc'
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have hcol := frame_col_of_vacantRow (le_refl _) (by omega) hℓd₁ hd₁α hfr' hvac_ri
        have hjr := hj_range m
        cases side <;> cases y <;> rcases hcol with ⟨_, heq'⟩ | ⟨_, heq'⟩ <;> omega
      · rcases (W.mem_frameVerts_iff _ _).mp hhi with ⟨r', c', hfr', hrc'⟩
        have heq : (ri, jCol m) = (r', c') := by
          by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hri hrc'
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have hcol := frame_col_of_vacantRow (by omega) (le_refl _) hℓd₁ hd₁α hfr' hvac_ri
        have hjr := hj_range m
        cases side <;> cases y <;> rcases hcol with ⟨_, heq'⟩ | ⟨_, heq'⟩ <;> omega
    have hne_st : k ≠ st := fun h => by subst h; exact hkne k (by omega) ha_end hmemP
    have hne_en : k ≠ en := fun h => by subst h; exact hkne k hb hb_end hmemP
    exact ⟨k, hk, by omega, by omega, hmemP⟩
  obtain ⟨k0, hk0, hst_k0, hk0_en, hk0_P⟩ := hhit_strict ⟨0, by omega⟩
  obtain ⟨kL, hkL, hst_kL, hkL_en, hkL_P⟩ := hhit_strict ⟨2 * r + 3, by omega⟩
  have hst1_le : st + 1 ≤ en - 1 := by omega
  let sl := walkSlice w (st + 1) (en - 1) hst1_le (by omega)
  have hsl_band : ∀ x ∈ sl.2.2.support, x ∈ W.frameBandVerts ℓ d₁ := by
    intro x hx
    obtain ⟨k, hk, h1, h2, rfl⟩ := (mem_walkSlice_support_iff w (st + 1) (en - 1) hst1_le (by omega) x).mp hx
    rcases (W.mem_strictBandVerts_iff ℓ d₁ _).mp (hintern k hk (by omega) (by omega)) with ⟨t, ht1, ht2, hvt⟩
    exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨t, by omega, by omega, hvt⟩
  have hsl_edges : ∀ x y', s(x, y') ∈ sl.2.2.edges → M'.realization.adj.Adj x y' := fun x y' he =>
    mem_edges_realization_of_varphi M' hp (walkSlice_edges_subset w (st + 1) (en - 1) hst1_le (by omega) _ he)
  obtain ⟨Q, hQ_supp⟩ := walk_in_plane_of_band I W ℓ d₁ htf sl.2.2 hsl_band hsl_edges
  have hQ_path : Q.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, hQ_supp]
    exact (walkSlice_isPath w (st + 1) (en - 1) hst1_le (by omega) (M'.varphi_isPath e.1 e.2 hp.1 hp.2)).support_nodup
  refine ⟨sl.1, sl.2.1, Q, hQ_path, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hQ_supp] at hx
    obtain ⟨k, hk, h1, h2, rfl⟩ := (mem_walkSlice_support_iff w (st + 1) (en - 1) hst1_le (by omega) x).mp hx
    exact ⟨hp, k, hk, by omega, by omega, rfl⟩
  · intro x hx
    rw [hQ_supp] at hx
    obtain ⟨k, hk, h1, h2, rfl⟩ := (mem_walkSlice_support_iff w (st + 1) (en - 1) hst1_le (by omega) x).mp hx
    obtain ⟨rw, cl, hq_rw, hcell⟩ := hquad k hk (by omega) (by omega)
    have hstr_k := hintern k hk (by omega) (by omega)
    rcases (W.mem_strictBandVerts_iff ℓ d₁ _).mp hstr_k with ⟨t, ht1, ht2, hvt⟩
    rcases (W.mem_frameVerts_iff t _).mp hvt with ⟨rw', cl', hfr', hcell'⟩
    have heq : (rw, cl) = (rw', cl') := by
      by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hcell hcell'
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    have hvM' : w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ M'.realization.verts := by
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, ?_, ?_⟩)
      · simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨(H.graph.adj_verts e.1 e.2 hp.2).1, (H.graph.adj_verts e.1 e.2 hp.2).2⟩, hp⟩
      · rw [dite_eq_left_of_eq_true (eq_true hp), List.mem_toFinset]; exact List.getElem_mem _
    have hvac_k := hvac _ hvM' rw cl ⟨t, by omega, by omega, hfr'⟩ hcell
    dsimp only [Workspace.vacantRow] at hvac_k
    dsimp only [Workspace.inQuadrant] at hq_rw
    cases y <;> dsimp only [bandRowLo, bandRowHi] <;> exact ⟨rw, cl, by omega, by omega, hcell⟩
  · refine ⟨w.support[k0]'(by rw [SimpleGraph.Walk.length_support]; omega), ?_, hk0_P⟩
    rw [hQ_supp]
    exact (mem_walkSlice_support_iff w (st + 1) (en - 1) hst1_le (by omega) _).mpr ⟨k0, hk0, by omega, by omega, rfl⟩
  · refine ⟨w.support[kL]'(by rw [SimpleGraph.Walk.length_support]; omega), ?_, hkL_P⟩
    rw [hQ_supp]
    exact (mem_walkSlice_support_iff w (st + 1) (en - 1) hst1_le (by omega) _).mpr ⟨kL, hkL, by omega, by omega, rfl⟩
  · intro x hx
    rw [hQ_supp] at hx
    have hxG0 : x ∈ I.D.G0.verts := by
      rw [I.D.G0_verts_eq]; exact W.verts_sub (W.frameBandVerts_sub_verts ℓ d₁ (hsl_band x hx))
    rw [← I.repWitness_mem_G0_iff M hxG0]
    obtain ⟨k, hk, _, _, rfl⟩ := (mem_walkSlice_support_iff w (st + 1) (en - 1) hst1_le (by omega) x).mp hx
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, ?_, ?_⟩)
    · simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨(H.graph.adj_verts e.1 e.2 hp.2).1, (H.graph.adj_verts e.1 e.2 hp.2).2⟩, hp⟩
    · rw [dite_eq_left_of_eq_true (eq_true hp), List.mem_toFinset]; exact List.getElem_mem _

/-- **Lemma 11.3** (`[FLPSZ, Lemma 11.3]`, `lem:fewCrossingsFrame`, p. 57):
Let `W` be a `2q`-workspace in `I.D.plane`, `r = h (2 * (I.δ_star + I.t)) + 1`, and suppose
`ℓ + d < q`, `d₂ < d₁`, `d₁ + α < d < ℓ`, `r < α`, `r < d - d₁`, and
`24 * (r + 1) < 2 * β < d₁ - d₂ - 1`.
If `S` is an `(ℓ, d)`-terminal-free folio solution, then there exists an `(ℓ, d₁)`-terminal-free,
`(ℓ, d₁, α)`-vacant folio solution `S'` with `(ℓ, d₁, d₂, β)`-few crossings, preserving all branch
vertices `phi` and all vertices and edges outside `I.extRegion (W.frameBandVerts ℓ d)`. -/
public theorem lemma_11_3 {h : ℕ → ℕ} (hProp92 : Proposition92Statement h)
    (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ d d₁ d₂ α β : ℕ)
    (hℓd : ℓ + d < q) (hd₂d₁ : d₂ < d₁) (hd₁α : d₁ + α < d) (hdℓ : d < ℓ)
    (hr_α : h (2 * (I.δ_star + I.t)) + 1 < α)
    (_hr_dd₁ : h (2 * (I.δ_star + I.t)) + 1 < d - d₁)
    (hβ_hi : 2 * β < d₁ - d₂ - 1)
    (hβ_lo : 24 * (h (2 * (I.δ_star + I.t)) + 2) < 2 * β)
    (S : FolioSolution I) (htf : I.IsTermFree W ℓ d S) :
    ∃ S' : FolioSolution I,
      I.IsTermFree W ℓ d₁ S' ∧
      I.IsVacant W ℓ d₁ α S' ∧
      I.HasFewCrossings W ℓ d₁ d₂ β S' ∧
      (∀ H (hH : InDeltaFolio I.δ_star I.G H),
        (S' H hH).phi = (S H hH).phi ∧
        (∀ x ∈ (S' H hH).realization.verts,
          x ∉ I.extRegion (W.frameBandVerts ℓ d) → x ∈ (S H hH).realization.verts) ∧
        (∀ u w, (S' H hH).realization.adj.Adj u w →
          ¬ (u ∈ I.extRegion (W.frameBandVerts ℓ d) ∧ w ∈ I.extRegion (W.frameBandVerts ℓ d)) →
          (S H hH).realization.adj.Adj u w)) := by
  let r : ℕ := h (2 * (I.δ_star + I.t)) + 1
  have hr_pos : 2 ≤ r := by have := hProp92.1 (2 * (I.δ_star + I.t)); dsimp only [r]; omega
  have h2q_pos : 0 < 2 * q := by omega
  have h2q_ge3 : 3 ≤ 2 * q := by omega
  -- Step 1: Fix a `j`-oriented column `P_col j` for every `j : Fin (2 * q)`.
  have hex_P : ∀ j : Fin (2 * q), ∃ (u v : ℕ) (P : I.D.plane.adj.Walk u v), W.IsOrientedColumn h2q_pos j P :=
    fun j => W.exists_isOrientedColumn h2q_pos j
  obtain ⟨uCol, vCol, Pcol, hPcol⟩ :
      ∃ (uCol vCol : Fin (2 * q) → ℕ) (Pcol : ∀ j : Fin (2 * q), I.D.plane.adj.Walk (uCol j) (vCol j)),
        ∀ j : Fin (2 * q), W.IsOrientedColumn h2q_pos j (Pcol j) :=
    ⟨fun j => (hex_P j).choose, fun j => (hex_P j).choose_spec.choose,
      fun j => (hex_P j).choose_spec.choose_spec.choose,
      fun j => (hex_P j).choose_spec.choose_spec.choose_spec⟩
  -- The set of all alternate column indices across all 4 crossing bands.
  let colOf (side : Workspace.SegmentSide) (y : Workspace.Quadrant) (m : Fin (2 * r + 4)) : Fin (2 * q) :=
    ⟨bandColStart q ℓ d₁ d₂ side y + 2 * m.1, by
      dsimp only [bandColStart]; cases side <;> cases y <;> dsimp only [r] at * <;> omega⟩
  let P_union : Set ℕ :=
    {v | ∃ (side : Workspace.SegmentSide) (y : Workspace.Quadrant) (m : Fin (2 * r + 4)),
      v ∈ (Pcol (colOf side y m)).support}
  -- Step 2: Define the 4 non-vacant rectangles `𝒜₁, 𝒜₂, 𝒜₃, 𝒜₄` and wrap each with margin `r + 1`.
  let U₁ := W.rectVerts (q - 1 - ℓ - d₁) (q - 1 - ℓ + d₁) (q - 1 - ℓ - d₁) (q + ℓ + d₁)
  let U₂ := W.rectVerts (q + ℓ - d₁) (q + ℓ + d₁) (q - 1 - ℓ - d₁) (q + ℓ + d₁)
  let U₃ := W.rectVerts (q - ℓ + d₁ + α) (q + ℓ - d₁ - α - 1) (q - 1 - ℓ - d₁) (q - 1 - ℓ + d₁)
  let U₄ := W.rectVerts (q - ℓ + d₁ + α) (q + ℓ - d₁ - α - 1) (q + ℓ - d₁) (q + ℓ + d₁)
  let U_init := U₁ ∪ U₂ ∪ U₃ ∪ U₄
  obtain ⟨C₁, hC₁_conc, hC₁_in, hC₁_on, hC₁_base⟩ :=
    wrapRect I W r (q - 1 - ℓ - d₁) (q - 1 - ℓ + d₁) (q - 1 - ℓ - d₁) (q + ℓ + d₁)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨C₂, hC₂_conc, hC₂_in, hC₂_on, hC₂_base⟩ :=
    wrapRect I W r (q + ℓ - d₁) (q + ℓ + d₁) (q - 1 - ℓ - d₁) (q + ℓ + d₁)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨C₃, hC₃_conc, hC₃_in, hC₃_on, hC₃_base⟩ :=
    wrapRect I W r (q - ℓ + d₁ + α) (q + ℓ - d₁ - α - 1) (q - 1 - ℓ - d₁) (q - 1 - ℓ + d₁)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨C₄, hC₄_conc, hC₄_in, hC₄_on, hC₄_base⟩ :=
    wrapRect I W r (q - ℓ + d₁ + α) (q + ℓ - d₁ - α - 1) (q + ℓ - d₁) (q + ℓ + d₁)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  -- Helper: disjointness of `rectVerts` when row or column ranges are disjoint.
  have hrect_disj : ∀ r1 r2 c1 c2 r1' r2' c1' c2',
      (r2 < r1' ∨ r2' < r1 ∨ c2 < c1' ∨ c2' < c1) →
      ∀ v, v ∈ W.rectVerts r1 r2 c1 c2 → v ∉ W.rectVerts r1' r2' c1' c2' := by
    intro r1 r2 c1 c2 r1' r2' c1' c2' hgap v hv1 hv2
    rcases (W.mem_rectVerts_iff r1 r2 c1 c2 v).mp hv1 with ⟨i1, j1, a1, a2, a3, a4, h1⟩
    rcases (W.mem_rectVerts_iff r1' r2' c1' c2' v).mp hv2 with ⟨i2, j2, b1, b2, b3, b4, h2⟩
    have hne : (i1, j1) ≠ (i2, j2) := by
      intro heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; omega
    exact Finset.disjoint_left.mp (W.cell_disj i1 j1 i2 j2 hne) h1 h2
  -- Helper: all 4 expanded wrap boxes `ℬ₁..ℬ₄` lie inside `W.frameBandVerts ℓ d`.
  have hB₁_band : W.rectVerts (q - 1 - ℓ - d₁ - (r + 1)) (q - 1 - ℓ + d₁ + r + 1)
      (q - 1 - ℓ - d₁ - (r + 1)) (q + ℓ + d₁ + r + 1) ⊆ W.frameBandVerts ℓ d := by
    intro v hv
    rcases (W.mem_rectVerts_iff _ _ _ _ v).mp hv with ⟨i, j, h1, h2, h3, h4, hvij⟩
    refine mem_frameBandVerts_of_cell W hvij ?_ ?_
    · dsimp only [frameIdx]; split_ifs <;> omega
    · dsimp only [frameIdx]; split_ifs <;> omega
  have hB₂_band : W.rectVerts (q + ℓ - d₁ - (r + 1)) (q + ℓ + d₁ + r + 1)
      (q - 1 - ℓ - d₁ - (r + 1)) (q + ℓ + d₁ + r + 1) ⊆ W.frameBandVerts ℓ d := by
    intro v hv
    rcases (W.mem_rectVerts_iff _ _ _ _ v).mp hv with ⟨i, j, h1, h2, h3, h4, hvij⟩
    refine mem_frameBandVerts_of_cell W hvij ?_ ?_
    · dsimp only [frameIdx]; split_ifs <;> omega
    · dsimp only [frameIdx]; split_ifs <;> omega
  have hB₃_band : W.rectVerts (q - ℓ + d₁ + α - (r + 1)) (q + ℓ - d₁ - α - 1 + r + 1)
      (q - 1 - ℓ - d₁ - (r + 1)) (q - 1 - ℓ + d₁ + r + 1) ⊆ W.frameBandVerts ℓ d := by
    intro v hv
    rcases (W.mem_rectVerts_iff _ _ _ _ v).mp hv with ⟨i, j, h1, h2, h3, h4, hvij⟩
    refine mem_frameBandVerts_of_cell W hvij ?_ ?_
    · dsimp only [frameIdx]; split_ifs <;> omega
    · dsimp only [frameIdx]; split_ifs <;> omega
  have hB₄_band : W.rectVerts (q - ℓ + d₁ + α - (r + 1)) (q + ℓ - d₁ - α - 1 + r + 1)
      (q + ℓ - d₁ - (r + 1)) (q + ℓ + d₁ + r + 1) ⊆ W.frameBandVerts ℓ d := by
    intro v hv
    rcases (W.mem_rectVerts_iff _ _ _ _ v).mp hv with ⟨i, j, h1, h2, h3, h4, hvij⟩
    refine mem_frameBandVerts_of_cell W hvij ?_ ?_
    · dsimp only [frameIdx]; split_ifs <;> omega
    · dsimp only [frameIdx]; split_ifs <;> omega
  -- Step 3: Good wrapped sequences and existence of a maximal one!
  let GoodSeq (seq : List (Finset ℕ × (Fin (r + 1) → List (Fin I.D.plane.map.F)))) : Prop :=
    IsWrappedSeq I.D r seq ∧
    U_init ⊆ wrapSeqVerts seq ∧
    wrapSeqVerts seq ⊆ W.verts ∧
    wrapSeqRegion I.D seq ⊆ I.extRegion (W.frameBandVerts ℓ d) ∧
    (∀ (i : Fin seq.length), ∀ z ∈ (seq[i]).1, z ∈ U_init ∨ z ∉ P_union)
  let seq₀ : List (Finset ℕ × (Fin (r + 1) → List (Fin I.D.plane.map.F))) :=
    [(U₁, C₁), (U₂, C₂), (U₃, C₃), (U₄, C₄)]
  have hseq₀_good : GoodSeq seq₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro ⟨i, hi⟩
      have hi4 : i < 4 := hi
      refine ⟨?_, ?_, ?_⟩
      · rcases i with _ | _ | _ | _ | i
        · exact hC₁_conc
        · exact hC₂_conc
        · exact hC₃_conc
        · exact hC₄_conc
        · omega
      · rcases i with _ | _ | _ | _ | i
        · exact hC₁_in
        · exact hC₂_in
        · exact hC₃_in
        · exact hC₄_in
        · omega
      · intro ⟨j, hj⟩ hji z hz m hon
        have hj4 : j < 4 := hj
        dsimp only at hji
        rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j <;> try omega
        · exact hrect_disj _ _ _ _ _ _ _ _ (Or.inl (by dsimp only [r] at *; omega)) z hz (hC₂_on m z hon)
        · exact hrect_disj _ _ _ _ _ _ _ _ (Or.inl (by dsimp only [r] at *; omega)) z hz (hC₃_on m z hon)
        · exact hrect_disj _ _ _ _ _ _ _ _ (Or.inr (Or.inl (by dsimp only [r] at *; omega))) z hz (hC₃_on m z hon)
        · exact hrect_disj _ _ _ _ _ _ _ _ (Or.inl (by dsimp only [r] at *; omega)) z hz (hC₄_on m z hon)
        · exact hrect_disj _ _ _ _ _ _ _ _ (Or.inr (Or.inl (by dsimp only [r] at *; omega))) z hz (hC₄_on m z hon)
        · exact hrect_disj _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inl (by dsimp only [r] at *; omega)))) z hz (hC₄_on m z hon)
    · intro z hz
      simp only [U_init, Finset.mem_union] at hz
      rw [wrapSeqVerts, Finset.mem_biUnion]
      rcases hz with ((h1 | h2) | h3) | h4
      · exact ⟨⟨0, by dsimp only [seq₀, List.length]; omega⟩, Finset.mem_univ _, h1⟩
      · exact ⟨⟨1, by dsimp only [seq₀, List.length]; omega⟩, Finset.mem_univ _, h2⟩
      · exact ⟨⟨2, by dsimp only [seq₀, List.length]; omega⟩, Finset.mem_univ _, h3⟩
      · exact ⟨⟨3, by dsimp only [seq₀, List.length]; omega⟩, Finset.mem_univ _, h4⟩
    · intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨⟨i, hi⟩, _, hzi⟩
      have hi4 : i < 4 := hi
      rcases i with _ | _ | _ | _ | i
      · exact W.rectVerts_sub_verts _ _ _ _ hzi
      · exact W.rectVerts_sub_verts _ _ _ _ hzi
      · exact W.rectVerts_sub_verts _ _ _ _ hzi
      · exact W.rectVerts_sub_verts _ _ _ _ hzi
      · omega
    · intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨⟨i, hi⟩, _, hxi⟩
      have hi4 : i < 4 := hi
      rcases i with _ | _ | _ | _ | i
      · exact wrapRegion_sub_extRegion I (hC₁_base.trans hB₁_band) hxi
      · exact wrapRegion_sub_extRegion I (hC₂_base.trans hB₂_band) hxi
      · exact wrapRegion_sub_extRegion I (hC₃_base.trans hB₃_band) hxi
      · exact wrapRegion_sub_extRegion I (hC₄_base.trans hB₄_band) hxi
      · omega
    · intro ⟨i, hi⟩ z hz
      have hi4 : i < 4 := hi
      left
      simp only [U_init, Finset.mem_union]
      rcases i with _ | _ | _ | _ | i
      · exact Or.inl (Or.inl (Or.inl hz))
      · exact Or.inl (Or.inl (Or.inr hz))
      · exact Or.inl (Or.inr hz)
      · exact Or.inr hz
      · omega
  -- Downward induction on `W.verts.card - (wrapSeqVerts seq).card` produces a maximal `GoodSeq`.
  have hex_max : ∃ seq, GoodSeq seq ∧
      ∀ (v_star : ℕ) (C_new : Fin (r + 1) → List (Fin I.D.plane.map.F)),
        v_star ∈ W.verts → v_star ∉ wrapSeqVerts seq →
        ¬ GoodSeq (seq ++ [({v_star}, C_new)]) := by
    suffices hstep : ∀ k seq, GoodSeq seq → W.verts.card - (wrapSeqVerts seq).card ≤ k →
        ∃ seq', GoodSeq seq' ∧
          ∀ (v_star : ℕ) (C_new : Fin (r + 1) → List (Fin I.D.plane.map.F)),
            v_star ∈ W.verts → v_star ∉ wrapSeqVerts seq' →
            ¬ GoodSeq (seq' ++ [({v_star}, C_new)]) by
      exact hstep W.verts.card seq₀ hseq₀_good (Nat.sub_le _ _)
    intro k
    induction k with
    | zero =>
      intro seq hgood hle
      refine ⟨seq, hgood, fun v_star _ hvW hvNot _ => ?_⟩
      have hcard_le : (wrapSeqVerts seq).card ≤ W.verts.card := Finset.card_le_card hgood.2.2.1
      have hcard_eq : (wrapSeqVerts seq).card = W.verts.card := by omega
      have hveq : wrapSeqVerts seq = W.verts := Finset.eq_of_subset_of_card_le hgood.2.2.1 (le_of_eq hcard_eq.symm)
      exact hvNot (hveq ▸ hvW)
    | succ k ih =>
      intro seq hgood hle
      by_cases hex : ∃ (v_star : ℕ) (C_new : Fin (r + 1) → List (Fin I.D.plane.map.F)),
          v_star ∈ W.verts ∧ v_star ∉ wrapSeqVerts seq ∧ GoodSeq (seq ++ [({v_star}, C_new)])
      · obtain ⟨v_star, C_new, hvW, hvNot, hgood'⟩ := hex
        have hverts_eq : wrapSeqVerts (seq ++ [({v_star}, C_new)]) = insert v_star (wrapSeqVerts seq) := by
          ext z
          simp only [wrapSeqVerts, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨⟨i, hi⟩, hzi⟩
            have hi' : i < seq.length + 1 := by rw [List.length_append, List.length_singleton] at hi; exact hi
            by_cases hlt : i < seq.length
            · right
              have hzi' : z ∈ (seq ++ [({v_star}, C_new)])[i].1 := hzi
              rw [List.getElem_append_left hlt] at hzi'
              exact ⟨⟨i, hlt⟩, hzi'⟩
            · left
              have hieq : i = seq.length := by omega
              subst hieq
              have hzi' : z ∈ (seq ++ [({v_star}, C_new)])[seq.length].1 := hzi
              rw [List.getElem_append_right (le_refl _)] at hzi'
              simp only [Nat.sub_self, List.getElem_cons_zero, Finset.mem_singleton] at hzi'
              exact hzi'
          · rintro (rfl | ⟨⟨i, hi⟩, hzi⟩)
            · refine ⟨⟨seq.length, by rw [List.length_append, List.length_singleton]; omega⟩, ?_⟩
              change z ∈ ((seq ++ [({z}, C_new)])[seq.length]'(by rw [List.length_append, List.length_singleton]; omega)).1
              rw [List.getElem_append_right (le_refl _)]
              simp
            · refine ⟨⟨i, by rw [List.length_append, List.length_singleton]; omega⟩, ?_⟩
              change z ∈ ((seq ++ [({v_star}, C_new)])[i]'(by rw [List.length_append, List.length_singleton]; omega)).1
              rw [List.getElem_append_left hi]
              exact hzi
        have hcard_inc : (wrapSeqVerts (seq ++ [({v_star}, C_new)])).card = (wrapSeqVerts seq).card + 1 := by
          rw [hverts_eq, Finset.card_insert_of_notMem hvNot]
        have hcard_le' : (wrapSeqVerts (seq ++ [({v_star}, C_new)])).card ≤ W.verts.card :=
          Finset.card_le_card hgood'.2.2.1
        exact ih (seq ++ [({v_star}, C_new)]) hgood' (by omega)
      · push Not at hex
        exact ⟨seq, hgood, hex⟩
  obtain ⟨seq, ⟨hwrap, hUinit_sub, hZ_sub_W, hreg_sub, hZ_notP⟩, hmax⟩ := hex_max
  let Z := wrapSeqVerts seq
  let U_all := wrapSeqRegion I.D seq
  -- Step 4: Apply `corollary_9_2` to `seq`!
  have hcor := corollary_9_2 hProp92 I.A_card I.sep I.Bstar_verts I.B'_adj_le I.extra_in_C I.sep_eq_C I.norm
    seq hwrap (fun H hH => ⟨S H hH,
      fun x hx hxU => (htf H hH).1 x hx (hreg_sub hxU),
      fun a ha x hxU => (htf H hH).2 a ha x (hreg_sub hxU)⟩)
  -- Construct `S'` by rerouting every witness `S H hH` via `hcor.2` and lifting back to `G`.
  have hex_S' : ∀ H (hH : InDeltaFolio I.δ_star I.G H),
      ∃ M' : RootedTopoMinor H I.G,
        M'.phi = (S H hH).phi ∧
        (∀ z ∈ Z, z ∉ M'.realization.verts) ∧
        (∀ x ∈ M'.realization.verts, x ∉ U_all → x ∈ (S H hH).realization.verts) ∧
        (∀ u w, M'.realization.adj.Adj u w → ¬ (u ∈ U_all ∧ w ∈ U_all) → (S H hH).realization.adj.Adj u w) := by
    intro H hH
    obtain ⟨M_del, hphi, hnoZ, hVext, hEext⟩ := hcor.2 H (S H hH) hH.1
      (fun x hx hxU => (htf H hH).1 x hx (hreg_sub hxU))
      (fun a ha x hxU => (htf H hH).2 a ha x (hreg_sub hxU))
    refine ⟨liftFromDeleteVerts M_del, hphi, ?_, ?_, ?_⟩
    · intro z hz; rw [liftFromDeleteVerts_verts]; exact hnoZ z hz
    · intro x hx hxU; rw [liftFromDeleteVerts_verts] at hx; exact hVext x hx hxU
    · intro u w hadj hnot; rw [liftFromDeleteVerts_adj] at hadj; exact hEext u w hadj hnot
  let S' : FolioSolution I := fun H hH => (hex_S' H hH).choose
  have hS'_spec (H : RootedGraph) (hH : InDeltaFolio I.δ_star I.G H) := (hex_S' H hH).choose_spec
  -- Helper: `I.extRegion (W.frameBandVerts ℓ d)` is disjoint from `I.A`!
  have hA_not_ext : ∀ a ∈ I.A, a ∉ I.extRegion (W.frameBandVerts ℓ d) := by
    intro a ha haU
    have haB' : a ∈ I.B'.verts := by
      rcases (I.mem_extRegion_iff _ a).mp haU with haB | ⟨F, hF, _, haF⟩
      · have haP : a ∈ I.D.plane.verts := W.verts_sub (W.frameBandVerts_sub_verts ℓ d haB)
        rw [← I.D.G0_verts_eq] at haP
        exact I.Bstar_verts ▸ I.D.G0_sub.1 haP
      · exact I.Bstar_verts ▸ (I.D.flaps_sub F hF).1 haF
    have haGA : a ∈ (I.G.graph.deleteVerts I.A).verts := I.sep.2.1.1 haB'
    exact (FinSimpleGraph.mem_deleteVerts_verts.mp haGA).2 ha
  -- Helper: `W.frameBandVerts ℓ d₁ ⊆ W.frameBandVerts ℓ d` and `I.extRegion` is monotone.
  have hband_sub : W.frameBandVerts ℓ d₁ ⊆ W.frameBandVerts ℓ d := by
    intro v hv
    rcases (W.mem_frameBandVerts_iff ℓ d₁ v).mp hv with ⟨t, h1, h2, hvt⟩
    exact (W.mem_frameBandVerts_iff ℓ d v).mpr ⟨t, by omega, by omega, hvt⟩
  have hext_sub : I.extRegion (W.frameBandVerts ℓ d₁) ⊆ I.extRegion (W.frameBandVerts ℓ d) := by
    intro v hv
    rcases (I.mem_extRegion_iff _ v).mp hv with h1 | ⟨F, hF, ⟨y, hy⟩, hvF⟩
    · exact (I.mem_extRegion_iff _ v).mpr (Or.inl (hband_sub h1))
    · rcases Finset.mem_inter.mp hy with ⟨hyF, hyB⟩
      exact (I.mem_extRegion_iff _ v).mpr (Or.inr ⟨F, hF, ⟨y, Finset.mem_inter.mpr ⟨hyF, hband_sub hyB⟩⟩, hvF⟩)
  -- Step 5: Verify `S'` is `(ℓ, d₁)`-terminal-free!
  have hS'_tf : I.IsTermFree W ℓ d₁ S' := by
    intro H hH
    obtain ⟨hphi, _, _, hEext⟩ := hS'_spec H hH
    refine ⟨?_, ?_⟩
    · intro x hx hxU
      have hxT : x ∈ (S H hH).terminals := by
        rw [RootedTopoMinor.terminals, hphi] at hx; exact hx
      exact (htf H hH).1 x hxT (hext_sub hxU)
    · intro a ha x hxU hadj
      have haNotU : a ∉ U_all := fun h => hA_not_ext a ha (hreg_sub h)
      exact (htf H hH).2 a ha x (hext_sub hxU) (hEext a x hadj fun h => haNotU h.1)
  -- Step 6: Verify `S'` is `(ℓ, d₁, α)`-vacant!
  have hS'_vac : I.IsVacant W ℓ d₁ α S' := by
    intro H hH v hvM' i j ⟨t, ht1, ht2, hfr⟩ hvij
    have hvG0 : v ∈ I.D.G0.verts := by
      rw [I.D.G0_verts_eq]; exact W.verts_sub (W.cell_sub_verts i j hvij)
    have hvM : v ∈ (S' H hH).realization.verts := (I.repWitness_mem_G0_iff (S' H hH) hvG0).mp hvM'
    have hvNotU : v ∉ U_init := fun h => (hS'_spec H hH).2.1 v (hUinit_sub h) hvM
    by_contra hnot_vac
    dsimp only [Workspace.vacantRow] at hnot_vac
    rcases hfr with ⟨_, c1 | c2 | c3 | c4⟩
    · -- Top side of `Frame[t]` lies in `U₁`!
      exact hvNotU (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        ((W.mem_rectVerts_iff _ _ _ _ v).mpr ⟨i, j, by omega, by omega, by omega, by omega, hvij⟩))))
    · -- Bottom side of `Frame[t]` lies in `U₂`!
      exact hvNotU (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        ((W.mem_rectVerts_iff _ _ _ _ v).mpr ⟨i, j, by omega, by omega, by omega, by omega, hvij⟩))))
    · -- Left side of `Frame[t]` not in `vacantRow` lies in `U₁ ∪ U₂ ∪ U₃`!
      by_cases hi1 : i.1 ≤ q - 1 - ℓ + d₁
      · exact hvNotU (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          ((W.mem_rectVerts_iff _ _ _ _ v).mpr ⟨i, j, by omega, by omega, by omega, by omega, hvij⟩))))
      · by_cases hi2 : q + ℓ - d₁ ≤ i.1
        · exact hvNotU (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            ((W.mem_rectVerts_iff _ _ _ _ v).mpr ⟨i, j, by omega, by omega, by omega, by omega, hvij⟩))))
        · exact hvNotU (Finset.mem_union_left _ (Finset.mem_union_right _
            ((W.mem_rectVerts_iff _ _ _ _ v).mpr ⟨i, j, by omega, by omega, by omega, by omega, hvij⟩)))
    · -- Right side of `Frame[t]` not in `vacantRow` lies in `U₁ ∪ U₂ ∪ U₄`!
      by_cases hi1 : i.1 ≤ q - 1 - ℓ + d₁
      · exact hvNotU (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          ((W.mem_rectVerts_iff _ _ _ _ v).mpr ⟨i, j, by omega, by omega, by omega, by omega, hvij⟩))))
      · by_cases hi2 : q + ℓ - d₁ ≤ i.1
        · exact hvNotU (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            ((W.mem_rectVerts_iff _ _ _ _ v).mpr ⟨i, j, by omega, by omega, by omega, by omega, hvij⟩))))
        · exact hvNotU (Finset.mem_union_right _
            ((W.mem_rectVerts_iff _ _ _ _ v).mpr ⟨i, j, by omega, by omega, by omega, by omega, hvij⟩))
  -- Step 7: Verify `S'` has `(ℓ, d₁, d₂, β)`-few crossings (contradicting maximality of `seq`)!
  have hS'_few : I.HasFewCrossings W ℓ d₁ d₂ β S' := by
    intro H hH side y
    by_contra hgt
    push Not at hgt
    let M := S' H hH
    let M' := I.repWitness M
    have hcard_ge : 2 * r + 3 ≤ (I.crossingSegs W ℓ d₁ d₂ side y M').card := by dsimp only [M', M, r] at *; omega
    obtain ⟨seg, hseg_inj, hseg_mem⟩ := exists_inj_of_card_ge hcard_ge
    let r_lo := bandRowLo q ℓ d₁ α y
    let r_hi := bandRowHi q ℓ d₁ α y
    have hr_lo_pos : 0 < r_lo := by cases y <;> dsimp only [r_lo, bandRowLo] <;> omega
    have hr_le : r_lo ≤ r_hi := by cases y <;> dsimp only [r_lo, r_hi, bandRowLo, bandRowHi] <;> omega
    have hr_hi_lt : r_hi + 1 < 2 * q := by cases y <;> dsimp only [r_hi, bandRowHi] <;> omega
    let jCol : Fin (2 * r + 4) → Fin (2 * q) := colOf side y
    have hj_range : ∀ m : Fin (2 * r + 4),
        match side, y with
        | .exterior, .upLeft | .exterior, .downLeft => q - 1 - ℓ - d₁ < (jCol m).1 ∧ (jCol m).1 < q - 1 - ℓ - d₂
        | .interior, .upLeft | .interior, .downLeft => q - 1 - ℓ + d₂ < (jCol m).1 ∧ (jCol m).1 < q - 1 - ℓ + d₁
        | .exterior, .upRight | .exterior, .downRight => q + ℓ + d₂ < (jCol m).1 ∧ (jCol m).1 < q + ℓ + d₁
        | .interior, .upRight | .interior, .downRight => q + ℓ - d₁ < (jCol m).1 ∧ (jCol m).1 < q + ℓ - d₂ := by
      intro m; dsimp only [jCol, colOf, bandColStart]; cases side <;> cases y <;> dsimp only [r] at * <;> omega
    -- Extract the strictly internal simple path `Q a` in `I.D.plane` from each crossing segment `seg a`!
    have hex_Q : ∀ a : Fin (2 * r + 3),
        ∃ (u v : ℕ) (Q : I.D.plane.adj.Walk u v),
          Q.IsPath ∧
          (∀ x ∈ Q.support,
            ∃ (hp : (seg a).1.1 < (seg a).1.2 ∧ H.graph.adj.Adj (seg a).1.1 (seg a).1.2)
              (k : ℕ) (hk : k ≤ (M'.varphi (seg a).1.1 (seg a).1.2 hp.1 hp.2).length),
              (seg a).2.1 < k ∧ k < (seg a).2.2 ∧
              (M'.varphi (seg a).1.1 (seg a).1.2 hp.1 hp.2).support[k]'(by
                rw [SimpleGraph.Walk.length_support]; omega) = x) ∧
          (∀ x ∈ Q.support, ∃ rw cl : Fin (2 * q), r_lo ≤ rw.1 ∧ rw.1 ≤ r_hi ∧ x ∈ W.cell rw cl) ∧
          (∃ x ∈ Q.support, x ∈ (Pcol (jCol ⟨0, by omega⟩)).support) ∧
          (∃ x ∈ Q.support, x ∈ (Pcol (jCol ⟨2 * r + 3, by omega⟩)).support) ∧
          (∀ x ∈ Q.support, x ∈ M.realization.verts) := fun a =>
      crossingSeg_internal_walk I W ℓ d₁ d₂ α r (by omega) hd₂d₁ (by omega)
        (hS'_tf H hH) (hS'_vac H hH) side y jCol
        (fun m => by cases side <;> cases y <;> exact hj_range m) Pcol hPcol
        (seg a).1 (seg a).2.1 (seg a).2.2
        ((I.mem_crossingSegs_iff W ℓ d₁ d₂ side y M' (seg a).1 (seg a).2.1 (seg a).2.2).mp (hseg_mem a))
    obtain ⟨uQ, vQ, Q, hQ_spec⟩ :
        ∃ (uQ vQ : Fin (2 * r + 3) → ℕ) (Q : ∀ a : Fin (2 * r + 3), I.D.plane.adj.Walk (uQ a) (vQ a)),
          ∀ a, (Q a).IsPath ∧
            (∀ x ∈ (Q a).support,
              ∃ (hp : (seg a).1.1 < (seg a).1.2 ∧ H.graph.adj.Adj (seg a).1.1 (seg a).1.2)
                (k : ℕ) (hk : k ≤ (M'.varphi (seg a).1.1 (seg a).1.2 hp.1 hp.2).length),
                (seg a).2.1 < k ∧ k < (seg a).2.2 ∧
                (M'.varphi (seg a).1.1 (seg a).1.2 hp.1 hp.2).support[k]'(by
                  rw [SimpleGraph.Walk.length_support]; omega) = x) ∧
            (∀ x ∈ (Q a).support, ∃ rw cl : Fin (2 * q), r_lo ≤ rw.1 ∧ rw.1 ≤ r_hi ∧ x ∈ W.cell rw cl) ∧
            (∃ x ∈ (Q a).support, x ∈ (Pcol (jCol ⟨0, by omega⟩)).support) ∧
            (∃ x ∈ (Q a).support, x ∈ (Pcol (jCol ⟨2 * r + 3, by omega⟩)).support) ∧
            (∀ x ∈ (Q a).support, x ∈ M.realization.verts) :=
      ⟨fun a => (hex_Q a).choose, fun a => (hex_Q a).choose_spec.choose,
        fun a => (hex_Q a).choose_spec.choose_spec.choose,
        fun a => (hex_Q a).choose_spec.choose_spec.choose_spec⟩
    have hQ_disj : ∀ a b, a ≠ b → ∀ x ∈ (Q a).support, x ∉ (Q b).support := by
      intro a b hab x hxa hxb
      obtain ⟨hp1, k1, hk1, h1a, h1b, heq1⟩ := (hQ_spec a).2.1 x hxa
      obtain ⟨hp2, k2, hk2, h2a, h2b, heq2⟩ := (hQ_spec b).2.1 x hxb
      exact I.crossingSegs_intern_disjoint W ℓ d₁ d₂ side y M' (hseg_mem a) (hseg_mem b)
        (fun h => hab (hseg_inj h)) hp1 hp2 k1 k2 hk1 hk2 h1a h1b h2a h2b (heq1.trans heq2.symm)
    -- Apply our direct 4-wall concentric-cycle theorem!
    obtain ⟨v_star, C_new, ⟨a_vs, hvs_Q⟩, hvs_notP_band, ⟨rw_vs, cl_vs, hvs_r1, hvs_r2, hvs_c1, hvs_c2, hvs_cell⟩,
        hCnew_conc, hvs_in_C0, hCnew_sub, hCnew_box, hCnew_v00⟩ :=
      W.exists_concentric_cycles_of_crossing_paths h2q_ge3 r hr_lo_pos hr_le hr_hi_lt
        jCol
        (by cases side <;> cases y <;> dsimp only [jCol, colOf, bandColStart, r] at * <;> omega)
        (by cases side <;> cases y <;> dsimp only [jCol, colOf, bandColStart, r] at * <;> omega)
        (fun m hm => by dsimp only [jCol, colOf]; omega)
        (fun m => Pcol (jCol m)) (fun m => hPcol (jCol m))
        Q (fun a => (hQ_spec a).1) hQ_disj (fun a => (hQ_spec a).2.2.1)
        (fun a => (hQ_spec a).2.2.2.1) (fun a => (hQ_spec a).2.2.2.2.1)
    -- Verify `v_star ∈ W.verts \ Z`, `v_star ∉ P_union`, and `GoodSeq (seq ++ [({v_star}, C_new)])`!
    have hvs_W : v_star ∈ W.verts := W.cell_sub_verts rw_vs cl_vs hvs_cell
    have hvs_notZ : v_star ∉ Z := fun hz =>
      (hS'_spec H hH).2.1 v_star hz ((hQ_spec a_vs).2.2.2.2.2 v_star hvs_Q)
    have hvs_notP_all : v_star ∉ P_union := by
      rintro ⟨side', y', m', hmem'⟩
      obtain ⟨r', hcell'⟩ := (hPcol (colOf side' y' m')).1.2.1 v_star hmem'
      have hcl_eq : cl_vs = colOf side' y' m' := by
        by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ (by intro h; exact hne (congrArg Prod.snd h))) hvs_cell hcell'
      by_cases hsame : bandColStart q ℓ d₁ d₂ side' y' = bandColStart q ℓ d₁ d₂ side y
      · have hj_eq : colOf side' y' m' = jCol m' := Fin.ext (by dsimp only [colOf, jCol]; omega)
        exact hvs_notP_band m' (hj_eq ▸ hmem')
      · exact bandCol_disj (by omega) (by omega) hd₂d₁ (by dsimp only [r] at *; omega) side side' y y'
          hsame cl_vs.1 m' (by simpa only [jCol, colOf, Nat.mul_zero, Nat.add_zero] using hvs_c1)
          (by simpa only [jCol, colOf] using hvs_c2) (congrArg Fin.val hcl_eq)
    -- Every vertex of `C_new k` avoids `U_init` (since `r_lo..r_hi` is a `vacantRow` band!) and avoids `Z`!
    have hCnew_av_Z : ∀ z ∈ Z, ∀ k : Fin (r + 1), ¬ I.D.plane.OnCycleVert (C_new k) z := by
      intro z hzZ k hon
      rcases hCnew_sub k z hon with ⟨a, hza⟩ | ⟨m, hzm⟩
      · exact (hS'_spec H hH).2.1 z hzZ ((hQ_spec a).2.2.2.2.2 z hza)
      · rcases Finset.mem_biUnion.mp hzZ with ⟨idx, _, hzidx⟩
        rcases hZ_notP idx z hzidx with hzU | hzNotP
        · -- `z ∈ U_init`, contradicting `z ∈ [r_lo, r_hi]`!
          obtain ⟨rw, cl, hr1, hr2, _, _, hzc⟩ := hCnew_box k z hon
          have hvac_box : ∀ r1 r2 c1 c2, (r2 < r_lo ∨ r_hi < r1) → z ∉ W.rectVerts r1 r2 c1 c2 :=
            fun r1 r2 c1 c2 hgap hzR => by
              rcases (W.mem_rectVerts_iff r1 r2 c1 c2 z).mp hzR with ⟨r', c', a1, a2, _, _, hzc'⟩
              have hne : (rw, cl) ≠ (r', c') := by intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; omega
              exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hzc hzc'
          simp only [U_init, Finset.mem_union] at hzU
          rcases hzU with ((h1 | h2) | h3) | h4
          · exact hvac_box _ _ _ _ (by cases y <;> dsimp only [r_lo, r_hi, bandRowLo, bandRowHi] <;> omega) h1
          · exact hvac_box _ _ _ _ (by cases y <;> dsimp only [r_lo, r_hi, bandRowLo, bandRowHi] <;> omega) h2
          · exact hvac_box _ _ _ _ (by cases y <;> dsimp only [r_lo, r_hi, bandRowLo, bandRowHi] <;> omega) h3
          · exact hvac_box _ _ _ _ (by cases y <;> dsimp only [r_lo, r_hi, bandRowLo, bandRowHi] <;> omega) h4
        · exact hzNotP ⟨side, y, m, hzm⟩
    -- `I.D.wrapRegion (C_new r) ⊆ I.extRegion (W.frameBandVerts ℓ d)`!
    have hCnew_reg : I.D.wrapRegion (C_new ⟨r, by omega⟩) ⊆ I.extRegion (W.frameBandVerts ℓ d) := by
      refine wrapRegion_sub_extRegion I ((wrapBase_sub_rectVerts I W h2q_pos
        (hCnew_conc.1 ⟨r, by omega⟩) (by omega) (by exact (jCol ⟨2 * r + 3, by omega⟩).2)
        (hCnew_box ⟨r, by omega⟩) (hCnew_v00 ⟨r, by omega⟩)).trans ?_)
      intro v hv
      rcases (W.mem_rectVerts_iff _ _ _ _ v).mp hv with ⟨i, j', h1, h2, h3, h4, hvij⟩
      have hgap_r : 4 * r + 7 < d₁ - d₂ := by dsimp only [r] at *; omega
      have hfi := bandBox_frameIdx hℓd hd₂d₁ hd₁α hdℓ hgap_r side y i j'
        h1 h2 (by simpa only [jCol, colOf, Nat.mul_zero, Nat.add_zero] using h3)
        (by simpa only [jCol, colOf] using h4)
      exact mem_frameBandVerts_of_cell W hvij hfi.1 hfi.2
    -- Contradict maximality `hmax`!
    apply hmax v_star C_new hvs_W hvs_notZ
    have hget_lt : ∀ (i : ℕ) (hi : i < (seq ++ [({v_star}, C_new)]).length) (hlt : i < seq.length),
        (seq ++ [({v_star}, C_new)])[(⟨i, hi⟩ : Fin (seq ++ [({v_star}, C_new)]).length)] =
          seq[(⟨i, hlt⟩ : Fin seq.length)] := fun i _ hlt =>
      List.getElem_append_left hlt
    have hget_eq : ∀ (hi : seq.length < (seq ++ [({v_star}, C_new)]).length),
        (seq ++ [({v_star}, C_new)])[(⟨seq.length, hi⟩ : Fin (seq ++ [({v_star}, C_new)]).length)] =
          ({v_star}, C_new) := fun hi => by
      change (seq ++ [({v_star}, C_new)])[seq.length]'hi = ({v_star}, C_new)
      rw [List.getElem_append_right (le_refl _)]; simp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- `IsWrappedSeq I.D r (seq ++ [({v_star}, C_new)])`
      intro ⟨i, hi⟩
      have hi' : i < seq.length + 1 := by rw [List.length_append, List.length_singleton] at hi; exact hi
      by_cases hlt : i < seq.length
      · have hgi := hget_lt i hi hlt
        refine ⟨by rw [hgi]; exact (hwrap ⟨i, hlt⟩).1, by rw [hgi]; exact (hwrap ⟨i, hlt⟩).2.1, ?_⟩
        intro ⟨j, hj⟩ hji z hz m
        have hjlt : j < seq.length := lt_trans hji hlt
        have hgj := hget_lt j hj hjlt
        rw [hgi]; rw [hgj] at hz
        exact (hwrap ⟨i, hlt⟩).2.2 ⟨j, hjlt⟩ hji z hz m
      · have hieq : i = seq.length := by omega
        subst hieq
        have hgi := hget_eq hi
        refine ⟨by rw [hgi]; exact hCnew_conc, ?_, ?_⟩
        · rw [hgi]; intro z hz; rw [Finset.mem_singleton.mp hz]; exact hvs_in_C0
        · intro ⟨j, hj⟩ hji z hz m
          have hjlt : j < seq.length := hji
          have hgj := hget_lt j hj hjlt
          rw [hgi]; rw [hgj] at hz
          exact hCnew_av_Z z (Finset.mem_biUnion.mpr ⟨⟨j, hjlt⟩, Finset.mem_univ _, hz⟩) m
    · -- `U_init ⊆ wrapSeqVerts (seq ++ [({v_star}, C_new)])`
      intro z hz
      rcases Finset.mem_biUnion.mp (hUinit_sub hz) with ⟨⟨i, hi⟩, _, hzi⟩
      have hi' : i < (seq ++ [({v_star}, C_new)]).length := by rw [List.length_append, List.length_singleton]; omega
      refine Finset.mem_biUnion.mpr ⟨⟨i, hi'⟩, Finset.mem_univ _, ?_⟩
      rw [hget_lt i hi' hi]; exact hzi
    · -- `wrapSeqVerts (seq ++ [({v_star}, C_new)]) ⊆ W.verts`
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨⟨i, hi⟩, _, hzi⟩
      have hi' : i < seq.length + 1 := by rw [List.length_append, List.length_singleton] at hi; exact hi
      by_cases hlt : i < seq.length
      · rw [hget_lt i hi hlt] at hzi
        exact hZ_sub_W (Finset.mem_biUnion.mpr ⟨⟨i, hlt⟩, Finset.mem_univ _, hzi⟩)
      · have hieq : i = seq.length := by omega
        subst hieq; rw [hget_eq hi] at hzi
        exact (Finset.mem_singleton.mp hzi) ▸ hvs_W
    · -- `wrapSeqRegion I.D (seq ++ [({v_star}, C_new)]) ⊆ I.extRegion (W.frameBandVerts ℓ d)`
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨⟨i, hi⟩, _, hxi⟩
      have hi' : i < seq.length + 1 := by rw [List.length_append, List.length_singleton] at hi; exact hi
      by_cases hlt : i < seq.length
      · rw [hget_lt i hi hlt] at hxi
        exact hreg_sub (Finset.mem_biUnion.mpr ⟨⟨i, hlt⟩, Finset.mem_univ _, hxi⟩)
      · have hieq : i = seq.length := by omega
        subst hieq; rw [hget_eq hi] at hxi
        exact hCnew_reg hxi
    · -- `∀ i, ∀ z ∈ (seq ++ ...)[i].1, z ∈ U_init ∨ z ∉ P_union`
      intro ⟨i, hi⟩ z hz
      have hi' : i < seq.length + 1 := by rw [List.length_append, List.length_singleton] at hi; exact hi
      by_cases hlt : i < seq.length
      · rw [hget_lt i hi hlt] at hz
        exact hZ_notP ⟨i, hlt⟩ z hz
      · have hieq : i = seq.length := by omega
        subst hieq; rw [hget_eq hi] at hz
        exact Or.inr ((Finset.mem_singleton.mp hz) ▸ hvs_notP_all)
  -- Step 8: Assemble final result with exterior preservation outside `I.extRegion (W.frameBandVerts ℓ d)`!
  refine ⟨S', hS'_tf, hS'_vac, hS'_few, fun H hH => ?_⟩
  obtain ⟨hphi, _, hVext, hEext⟩ := hS'_spec H hH
  exact ⟨hphi,
    fun x hx hxNot => hVext x hx (fun h => hxNot (hreg_sub h)),
    fun u w hadj hnotBoth => hEext u w hadj (fun ⟨hu, hw⟩ => hnotBoth ⟨hreg_sub hu, hreg_sub hw⟩)⟩

end FlpszInstance

end MinorDecomp
