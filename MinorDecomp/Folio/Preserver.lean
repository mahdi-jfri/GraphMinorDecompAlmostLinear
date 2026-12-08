module

public import MinorDecomp.Folio.Contract
public import MinorDecomp.Folio.PreserverBounds
public import MinorDecomp.Folio.PreserverFlat
public import Mathlib.Computability.Partrec

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Bounded-Order Folio Preservers (`[KPS, Lemma 6.13]`)

This file proves Lemma 6.13 of Korhonen, Pilipczuk, and Stamoulis (*Minor Containment and Disjoint
Paths in Almost-Linear Time*, `arXiv:2404.03958v1`, pp. 53–54), cited throughout Section 14 of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026) — specifically in the folio table realization paragraph,
Lemma 14.1 (`RootedMinor`), and the rows-or-clique step of Lemma 14.1.

## Main results

* `folioPreserverBound k δ`: explicit computable upper bound on the vertex order of a simple
  `(X, δ)`-folio preserver with `|X| = k`, defined recursively on `k` from
  `twPreserverBound` (Part A) and `preserverTwBound` (Part D).
* `computable_folioPreserverBound`: `Computable fun x : ℕ × ℕ => folioPreserverBound x.1 x.2`.
* `kps_lemma_6_13`: for every valid graph `G`, nodup list `X` of vertices of `G`, and detail `δ`,
  there exists a simple graph `H` on `X.length ≤ H.n ≤ folioPreserverBound X.length δ` vertices
  with identical named adjacencies on `X` (indexed by `0, …, X.length - 1`) and identical
  detail-`δ` folio (`folioVia H X.toFinset X.idxOf _ δ = folio G X.toFinset δ` and
  `folio H (Finset.range X.length) δ = folioVia G (Finset.range X.length) (X.getD · 0) _ δ`).
-/

namespace MinorDecomp

@[expose] public section

/-! ## Explicit computable size bound -/

/-- Explicit computable vertex-order bound `f(k, δ)` for `[KPS, Lemma 6.13]`:
every valid graph `G` with `k` named vertices `X` admits a simple `(X, δ)`-folio preserver `H` with
identical named adjacencies on `X` and `H.n ≤ folioPreserverBound k δ`. -/
def folioPreserverBound : ℕ → ℕ → ℕ
  | 0, δ =>
      let h := max (1 + 1) (3 * 0 + δ)
      max (2 * 0 + δ) (twPreserverBound 0 (preserverTwBound h 0 δ) δ)
  | k + 1, δ =>
      let B_prev := folioPreserverBound k δ
      let h := max (B_prev + 1) (3 * (k + 1) + δ)
      max B_prev (max (2 * (k + 1) + δ)
        (twPreserverBound (k + 1) (preserverTwBound h (k + 1) δ) δ))

theorem folioPreserverBound_mono_left {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (δ : ℕ) :
    folioPreserverBound k₁ δ ≤ folioPreserverBound k₂ δ := by
  induction k₂ with
  | zero =>
    have h0 : k₁ = 0 := by wr_omega
    subst h0; exact le_rfl
  | succ m ih =>
    by_cases hlt : k₁ ≤ m
    · exact le_trans (ih hlt) (le_max_left _ _)
    · have heq : k₁ = m + 1 := by wr_omega
      subst heq; exact le_rfl

theorem computable_folioPreserverBound :
    Computable fun x : ℕ × ℕ => folioPreserverBound x.1 x.2 := by
  have htw_comp : Computable fun p : ℕ × ℕ × ℕ => twPreserverBound p.1 p.2.1 p.2.2 :=
    primrec_twPreserverBound.to_comp
  have hg : Computable fun p : ℕ × ℕ => folioPreserverBound 0 p.2 := by
    have hδ : Computable fun p : ℕ × ℕ => p.2 := Computable.snd
    have hh := Primrec.nat_max.to_comp.comp (Computable.const 2) hδ
    have hptw := computable_preserverTwBound.comp (Computable.pair hh (Computable.pair (Computable.const 0) hδ))
    have htw0 := htw_comp.comp (Computable.pair (Computable.const 0) (Computable.pair hptw hδ))
    exact (Primrec.nat_max.to_comp.comp hδ htw0).of_eq fun ⟨_, δ⟩ => by
      simp only [folioPreserverBound, mul_zero, zero_add]
  have hstep : Computable₂ fun (p : ℕ × ℕ) (st : ℕ × ℕ) =>
      let k := st.1
      let B_prev := st.2
      let δ := p.2
      let h := max (B_prev + 1) (3 * (k + 1) + δ)
      max B_prev (max (2 * (k + 1) + δ)
        (twPreserverBound (k + 1) (preserverTwBound h (k + 1) δ) δ)) := by
    unfold Computable₂
    have hk1 : Computable fun z : (ℕ × ℕ) × (ℕ × ℕ) => z.2.1 + 1 :=
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).to_comp
    have hBp : Computable fun z : (ℕ × ℕ) × (ℕ × ℕ) => z.2.2 :=
      (Primrec.snd.comp Primrec.snd).to_comp
    have hδ : Computable fun z : (ℕ × ℕ) × (ℕ × ℕ) => z.1.2 :=
      (Primrec.snd.comp Primrec.fst).to_comp
    have hh := Primrec.nat_max.to_comp.comp
      ((Primrec.succ.comp (Primrec.snd.comp Primrec.snd)).to_comp)
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 3) hk1) hδ)
    have hptw := computable_preserverTwBound.comp (Computable.pair hh (Computable.pair hk1 hδ))
    have htw := htw_comp.comp (Computable.pair hk1 (Computable.pair hptw hδ))
    have h2kδ := Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) hk1) hδ
    exact (Primrec.nat_max.to_comp.comp hBp (Primrec.nat_max.to_comp.comp h2kδ htw)).of_eq
      fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  have hrec := Computable.nat_rec Computable.fst hg hstep
  refine hrec.of_eq fun ⟨k, δ⟩ => ?_
  induction k with
  | zero => rfl
  | succ m ih =>
    dsimp only at ih ⊢
    rw [ih]
    rfl

end

/-! ## Proof of `[KPS, Lemma 6.13]` -/

private lemma completeGraph_eq_wallCompleteGraph (m : ℕ) :
    completeGraph m = Wall.completeGraph m := by
  have hfm : ∀ (u k : ℕ),
      ((List.range k).filterMap fun v => if u < v then some (u, v) else none) =
        (List.range (k - (u + 1))).map fun d => (u, u + 1 + d) := by
    intro u k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.filterMap_append, ih]
      by_cases h : u < k
      · have hsub : k + 1 - (u + 1) = (k - (u + 1)) + 1 := by wr_omega
        rw [hsub, List.range_succ, List.map_append]
        simp [h]
      · have hsub : k + 1 - (u + 1) = 0 := by wr_omega
        have hsub0 : k - (u + 1) = 0 := by wr_omega
        rw [hsub, hsub0]; simp [h]
  unfold completeGraph Wall.completeGraph
  congr 1
  exact List.flatMap_congr fun u _ => hfm u m

private lemma folio_eq_folioVia_cast {H G : Graph} {X Y : Finset ℕ} (hXY : X = Y)
    {f : ℕ → ℕ} {hfX : Set.InjOn f X} {hfY : Set.InjOn f Y} {δ : ℕ}
    (h : folio H X δ = folioVia G X f hfX δ) :
    folio H Y δ = folioVia G Y f hfY δ := by
  subst hXY; exact h

/-- Translating `folio H (Finset.range X.length) δ = folioVia G (Finset.range X.length) (X.getD · 0) _ δ`
to `folioVia H X.toFinset X.idxOf _ δ = folio G X.toFinset δ`. -/
private lemma folioVia_idxOf_of_folio_range {G H : Graph} {X : List ℕ} (hnd : X.Nodup) {δ : ℕ}
    (hfol : folio H (Finset.range X.length) δ =
      folioVia G (Finset.range X.length) (fun i => X.getD i 0) (injOn_getD_of_nodup hnd) δ) :
    folioVia H X.toFinset (fun v => X.idxOf v) (injOn_idxOf_toFinset hnd) δ =
      folio G X.toFinset δ := by
  rw [← folioVia_id G X.toFinset, folioVia_eq_iff]
  rw [← folioVia_id H (Finset.range X.length), folioVia_eq_iff] at hfol
  intro R hR
  have himgX : (Finset.range X.length).image (fun i => X.getD i 0) = X.toFinset := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range, List.mem_toFinset, List.mem_iff_getElem]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, (List.getD_eq_getElem X 0 hi).symm.trans h⟩,
      fun ⟨i, hi, h⟩ => ⟨i, hi, (List.getD_eq_getElem X 0 hi).trans h⟩⟩
  have himgIdx : X.toFinset.image (fun v => X.idxOf v) = Finset.range X.length := by
    ext i
    simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_range]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact List.idxOf_lt_length_of_mem hv
    · intro hi
      refine ⟨X.getD i 0, ?_, idxOf_getD_of_nodup hnd hi⟩
      rw [List.getD_eq_getElem X 0 hi]; exact List.getElem_mem hi
  let R_rng : Row (Finset.range X.length) :=
    { n := R.n
      graph := R.graph
      label := fun u => (R.label u).image fun v => X.idxOf v
      label_subset := fun u i hi => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_range.mpr (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (R.label_subset u hv)))
      label_disjoint := fun u v huv => by
        rw [Finset.disjoint_left]
        intro i hi hj
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hj
        have heq := injOn_idxOf_toFinset hnd (R.label_subset v hb) (R.label_subset u ha) hab
        subst heq
        exact Finset.disjoint_left.mp (R.label_disjoint u v huv) ha hb }
  have hR_rng_det : R_rng.detail ≤ δ := by
    have heq : R_rng.detail = R.detail := by
      unfold Row.detail; congr 1; ext u; simp [R_rng]
    wr_omega
  have h1 := hfol R_rng hR_rng_det
  rw [Row.map_id_hasModel_iff] at h1
  have hleft : (R.map (fun v => X.idxOf v) (injOn_idxOf_toFinset hnd)).HasModel H ↔
      R_rng.HasModel H := by
    constructor
    · rintro ⟨M⟩
      exact ⟨RowModel.mkOfAdj M.branch M.branch_subset M.branch_connected M.branch_disjoint
        (fun u => (congrArg (M.branch u ∩ ·) himgIdx.symm).trans (M.branch_inter_names u))
        (fun u v huv => M.exists_adj_join huv)⟩
    · rintro ⟨M⟩
      exact ⟨RowModel.mkOfAdj M.branch M.branch_subset M.branch_connected M.branch_disjoint
        (fun u => (congrArg (M.branch u ∩ ·) himgIdx).trans (M.branch_inter_names u))
        (fun u v huv => M.exists_adj_join huv)⟩
  have hright : (R_rng.map (fun i => X.getD i 0) (injOn_getD_of_nodup hnd)).HasModel G ↔
      (R.map id (Set.injOn_id _)).HasModel G := by
    rw [Row.map_id_hasModel_iff]
    have hlab : ∀ u, (R_rng.map (fun i => X.getD i 0) (injOn_getD_of_nodup hnd)).label u = R.label u := by
      intro u; ext v; simp only [Row.map, R_rng, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        rwa [getD_idxOf_of_mem (List.mem_toFinset.mp (R.label_subset u ha))]
      · intro hv
        exact ⟨X.idxOf v, ⟨v, hv, rfl⟩, getD_idxOf_of_mem (List.mem_toFinset.mp (R.label_subset u hv))⟩
    constructor
    · rintro ⟨M⟩
      exact ⟨RowModel.mkOfAdj M.branch M.branch_subset M.branch_connected M.branch_disjoint
        (fun u => (congrArg (M.branch u ∩ ·) himgX.symm).trans ((M.branch_inter_names u).trans (hlab u)))
        (fun u v huv => M.exists_adj_join huv)⟩
    · rintro ⟨M⟩
      exact ⟨RowModel.mkOfAdj M.branch M.branch_subset M.branch_connected M.branch_disjoint
        (fun u => (congrArg (M.branch u ∩ ·) himgX).trans ((M.branch_inter_names u).trans (hlab u).symm))
        (fun u v huv => M.exists_adj_join huv)⟩
  exact hleft.trans (h1.trans hright)

public section

/-- **Lemma 6.13 of `[KPS]`** (`arXiv:2404.03958v1`, pp. 53–54), general nodup-list form
(matching `RootedMinor` / Claim 14.A / Lemma 14.1 / the rows-or-clique step of Lemma 14.1):
for every valid graph `G`, nodup list `X` of vertices of `G`, and detail `δ`, there exists a
simple graph `H` on `X.length ≤ H.n ≤ folioPreserverBound X.length δ` vertices whose named
vertices `0, …, X.length - 1` have the exact same adjacencies and detail-`δ` folio as `(G, X)`. -/
theorem kps_lemma_6_13 {G : Graph} (hG : G.IsValid) {X : List ℕ} (hnd : X.Nodup)
    (hXlt : ∀ v ∈ X, v < G.n) (δ : ℕ) :
    ∃ H : Graph,
      H.IsSimple ∧
      X.length ≤ H.n ∧
      H.n ≤ folioPreserverBound X.length δ ∧
      (∀ i < X.length, ∀ j < X.length,
        H.adj.Adj i j ↔ G.adj.Adj (X.getD i 0) (X.getD j 0)) ∧
      folio H (Finset.range X.length) δ =
        folioVia G (Finset.range X.length) (fun i => X.getD i 0) (injOn_getD_of_nodup hnd) δ ∧
      folioVia H X.toFinset (fun v => X.idxOf v) (injOn_idxOf_toFinset hnd) δ =
        folio G X.toFinset δ := by
  suffices h : ∀ (k : ℕ) (G' : Graph) (Y : List ℕ), G'.IsValid → (hYnd : Y.Nodup) →
      (∀ v ∈ Y, v < G'.n) → (hYlen : Y.length = k) →
      ∃ H : Graph,
        H.IsSimple ∧
        k ≤ H.n ∧
        H.n ≤ folioPreserverBound k δ ∧
        (∀ i < k, ∀ j < k, H.adj.Adj i j ↔ G'.adj.Adj (Y.getD i 0) (Y.getD j 0)) ∧
        folio H (Finset.range k) δ =
          folioVia G' (Finset.range k) (fun i => Y.getD i 0)
            (hYlen ▸ injOn_getD_of_nodup hYnd) δ ∧
        folioVia H Y.toFinset (fun v => Y.idxOf v) (injOn_idxOf_toFinset hYnd) δ =
          folio G' Y.toFinset δ from
    h X.length G X hG hnd hXlt rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      intro G' Y hG' hYnd hYlt hYlen
      have hnorm := normalizeForNames_spec hG' hYnd hYlt δ
      obtain ⟨H, hmin⟩ := exists_minimalPreserver hnorm.1.1 (hYlen ▸ hnorm.2.2.1) δ
      have hHn : H.n ≤ folioPreserverBound 0 δ := by
        unfold folioPreserverBound
        by_cases hsmall : H.n ≤ 2 * 0 + δ
        · exact le_trans hsmall (le_max_left _ _)
        · push Not at hsmall
          have hnoKh : ¬ (Wall.completeGraph (max (1 + 1) (3 * 0 + δ))).HasMinor H := by
            rw [← completeGraph_eq_wallCompleteGraph]
            exact minimalPreserver_not_hasMinor_completeGraph (B_prev := 1) hmin
              (fun _ _ _ _ _ hlt => absurd hlt (Nat.not_lt_zero _)) hsmall
          obtain ⟨D, hD, hw⟩ :=
            minimalPreserver_exists_treeDecomp (h := max (1 + 1) (3 * 0 + δ)) (le_max_left _ _) hmin hnoKh
          exact le_trans (minimalPreserver_card_le_of_treeDecomp hmin hD hw) (le_max_right _ _)
      have hfol_rng : folio H (Finset.range 0) δ =
          folioVia G' (Finset.range 0) (fun i => Y.getD i 0) (hYlen ▸ injOn_getD_of_nodup hYnd) δ :=
        hmin.1.2.2.2.trans (folio_eq_folioVia_cast (congrArg Finset.range hYlen) hnorm.2.2.2.2)
      have hfol_via : folioVia H Y.toFinset (fun v => Y.idxOf v) (injOn_idxOf_toFinset hYnd) δ =
          folio G' Y.toFinset δ :=
        folioVia_idxOf_of_folio_range hYnd
          (folio_eq_folioVia_cast (congrArg Finset.range hYlen.symm) hfol_rng)
      refine ⟨H, hmin.1.1, hmin.1.2.1, hHn, ?_, hfol_rng, hfol_via⟩
      intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ m =>
      intro G' Y hG' hYnd hYlt hYlen
      have hnorm := normalizeForNames_spec hG' hYnd hYlt δ
      obtain ⟨H, hmin⟩ := exists_minimalPreserver hnorm.1.1 (hYlen ▸ hnorm.2.2.1) δ
      have hHn : H.n ≤ folioPreserverBound (m + 1) δ := by
        unfold folioPreserverBound
        by_cases hsmall : H.n ≤ 2 * (m + 1) + δ
        · exact le_trans hsmall (le_trans (le_max_left _ _) (le_max_right _ _))
        · push Not at hsmall
          have hprev : ∀ (G'' : Graph) (Z : List ℕ), G''.IsValid → Z.Nodup → (∀ v ∈ Z, v < G''.n) →
              Z.length < m + 1 →
              ∃ P' : Graph, P'.IsValid ∧ Z.length ≤ P'.n ∧ P'.n ≤ folioPreserverBound m δ ∧
                (∀ i < Z.length, ∀ j < Z.length, P'.adj.Adj i j ↔ G''.adj.Adj (Z.getD i 0) (Z.getD j 0)) ∧
                folioVia P' Z.toFinset (fun v => Z.idxOf v) (by
                  intro a ha b hb heq
                  have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp ha))
                  have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hb))
                  rw [← h1, ← h2]; simp [heq]) δ = folio G'' Z.toFinset δ := by
            intro G'' Z hG'' hZnd hZlt hZlen
            obtain ⟨P', hP'S, hP'ge, hP'le, hP'adj, _, hP'fol⟩ := ih Z.length hZlen G'' Z hG'' hZnd hZlt rfl
            exact ⟨P', hP'S.1, hP'ge,
              le_trans hP'le (folioPreserverBound_mono_left (Nat.lt_succ_iff.mp hZlen) δ),
              hP'adj, hP'fol⟩
          have hnoKh : ¬ (Wall.completeGraph (max (folioPreserverBound m δ + 1) (3 * (m + 1) + δ))).HasMinor H := by
            rw [← completeGraph_eq_wallCompleteGraph]
            exact minimalPreserver_not_hasMinor_completeGraph hmin hprev hsmall
          obtain ⟨D, hD, hw⟩ :=
            minimalPreserver_exists_treeDecomp
              (h := max (folioPreserverBound m δ + 1) (3 * (m + 1) + δ))
              (le_trans (by wr_omega) (le_max_right _ _)) hmin hnoKh
          exact le_trans (minimalPreserver_card_le_of_treeDecomp hmin hD hw)
            (le_trans (le_max_right _ _) (le_max_right _ _))
      have hfol_rng : folio H (Finset.range (m + 1)) δ =
          folioVia G' (Finset.range (m + 1)) (fun i => Y.getD i 0) (hYlen ▸ injOn_getD_of_nodup hYnd) δ :=
        hmin.1.2.2.2.trans (folio_eq_folioVia_cast (congrArg Finset.range hYlen) hnorm.2.2.2.2)
      have hfol_via : folioVia H Y.toFinset (fun v => Y.idxOf v) (injOn_idxOf_toFinset hYnd) δ =
          folio G' Y.toFinset δ :=
        folioVia_idxOf_of_folio_range hYnd
          (folio_eq_folioVia_cast (congrArg Finset.range hYlen.symm) hfol_rng)
      refine ⟨H, hmin.1.1, hmin.1.2.1, hHn, fun i hi j hj => ?_, hfol_rng, hfol_via⟩
      exact (hmin.1.2.2.1 i hi j hj).trans (hnorm.2.2.2.1 i (hYlen.symm ▸ hi) j (hYlen.symm ▸ hj))

end

end MinorDecomp
