module

public import MinorDecomp.Wall.StripCutsCrosscapNoJump
public import MinorDecomp.Wall.StripCutsCrosscapLabels
public import MinorDecomp.Wall.FlatTransAlgoJumpElimMath
import Mathlib.Data.Finset.Card

/-!
# Native Forest-Pass Preconditions and Component Bound for Crosscap Jump Elimination

This file provides the crosscap analogues of `FlatTransAlgoInnerColumns`,
`FlatTransAlgoNativeNoLinkage`, `FlatTransAlgoSubregionNoLinkage`,
`innerHVerts_minus_Z_comp_bound`, `flatPass1_pre`, and `flatPass2_pre`.
-/

namespace MinorDecomp.Wall

open MinorDecomp.Wram

/-! ## 1. Finite inner-column vertex sets for `CrosscapOrthTransData` -/

@[expose] public section

/-- The finite vertex set of an inner column of a `CrosscapOrthTransData`. -/
noncomputable def CrosscapOrthTransData.ccStripInnerColumnVerts
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) (i : Fin w) : Finset ℕ := by
  classical
  exact (Finset.range S.graph.n).filter (fun v => v ∈ D.innerHVerts i)

end

public section

theorem CrosscapOrthTransData.mem_ccStripInnerColumnVerts
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) (i : Fin w) (v : ℕ) :
    v ∈ D.ccStripInnerColumnVerts i ↔ v < S.graph.n ∧ v ∈ D.innerHVerts i := by
  classical
  simp only [ccStripInnerColumnVerts, Finset.mem_filter, Finset.mem_range]

theorem CrosscapOrthTransData.ccStripInnerColumnVerts_disjoint
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (i j : Fin w) (hne : i ≠ j) :
    Disjoint (D.ccStripInnerColumnVerts i) (D.ccStripInnerColumnVerts j) := by
  classical
  refine Finset.disjoint_left.mpr fun v hi hj => ?_
  exact (cc_ft_innerHVerts_disj_col D i j hne v
    ((D.mem_ccStripInnerColumnVerts i v).mp hi).2).2
    ((D.mem_ccStripInnerColumnVerts j v).mp hj).2

theorem CrosscapOrthTransData.ccStripInnerColumnVerts_nonempty
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) (i : Fin w) :
    (D.ccStripInnerColumnVerts i).Nonempty := by
  let r0 : Fin s := ⟨0, hs⟩
  have hord := D.hxy_ord i r0
  have hlt : D.xLo i r0 < (D.pO i).verts.length := by wr_omega
  refine ⟨(D.pO i).verts[D.xLo i r0], (D.mem_ccStripInnerColumnVerts i _).mpr ⟨?_, ?_⟩⟩
  · exact (D.hpO_path i).1.2.2.2.1 _ (List.getElem_mem hlt)
  · exact Or.inl ((pathSlice_verts_mem _ _ _).mpr
      ⟨D.xLo i r0, le_rfl, by change D.xLo i r0 ≤ D.yHi i r0; wr_omega, hlt, rfl⟩)

/-! ## 2. Native negative-linkage lemmas (Pass 1 and Pass 2) -/

theorem CrosscapOrthTransData.ccStripNative_no_family_linkage
    {S : Society} (hS : S.IsValid) {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {p : ℕ} (hp : 5 ≤ p) (hps : p < s)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph) (marks : List ℕ) :
    let r0 : Fin s := ⟨0, hs⟩
    let U := (T.closedInnerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)).verts
    ∀ (_hmarks : ∀ v, v < S.graph.n → (marks.getD v 0 ≠ 0 ↔ v ∈ U)),
    let H := Wram.inducedGraph S.graph marks
    ∀ (𝒢 : Fin w → FinSubgraph H.adj),
      (∀ i, (𝒢 i).verts = flatNativeColumnVerts S.graph marks (D.innerHVerts i)) →
      ∀ {w_sub : ℕ} (f : Fin w_sub → Fin w), StrictMono f →
      ∀ (hw_sub : 2 ≤ w_sub),
      ¬ ∃ ℛ : Finset (List ℕ),
        IsFamilyLinkage H.adj (flatConsecutiveFamily hw_sub (fun k => 𝒢 (f k))) ℛ ∧
          ℛ.card = p ^ 3 := by
  classical
  intro r0 U hmarks H 𝒢 hverts w_sub f hf hw_sub
  let e := flatNativeInducedGraphIso hS.1 marks U hmarks
  obtain ⟨v, hv⟩ := D.ccStripInnerColumnVerts_nonempty ⟨0, D.hw_pos⟩
  obtain ⟨hvbound, hvcol⟩ := (D.mem_ccStripInnerColumnVerts _ v).mp hv
  let d : {v : Fin S.graph.n // v.1 ∈ U} :=
    ⟨⟨v, hvbound⟩, cc_ft_innerHVerts_sub_CI0 D _ v hvcol⟩
  let cols : Fin w → FinSubgraph (flatFiniteInducedGraph S.graph U) := fun i => {
    verts := flatFiniteColumnVerts S.graph U (D.innerHVerts i)
    adj := ⊥
    le := bot_le
    mem_of_adj := fun h => False.elim h }
  have hcols : ∀ i u, u ∈ (cols i).verts ↔ u.1.1 ∈ D.innerHVerts i := fun i u => by
    simp only [cols, flatFiniteColumnVerts, Finset.mem_filter, Finset.mem_univ, true_and]
  have hdisj : ∀ i j : Fin w, i ≠ j → Disjoint (cols i).verts (cols j).verts := by
    intro i j hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (cc_ft_innerHVerts_disj_col D i j hne x.1.1 ((hcols i x).mp hx)).2
      ((hcols j x).mp hy)
  have hno := D.ccStrip_flatInner_no_family_linkage hCyl hp hps hnoKp cols hcols hdisj f hf hw_sub
  have himage : ∀ i, ((𝒢 i).verts).image (flatGraphIsoOnMap e d) = (cols i).verts := by
    intro i; rw [hverts i]
    exact flatNativeColumnVerts_image hS.1 marks U (D.innerHVerts i) hmarks d
  have hfamily := flatConsecutiveFamily_image hw_sub (fun k => 𝒢 (f k))
    (fun k => cols (f k)) (flatGraphIsoOnMap e d) (fun k => himage (f k))
  have hbound : ∀ A ∈ flatConsecutiveFamily hw_sub (fun k => 𝒢 (f k)), ∀ x ∈ A, x < H.n := by
    intro A hA x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hA
    rcases Finset.mem_union.mp hx with hx | hx <;>
      (rw [hverts] at hx; exact flatNativeColumnVerts_bounded S.graph marks _ hx)
  apply flatNoFamilyLinkage_native_iso (Wram.inducedGraph_isValid hS.1 marks) e d hbound
  rw [hfamily]
  exact hno

theorem CrosscapOrthTransData.ccStripNativeSubregion_no_family_linkage
    {S : Society} (hS : S.IsValid) {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {p : ℕ} (hp : 5 ≤ p) (hps : p < s)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph) (marks : List ℕ) :
    let r0 : Fin s := ⟨0, hs⟩
    let U := (T.closedInnerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)).verts
    ∀ (_hsub : ∀ v, v < S.graph.n → marks.getD v 0 ≠ 0 → v ∈ U),
    let H := Wram.inducedGraph S.graph marks
    ∀ (𝒢 : Fin w → FinSubgraph H.adj),
      (∀ i, (𝒢 i).verts = flatNativeColumnVerts S.graph marks (D.innerHVerts i)) →
      ∀ {w_sub : ℕ} (f : Fin w_sub → Fin w), StrictMono f →
      (∀ k v, v < S.graph.n → v ∈ D.innerHVerts (f k) → marks.getD v 0 ≠ 0) →
      ∀ (hw_sub : 2 ≤ w_sub),
      ¬ ∃ ℛ : Finset (List ℕ),
        IsFamilyLinkage H.adj (flatConsecutiveFamily hw_sub (fun k => 𝒢 (f k))) ℛ ∧
          ℛ.card = p ^ 3 := by
  classical
  intro r0 U hsub H 𝒢 hverts w_sub f hf hkeep hw_sub
  obtain ⟨v, hv⟩ := D.ccStripInnerColumnVerts_nonempty ⟨0, D.hw_pos⟩
  obtain ⟨hvbound, hvcol⟩ := (D.mem_ccStripInnerColumnVerts _ v).mp hv
  let d : {v : Fin S.graph.n // v.1 ∈ U} :=
    ⟨⟨v, hvbound⟩, cc_ft_innerHVerts_sub_CI0 D _ v hvcol⟩
  let cols : Fin w → FinSubgraph (flatFiniteInducedGraph S.graph U) := fun i => {
    verts := flatFiniteColumnVerts S.graph U (D.innerHVerts i)
    adj := ⊥
    le := bot_le
    mem_of_adj := fun h => False.elim h }
  have hcols : ∀ i u, u ∈ (cols i).verts ↔ u.1.1 ∈ D.innerHVerts i := fun i u => by
    simp only [cols, flatFiniteColumnVerts, Finset.mem_filter, Finset.mem_univ, true_and]
  have hdisj : ∀ i j : Fin w, i ≠ j → Disjoint (cols i).verts (cols j).verts := by
    intro i j hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (cc_ft_innerHVerts_disj_col D i j hne x.1.1 ((hcols i x).mp hx)).2
      ((hcols j x).mp hy)
  have hno := D.ccStrip_flatInner_no_family_linkage hCyl hp hps hnoKp cols hcols hdisj f hf hw_sub
  let vertexMap := flatNativeRegionMap S.graph marks U hsub d
  have hinj := flatNativeRegionMap_injOn S.graph marks U hsub d
  have himage : ∀ k, ((𝒢 (f k)).verts).image vertexMap = (cols (f k)).verts := by
    intro k; rw [hverts]
    exact flatNativeRegionMap_column S.graph marks U (D.innerHVerts (f k)) hsub d (hkeep k)
  have hfamily := flatConsecutiveFamily_image hw_sub (fun k => 𝒢 (f k))
    (fun k => cols (f k)) vertexMap himage
  have hbound : ∀ A ∈ flatConsecutiveFamily hw_sub (fun k => 𝒢 (f k)), ∀ x ∈ A, x < H.n := by
    intro A hA x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hA
    rcases Finset.mem_union.mp hx with hx | hx <;>
      (rw [hverts] at hx; exact flatNativeColumnVerts_bounded S.graph marks _ hx)
  rintro ⟨ℛ, hℛ, hcard⟩
  have hpaths := flatFamilyLinkage_native_bounded (Wram.inducedGraph_isValid hS.1 marks) hℛ
  have hmap := flatFamilyLinkage_map_on hinj
    (fun hi hj h => flatNativeRegionMap_adj hS.1 marks U hsub d hi hj h)
    hbound hℛ hpaths
  rw [hfamily] at hmap
  have hsize := flatPathFamily_map_card_on hinj ℛ hpaths
  exact hno ⟨ℛ.image (List.map vertexMap), hmap, hsize.trans hcard⟩

/-! ## 3. Component-count bound for `D.innerHVerts i \ Z` -/

private lemma ccJe_path_minus_Z_pieces_aux (compOf : ℕ → ℕ) (Z : Finset ℕ) :
    ∀ (P : List ℕ), P.Nodup →
      (∀ i (hi : i + 1 < P.length), P[i]'(by wr_omega) ∉ Z → P[i + 1]'hi ∉ Z →
        compOf (P[i]'(by wr_omega)) = compOf (P[i + 1]'hi)) →
      ∃ comps : Finset ℕ,
        comps.card ≤ (P.toFinset ∩ Z).card +
          (if P.head?.any (fun v => decide (v ∉ Z)) then 1 else 0) ∧
        ∀ v ∈ P, v ∉ Z → compOf v ∈ comps := by
  classical
  intro P
  induction P with
  | nil => intro _ _; exact ⟨∅, by simp, fun _ h => by simp at h⟩
  | cons a t ih =>
    intro hnd hconsec
    obtain ⟨hat, ht_nd⟩ := List.nodup_cons.mp hnd
    have ht_consec : ∀ i (hi : i + 1 < t.length), t[i]'(by wr_omega) ∉ Z → t[i + 1]'hi ∉ Z →
        compOf (t[i]'(by wr_omega)) = compOf (t[i + 1]'hi) :=
      fun i hi h1 h2 => hconsec (i + 1) (by simp; wr_omega) h1 h2
    obtain ⟨comps, hcard, hmem⟩ := ih ht_nd ht_consec
    by_cases haZ : a ∈ Z
    · refine ⟨comps, ?_, fun v hv hvZ => ?_⟩
      · have hnot : a ∉ t.toFinset ∩ Z := fun h => hat (List.mem_toFinset.mp (Finset.mem_inter.mp h).1)
        have hins : (a :: t).toFinset ∩ Z = insert a (t.toFinset ∩ Z) := by
          ext x; simp only [List.toFinset_cons, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxt, hxZ⟩
            · left; rfl
            · right; exact ⟨hxt, hxZ⟩
          · rintro (rfl | ⟨hxt, hxZ⟩)
            · exact ⟨Or.inl rfl, haZ⟩
            · exact ⟨Or.inr hxt, hxZ⟩
        have hhead : ((a :: t).head?.any (fun v => decide (v ∉ Z))) = false := by simp [haZ]
        rw [hins, Finset.card_insert_of_notMem hnot, hhead]
        split_ifs at hcard ⊢ <;> wr_omega
      · rcases List.mem_cons.mp hv with rfl | hvt
        · exact (hvZ haZ).elim
        · exact hmem v hvt hvZ
    · have hinter : (a :: t).toFinset ∩ Z = t.toFinset ∩ Z := by
        ext x; simp only [List.toFinset_cons, Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxt, hxZ⟩
          · exact (haZ hxZ).elim
          · exact ⟨hxt, hxZ⟩
        · rintro ⟨hxt, hxZ⟩; exact ⟨Or.inr hxt, hxZ⟩
      have hhead : ((a :: t).head?.any (fun v => decide (v ∉ Z))) = true := by simp [haZ]
      cases t with
      | nil =>
        refine ⟨{compOf a}, ?_, fun v hv _ => ?_⟩
        · rw [hinter, hhead]; simp
        · simp only [List.mem_singleton] at hv; subst hv; simp
      | cons b t' =>
        by_cases hbZ : b ∈ Z
        · refine ⟨insert (compOf a) comps, ?_, fun v hv hvZ => ?_⟩
          · have hthead : ((b :: t').head?.any (fun v => decide (v ∉ Z))) = false := by simp [hbZ]
            rw [hthead] at hcard; rw [hinter, hhead]
            have := Finset.card_insert_le (compOf a) comps
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard
            simp only [↓reduceIte]; wr_omega
          · rcases List.mem_cons.mp hv with rfl | hvt
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hmem v hvt hvZ)
        · have hab : compOf a = compOf b := hconsec 0 (by simp) haZ hbZ
          have hb_mem : compOf b ∈ comps := hmem b (List.mem_cons_self ..) hbZ
          refine ⟨comps, ?_, fun v hv hvZ => ?_⟩
          · have hthead : ((b :: t').head?.any (fun v => decide (v ∉ Z))) = true := by simp [hbZ]
            rw [hthead] at hcard; rw [hinter, hhead]; exact hcard
          · rcases List.mem_cons.mp hv with rfl | hvt
            · exact hab ▸ hb_mem
            · exact hmem v hvt hvZ

private lemma ccJe_path_minus_Z_pieces (compOf : ℕ → ℕ) (Z : Finset ℕ)
    {P : List ℕ} (hnd : P.Nodup)
    (hconsec : ∀ i (hi : i + 1 < P.length), P[i]'(by wr_omega) ∉ Z → P[i + 1]'hi ∉ Z →
      compOf (P[i]'(by wr_omega)) = compOf (P[i + 1]'hi)) :
    ∃ comps : Finset ℕ,
      comps.card ≤ (P.toFinset ∩ Z).card + 1 ∧
      ∀ v ∈ P, v ∉ Z → compOf v ∈ comps := by
  obtain ⟨comps, hcard, hmem⟩ := ccJe_path_minus_Z_pieces_aux compOf Z P hnd hconsec
  refine ⟨comps, ?_, hmem⟩
  split_ifs at hcard <;> wr_omega

private lemma ccJe_path_minus_Z_const (compOf : ℕ → ℕ) (Z : Finset ℕ) :
    ∀ (P : List ℕ),
      (∀ v ∈ P, v ∉ Z) →
      (∀ i (hi : i + 1 < P.length), P[i]'(by wr_omega) ∉ Z → P[i + 1]'hi ∉ Z →
        compOf (P[i]'(by wr_omega)) = compOf (P[i + 1]'hi)) →
      ∀ u ∈ P, ∀ v ∈ P, compOf u = compOf v := by
  intro P
  induction P with
  | nil => intro _ _ _ hu; simp at hu
  | cons a t ih =>
    intro hnoZ hconsec u hu v hv
    have ht_noZ : ∀ x ∈ t, x ∉ Z := fun x hx => hnoZ x (List.mem_cons_of_mem _ hx)
    have ht_consec : ∀ i (hi : i + 1 < t.length), t[i]'(by wr_omega) ∉ Z → t[i + 1]'hi ∉ Z →
        compOf (t[i]'(by wr_omega)) = compOf (t[i + 1]'hi) :=
      fun i hi h1 h2 => hconsec (i + 1) (by simp; wr_omega) h1 h2
    have hconst_t := ih ht_noZ ht_consec
    cases t with
    | nil => simp only [List.mem_singleton] at hu hv; rw [hu, hv]
    | cons b t' =>
      have hab : compOf a = compOf b :=
        hconsec 0 (by simp) (hnoZ a (List.mem_cons_self ..)) (ht_noZ b (List.mem_cons_self ..))
      rcases List.mem_cons.mp hu with rfl | hut <;> rcases List.mem_cons.mp hv with rfl | hvt
      · rfl
      · exact hab.trans (hconst_t b (List.mem_cons_self ..) v hvt)
      · exact (hconst_t u hut b (List.mem_cons_self ..)).trans hab.symm
      · exact hconst_t u hut v hvt

private lemma ccJe_cycle_adj_rot {G : Graph} {C : Cycle} (hC : C.IsCycleIn G)
    (hL2 : 2 ≤ C.verts.length) (rot k : ℕ) :
    let L := C.verts.length
    G.adj.Adj ((C.verts.rotate rot)[k % L]'(by rw [List.length_rotate]; exact Nat.mod_lt _ hC.1))
      ((C.verts.rotate rot)[(k + 1) % L]'(by rw [List.length_rotate]; exact Nat.mod_lt _ hC.1)) := by
  intro L
  have hL : 0 < L := hC.1
  have hmod1 : (k % L + rot) % L = (k + rot) % L := by rw [Nat.mod_add_mod]
  have hmod2 : ((k + 1) % L + rot) % L = ((k + rot) % L + 1) % L := by
    rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; wr_omega
  rw [List.getElem_rotate, List.getElem_rotate]
  have hge1 : C.verts[(k % L + rot) % L]'(Nat.mod_lt _ hL) = C.verts[(k + rot) % L]'(Nat.mod_lt _ hL) := by congr 1
  have hge2 : C.verts[((k + 1) % L + rot) % L]'(Nat.mod_lt _ hL) =
      C.verts[((k + rot) % L + 1) % L]'(Nat.mod_lt _ hL) := by congr 1
  rw [hge1, hge2]
  let idx : Fin C.edges.length := ⟨(k + rot) % L, by rw [hC.2.1]; exact Nat.mod_lt _ hL⟩
  have hlt := hC.edge_lt idx
  have hjoin := hC.edge_joins idx
  have hne : C.verts[(k + rot) % L]'(Nat.mod_lt _ hL) ≠ C.verts[((k + rot) % L + 1) % L]'(Nat.mod_lt _ hL) := by
    intro heq
    have hidx := (hC.2.2.1.getElem_inj_iff).mp heq
    have hm := Nat.mod_lt (k + rot) hL
    by_cases hlast : (k + rot) % L + 1 < L
    · rw [Nat.mod_eq_of_lt hlast] at hidx; wr_omega
    · have : (k + rot) % L + 1 = L := by wr_omega
      rw [this, Nat.mod_self] at hidx; wr_omega
  exact ⟨hne, G.edge ⟨C.edges[idx], hlt⟩, List.getElem_mem hlt, hjoin⟩

private lemma ccJe_path_adj_step {G : Graph} {V E : Set ℕ} {P : Path}
    (hP : P.IsPathIn G V E) (k : ℕ) (hk : k + 1 < P.verts.length) :
    G.adj.Adj (P.verts[k]'(by wr_omega)) (P.verts[k + 1]'hk) := by
  have he : k < P.edges.length := by have := hP.2.2.1; wr_omega
  obtain ⟨hm, _, hj⟩ := hP.2.2.2.2 ⟨k, he⟩
  rw [List.getD_eq_getElem _ _ (by wr_omega : k < P.verts.length),
      List.getD_eq_getElem _ _ hk] at hj
  have hne : P.verts[k]'(by wr_omega) ≠ P.verts[k + 1]'hk := fun h => by
    have := (hP.2.1.getElem_inj_iff).mp h; wr_omega
  exact ⟨hne, G.edge ⟨P.edges[k]'he, hm⟩, List.getElem_mem hm, hj⟩

/-- Removing `Z` splits one crosscap column `D.innerHVerts i` into at most
`1 + 3 * |(D.ccStripInnerColumnVerts i) ∩ Z|` values of any component map `compOf` that is constant
across `S.graph`-edges inside `D.innerHVerts i \ Z`. -/
theorem ccStripInnerHVerts_minus_Z_comp_bound
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (i : Fin w) (Z : Finset ℕ) (compOf : ℕ → ℕ)
    (hcomp : ∀ u v, u ∈ D.innerHVerts i → v ∈ D.innerHVerts i →
      u ∉ Z → v ∉ Z → S.graph.adj.Adj u v → compOf u = compOf v) :
    ((D.ccStripInnerColumnVerts i \ Z).image compOf).card ≤
      1 + 3 * (D.ccStripInnerColumnVerts i ∩ Z).card := by
  classical
  let r0 : Fin s := ⟨0, hs⟩
  let ov := (D.ringCyc r0).verts.rotate (D.rot r0)
  let P1 := (pathSlice (D.pO i) (D.xLo i r0) (D.yHi i r0)
    (by have := D.hxy_ord i r0; wr_omega) (D.hxy_ord i r0).2.2.2.2).verts
  let qX : Fin (2 * w) := ⟨i.1, by wr_omega⟩
  let qY : Fin (2 * w) := ⟨w + i.1, by wr_omega⟩
  let P2 := D.ring0Arc qX
  let P3 := D.ring0Arc qY
  have hP1_sub : ∀ v ∈ P1, v ∈ D.innerHVerts i := fun v hv => Or.inl hv
  have hP2_sub : ∀ v ∈ P2, v ∈ D.innerHVerts i := fun v hv => Or.inr (Or.inl hv)
  have hP3_sub : ∀ v ∈ P3, v ∈ D.innerHVerts i := fun v hv => Or.inr (Or.inr hv)
  have hS_eq : D.ccStripInnerColumnVerts i = P1.toFinset ∪ P2.toFinset ∪ P3.toFinset := by
    ext v
    simp only [D.mem_ccStripInnerColumnVerts, Finset.mem_union, List.mem_toFinset]
    constructor
    · rintro ⟨_, h1 | h2 | h3⟩
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
    · rintro ((h1 | h2) | h3)
      · have hlt : v < S.graph.n := by
          rcases (pathSlice_verts_mem _ _ _).mp h1 with ⟨k, _, _, hk, rfl⟩
          exact (D.hpO_path i).1.2.2.2.1 _ (List.getElem_mem hk)
        exact ⟨hlt, Or.inl h1⟩
      · have hlt : v < S.graph.n := by
          rcases List.mem_ofFn.mp h2 with ⟨d, rfl⟩
          exact (hN.grounded r0).1.2.2.2.2.1 _
            ((D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem _)))
        exact ⟨hlt, Or.inr (Or.inl h2)⟩
      · have hlt : v < S.graph.n := by
          rcases List.mem_ofFn.mp h3 with ⟨d, rfl⟩
          exact (hN.grounded r0).1.2.2.2.2.1 _
            ((D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem _)))
        exact ⟨hlt, Or.inr (Or.inr h3)⟩
  have hP1_nd : P1.Nodup := by
    have hnd := (D.hpO_path i).1.2.1
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    have h1 := pathSlice_getElem (P := D.pO i) (lo := D.xLo i r0) (hi := D.yHi i r0)
      (by have := D.hxy_ord i r0; wr_omega) (D.hxy_ord i r0).2.2.2.2 a.1 a.2
    have h2 := pathSlice_getElem (P := D.pO i) (lo := D.xLo i r0) (hi := D.yHi i r0)
      (by have := D.hxy_ord i r0; wr_omega) (D.hxy_ord i r0).2.2.2.2 b.1 b.2
    change P1[a.1]'a.2 = P1[b.1]'b.2 at hab
    rw [h1, h2] at hab
    have := (hnd.getElem_inj_iff).mp hab
    exact Fin.ext (by wr_omega)
  have hov_nd : ov.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r0).2.2.1
  have hring_nd : ∀ q : Fin (2 * w), (D.ring0Arc q).Nodup := by
    intro q; unfold CrosscapOrthTransData.ring0Arc
    rw [List.nodup_ofFn]; intro a b hab
    have := (hov_nd.getElem_inj_iff).mp hab; exact Fin.ext (by wr_omega)
  have hP2_nd : P2.Nodup := hring_nd qX
  have hP3_nd : P3.Nodup := hring_nd qY
  have hL2 : 2 ≤ (D.ringCyc r0).verts.length := by
    have hw := D.hw_pos
    have hst := D.hc_strict r0 (show (⟨0, by wr_omega⟩ : Fin (2 * w)) < ⟨1, by wr_omega⟩ from
      Fin.mk_lt_mk.mpr (by wr_omega))
    have hb := D.hc_bounds r0 ⟨1, by wr_omega⟩; wr_omega
  have hP1_consec : ∀ k (hk : k + 1 < P1.length), P1[k]'(by wr_omega) ∉ Z → P1[k + 1]'hk ∉ Z →
      compOf (P1[k]'(by wr_omega)) = compOf (P1[k + 1]'hk) := by
    intro k hk h1 h2
    have hlen : P1.length = D.yHi i r0 - D.xLo i r0 + 1 := pathSlice_length ..
    have he1 := pathSlice_getElem (P := D.pO i) (lo := D.xLo i r0) (hi := D.yHi i r0)
      (by have := D.hxy_ord i r0; wr_omega) (D.hxy_ord i r0).2.2.2.2 k (by wr_omega : k < P1.length)
    have he2 := pathSlice_getElem (P := D.pO i) (lo := D.xLo i r0) (hi := D.yHi i r0)
      (by have := D.hxy_ord i r0; wr_omega) (D.hxy_ord i r0).2.2.2.2 (k + 1) hk
    have hadj : S.graph.adj.Adj (P1[k]'(by wr_omega)) (P1[k + 1]'hk) := by
      rw [he1, he2]
      have hidx : D.xLo i r0 + k + 1 < (D.pO i).verts.length := by
        have := (D.hxy_ord i r0).2.2.2.2; wr_omega
      have hstep := ccJe_path_adj_step (D.hpO_path i).1 (D.xLo i r0 + k) hidx
      simpa only [Nat.add_assoc] using hstep
    exact hcomp _ _ (hP1_sub _ (List.getElem_mem _)) (hP1_sub _ (List.getElem_mem _)) h1 h2 hadj
  have hring_consec : ∀ q : Fin (2 * w), (∀ v ∈ D.ring0Arc q, v ∈ D.innerHVerts i) →
      ∀ k (hk : k + 1 < (D.ring0Arc q).length),
        (D.ring0Arc q)[k]'(by wr_omega) ∉ Z → (D.ring0Arc q)[k + 1]'hk ∉ Z →
        compOf ((D.ring0Arc q)[k]'(by wr_omega)) = compOf ((D.ring0Arc q)[k + 1]'hk) := by
    intro q hsub k hk h1 h2
    have hlt_len : D.cLo r0 q + k + 1 < (D.ringCyc r0).verts.length := by
      unfold CrosscapOrthTransData.ring0Arc at hk; simp only [List.length_ofFn] at hk
      have hb := D.hc_bounds r0 q
      split_ifs at hk with hq1
      · have hs' := D.hc_strict r0 (show q < ⟨q.1 + 1, hq1⟩ from Fin.mk_lt_mk.mpr (by wr_omega))
        have hb2 := D.hc_bounds r0 ⟨q.1 + 1, hq1⟩; dsimp only [r0] at *; wr_omega
      · dsimp only [r0] at *; wr_omega
    have hadj_rot := ccJe_cycle_adj_rot (D.hringCyc_isCycle r0) hL2 (D.rot r0) (D.cLo r0 q + k)
    simp only [Nat.mod_eq_of_lt (by wr_omega : D.cLo r0 q + k < (D.ringCyc r0).verts.length),
      Nat.mod_eq_of_lt hlt_len] at hadj_rot
    have hget1 : (D.ring0Arc q)[k]'(by wr_omega) = ov[D.cLo r0 q + k]'(by rw [List.length_rotate]; wr_omega) := by
      simp only [CrosscapOrthTransData.ring0Arc, List.getElem_ofFn]; rfl
    have hget2 : (D.ring0Arc q)[k + 1]'hk = ov[D.cLo r0 q + k + 1]'(by rw [List.length_rotate]; wr_omega) := by
      simp only [CrosscapOrthTransData.ring0Arc, List.getElem_ofFn]; congr 1
    have hadj : S.graph.adj.Adj ((D.ring0Arc q)[k]'(by wr_omega)) ((D.ring0Arc q)[k + 1]'hk) := by
      rw [hget1, hget2]; exact hadj_rot
    exact hcomp _ _ (hsub _ (List.getElem_mem _)) (hsub _ (List.getElem_mem _)) h1 h2 hadj
  have hP2_consec := hring_consec qX hP2_sub
  have hP3_consec := hring_consec qY hP3_sub
  have hP23_disj : Disjoint P2.toFinset P3.toFinset := by
    refine Finset.disjoint_left.mpr fun v hv2 hv3 => ?_
    rw [List.mem_toFinset] at hv2 hv3
    dsimp only [P2, P3] at hv2 hv3
    unfold CrosscapOrthTransData.ring0Arc at hv2 hv3
    rcases List.mem_ofFn.mp hv2 with ⟨d2, rfl⟩
    rcases List.mem_ofFn.mp hv3 with ⟨d3, h3⟩
    have hidx := (hov_nd.getElem_inj_iff).mp h3
    have hqX1 : qX.1 + 1 < 2 * w := by dsimp only [qX]; wr_omega
    have hd2 := d2.2
    split_ifs at hd2
    have hle : D.cLo r0 ⟨qX.1 + 1, hqX1⟩ ≤ D.cLo r0 qY := by
      by_cases he : qX.1 + 1 = qY.1
      · have : (⟨qX.1 + 1, hqX1⟩ : Fin (2 * w)) = qY := Fin.ext he; rw [this]
      · have hlt_q : (⟨qX.1 + 1, hqX1⟩ : Fin (2 * w)) < qY := by
          apply Fin.lt_def.mpr
          have h1 : qX.1 = i.1 := rfl
          have h2 : qY.1 = w + i.1 := rfl
          have hi := i.2
          change qX.1 + 1 < qY.1
          wr_omega
        have hs' := D.hc_strict r0 hlt_q
        have hb := D.hc_bounds r0 ⟨qX.1 + 1, hqX1⟩; wr_omega
    have hs0 := D.hc_strict r0 (show qX < ⟨qX.1 + 1, hqX1⟩ from Fin.lt_def.mpr (by dsimp only [qX]; wr_omega))
    have hb0 := D.hc_bounds r0 qX
    dsimp only [r0] at *; wr_omega
  have hvx_lt : D.cLo r0 qX < ov.length := by
    rw [List.length_rotate]; have := D.hc_bounds r0 qX; wr_omega
  have hvy_lt : D.cLo r0 qY < ov.length := by
    rw [List.length_rotate]; have := D.hc_bounds r0 qY; wr_omega
  let vx := ov[D.cLo r0 qX]'hvx_lt
  let vy := ov[D.cLo r0 qY]'hvy_lt
  have hvx_P2 : vx ∈ P2 := by
    unfold P2 CrosscapOrthTransData.ring0Arc; rw [List.mem_ofFn]
    exact ⟨⟨0, by wr_omega⟩, by simp [vx, ov, r0]⟩
  have hvy_P3 : vy ∈ P3 := by
    unfold P3 CrosscapOrthTransData.ring0Arc; rw [List.mem_ofFn]
    exact ⟨⟨0, by wr_omega⟩, by simp [vy, ov, r0]⟩
  have hvx_P1 : vx ∈ P1 := by
    obtain ⟨k, hk1, hk2, hklt, heq⟩ := (D.hc_mem_X r0 i vx).mpr
      ⟨D.cLo r0 qX, le_rfl, (D.hc_bounds r0 qX).1, hvx_lt, rfl⟩
    have ho := D.hxy_ord i r0
    exact (pathSlice_verts_mem _ _ _).mpr ⟨k, hk1, by wr_omega, hklt, heq⟩
  have hvy_P1 : vy ∈ P1 := by
    obtain ⟨k, hk1, hk2, hklt, heq⟩ := (D.hc_mem_Y r0 i vy).mpr
      ⟨D.cLo r0 qY, le_rfl, (D.hc_bounds r0 qY).1, hvy_lt, rfl⟩
    have ho := D.hxy_ord i r0
    exact (pathSlice_verts_mem _ _ _).mpr ⟨k, by wr_omega, hk2, hklt, heq⟩
  have hvx_ne_vy : vx ≠ vy := fun h =>
    Finset.disjoint_left.mp hP23_disj (List.mem_toFinset.mpr hvx_P2)
      (List.mem_toFinset.mpr (h ▸ hvy_P3))
  let k := (D.ccStripInnerColumnVerts i ∩ Z).card
  let k1 := (P1.toFinset ∩ Z).card
  let k2 := (P2.toFinset ∩ Z).card
  let k3 := (P3.toFinset ∩ Z).card
  have hk1_le : k1 ≤ k := by
    apply Finset.card_le_card; rw [hS_eq]
    intro x hx; rw [Finset.mem_inter] at hx ⊢
    exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hx.1), hx.2⟩
  have hk23_le : k2 + k3 ≤ k := by
    have hdisj : Disjoint (P2.toFinset ∩ Z) (P3.toFinset ∩ Z) :=
      hP23_disj.mono Finset.inter_subset_left Finset.inter_subset_left
    rw [← Finset.card_union_of_disjoint hdisj]
    apply Finset.card_le_card; rw [hS_eq]
    intro x hx
    rcases Finset.mem_union.mp hx with h | h <;> rw [Finset.mem_inter] at h ⊢
    · exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ h.1), h.2⟩
    · exact ⟨Finset.mem_union_right _ h.1, h.2⟩
  by_cases hk0 : k = 0
  · have hnoZ : ∀ v ∈ D.ccStripInnerColumnVerts i, v ∉ Z := fun v hv hvZ => by
      have hpos : 0 < k := Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hv, hvZ⟩⟩
      wr_omega
    have h1 := ccJe_path_minus_Z_const compOf Z P1 (fun v hv => hnoZ v (by rw [hS_eq]; simp [hv])) hP1_consec
    have h2 := ccJe_path_minus_Z_const compOf Z P2 (fun v hv => hnoZ v (by rw [hS_eq]; simp [hv])) hP2_consec
    have h3 := ccJe_path_minus_Z_const compOf Z P3 (fun v hv => hnoZ v (by rw [hS_eq]; simp [hv])) hP3_consec
    have hsub : (D.ccStripInnerColumnVerts i \ Z).image compOf ⊆ {compOf vx} := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨v, hv, rfl⟩
      have hvS := (Finset.mem_sdiff.mp hv).1
      rw [hS_eq] at hvS; rw [Finset.mem_singleton]
      rcases Finset.mem_union.mp hvS with h12 | hv3
      · rcases Finset.mem_union.mp h12 with hv1 | hv2
        · exact h1 v (List.mem_toFinset.mp hv1) vx hvx_P1
        · exact h2 v (List.mem_toFinset.mp hv2) vx hvx_P2
      · exact (h3 v (List.mem_toFinset.mp hv3) vy hvy_P3).trans (h1 vy hvy_P1 vx hvx_P1)
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hle
    change _ ≤ 1 + 3 * k; wr_omega
  · obtain ⟨C1, hC1_card, hC1_mem⟩ := ccJe_path_minus_Z_pieces compOf Z hP1_nd hP1_consec
    obtain ⟨C2, hC2_card, hC2_mem⟩ := ccJe_path_minus_Z_pieces compOf Z hP2_nd hP2_consec
    obtain ⟨C3, hC3_card, hC3_mem⟩ := ccJe_path_minus_Z_pieces compOf Z hP3_nd hP3_consec
    have hsub : (D.ccStripInnerColumnVerts i \ Z).image compOf ⊆ C1 ∪ C2 ∪ C3 := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨v, hv, rfl⟩
      obtain ⟨hvS, hvZ⟩ := Finset.mem_sdiff.mp hv
      rw [hS_eq] at hvS
      rcases Finset.mem_union.mp hvS with h12 | hv3
      · rcases Finset.mem_union.mp h12 with hv1 | hv2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hC1_mem v (List.mem_toFinset.mp hv1) hvZ))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hC2_mem v (List.mem_toFinset.mp hv2) hvZ))
      · exact Finset.mem_union_right _ (hC3_mem v (List.mem_toFinset.mp hv3) hvZ)
    have hle_u := Finset.card_le_card hsub
    by_cases hk1 : k = 1
    · have hnotboth : vx ∉ Z ∨ vy ∉ Z := by
        by_contra hboth; push Not at hboth
        have h2sub : ({vx, vy} : Finset ℕ) ⊆ D.ccStripInnerColumnVerts i ∩ Z := by
          intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨by rw [hS_eq]; simp [hvx_P1], hboth.1⟩
          · exact Finset.mem_inter.mpr ⟨by rw [hS_eq]; simp [hvy_P1], hboth.2⟩
        have hcard2 := Finset.card_le_card h2sub
        rw [Finset.card_pair hvx_ne_vy] at hcard2
        change 2 ≤ k at hcard2; wr_omega
      rcases hnotboth with hvxZ | hvyZ
      · have hinter_pos : 1 ≤ (C1 ∩ C2).card :=
          Finset.card_pos.mpr ⟨compOf vx, Finset.mem_inter.mpr ⟨hC1_mem vx hvx_P1 hvxZ, hC2_mem vx hvx_P2 hvxZ⟩⟩
        have hu12 := Finset.card_union_add_card_inter C1 C2
        have hu123 := Finset.card_union_le (C1 ∪ C2) C3
        change _ ≤ 1 + 3 * k; wr_omega
      · have hinter_pos : 1 ≤ (C1 ∩ C3).card :=
          Finset.card_pos.mpr ⟨compOf vy, Finset.mem_inter.mpr ⟨hC1_mem vy hvy_P1 hvyZ, hC3_mem vy hvy_P3 hvyZ⟩⟩
        have hu13 := Finset.card_union_add_card_inter C1 C3
        have hcomm : C1 ∪ C2 ∪ C3 = (C1 ∪ C3) ∪ C2 := by ext x; simp only [Finset.mem_union]; tauto
        rw [hcomm] at hle_u
        have hu132 := Finset.card_union_le (C1 ∪ C3) C2
        change _ ≤ 1 + 3 * k; wr_omega
    · have hk2 : 2 ≤ k := by wr_omega
      have hu12 := Finset.card_union_le C1 C2
      have hu123 := Finset.card_union_le (C1 ∪ C2) C3
      change _ ≤ 1 + 3 * k; wr_omega

/-! ## 4. Pass 1 and Pass 2 preconditions -/

theorem ccStripNativeInnerColumns_count_le
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (M_CI0 : List ℕ)
    (hM_CI0 : ∀ v < S.graph.n, M_CI0.getD v 0 ≠ 0 ↔
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts) :
    w ≤ (inducedGraph S.graph M_CI0).n := by
  classical
  let H₁ := inducedGraph S.graph M_CI0
  have hne : ∀ i : Fin w, ∃ u < H₁.n, (inducedOrigV S.graph M_CI0).getD u 0 ∈ D.innerHVerts i := by
    intro i
    obtain ⟨v, hv⟩ := D.ccStripInnerColumnVerts_nonempty i
    obtain ⟨hvlt, hvcol⟩ := (D.mem_ccStripInnerColumnVerts i v).mp hv
    have hvCI0 := cc_ft_innerHVerts_sub_CI0 D i v hvcol
    have hm : markPred M_CI0 v = true := by
      simp only [markPred, decide_eq_true_eq]; exact (hM_CI0 v hvlt).mpr hvCI0
    refine ⟨subNewId (markPred M_CI0) v, subNewId_lt hvlt hm, ?_⟩
    rw [inducedOrigV, subOrigV_getD_subNewId hvlt hm]; exact hvcol
  choose f hf_lt hf_col using hne
  have hinj : Function.Injective (fun i : Fin w => (⟨f i, hf_lt i⟩ : Fin H₁.n)) := by
    intro i j heq
    have hfij : f i = f j := congrArg Fin.val heq
    by_contra hne_ij
    exact (cc_ft_innerHVerts_disj_col D i j hne_ij _ (hf_col i)).2 (hfij ▸ hf_col j)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj

theorem ccStripNativeSubColumns_count_le
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (M_sub : List ℕ) {w_sub : ℕ} (f₁ : Fin w_sub → Fin w) (hf₁ : StrictMono f₁)
    (hkeep : ∀ k v, v < S.graph.n → v ∈ D.innerHVerts (f₁ k) → M_sub.getD v 0 ≠ 0) :
    w_sub ≤ (inducedGraph S.graph M_sub).n := by
  classical
  let H₂ := inducedGraph S.graph M_sub
  have hne : ∀ k : Fin w_sub, ∃ u < H₂.n, (inducedOrigV S.graph M_sub).getD u 0 ∈ D.innerHVerts (f₁ k) := by
    intro k
    obtain ⟨v, hv⟩ := D.ccStripInnerColumnVerts_nonempty (f₁ k)
    obtain ⟨hvlt, hvcol⟩ := (D.mem_ccStripInnerColumnVerts (f₁ k) v).mp hv
    have hm : markPred M_sub v = true := by
      simp only [markPred, decide_eq_true_eq]; exact hkeep k v hvlt hvcol
    refine ⟨subNewId (markPred M_sub) v, subNewId_lt hvlt hm, ?_⟩
    rw [inducedOrigV, subOrigV_getD_subNewId hvlt hm]; exact hvcol
  choose g hg_lt hg_col using hne
  have hinj : Function.Injective (fun k : Fin w_sub => (⟨g k, hg_lt k⟩ : Fin H₂.n)) := by
    intro a b heq
    have hgab : g a = g b := congrArg Fin.val heq
    by_contra hne_ab
    have hne_f : f₁ a ≠ f₁ b := fun h => hne_ab (hf₁.injective h)
    exact (cc_ft_innerHVerts_disj_col D (f₁ a) (f₁ b) hne_f _ (hg_col a)).2 (hgab ▸ hg_col b)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj

/-- All graph/family/label preconditions of `flatForestSearchSpec` for Pass 1 on
`H₁ = inducedGraph S.graph M_CI0` in the crosscap case. -/
theorem ccStripPass1_pre
    {S : Society} (hS : S.IsValid) {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {p : ℕ} (hp : 5 ≤ p) (hps : p < s) (hw2 : 2 ≤ w)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph)
    (M_CI0 labels₁ : List ℕ)
    (hM_CI0 : ∀ v < S.graph.n, M_CI0.getD v 0 ≠ 0 ↔
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts)
    (hlab_len : labels₁.length = (inducedGraph S.graph M_CI0).n)
    (hlab_val : ∀ u < (inducedGraph S.graph M_CI0).n,
      labels₁.getD u 0 = D.ccStripInnerColumnLabels.getD ((inducedOrigV S.graph M_CI0).getD u 0) 0) :
    let H₁ := inducedGraph S.graph M_CI0
    let parts₁ : Fin w → Finset ℕ := fun i => flatNativeColumnVerts S.graph M_CI0 (D.innerHVerts i)
    let 𝒜₁ := flatConsecutiveFamily hw2 (fun i : Fin w => flatNativeColSubgraph S.graph M_CI0 (D.innerHVerts i))
    H₁.IsValid ∧ 0 < w ∧ labels₁.length = H₁.n ∧
    (∀ u < H₁.n, labels₁.getD u 0 ≤ w) ∧
    (∀ u < H₁.n, ∀ i : Fin w, u ∈ parts₁ i ↔ labels₁.getD u 0 = i.1 + 1) ∧
    (∀ i j : Fin w, i ≠ j → Disjoint (parts₁ i) (parts₁ j)) ∧
    (∀ X ∈ 𝒜₁, ∃ k : Fin (w - 1), X = parts₁ ⟨k.1, by wr_omega⟩ ∪ parts₁ ⟨k.1 + 1, by wr_omega⟩) ∧
    (∀ u < H₁.n, labels₁.getD u 0 ≠ 0 ↔ u ∈ unionFamily 𝒜₁) ∧
    (¬ ∃ ℛ : Finset (List ℕ), IsFamilyLinkage H₁.adj 𝒜₁ ℛ ∧ ℛ.card = p ^ 3) ∧
    w ≤ H₁.n := by
  classical
  intro H₁ parts₁ 𝒜₁
  have hpart_iff : ∀ u < H₁.n, ∀ i : Fin w, u ∈ parts₁ i ↔ labels₁.getD u 0 = i.1 + 1 := by
    intro u hu i
    have horig_lt : (inducedOrigV S.graph M_CI0).getD u 0 < S.graph.n :=
      (subOrigV_getD_lt_and_pred hu).1
    rw [hlab_val u hu, D.ccStripInnerColumnLabels_eq_iff i horig_lt]
    simp only [parts₁, flatNativeColumnVerts, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩
  refine ⟨inducedGraph_isValid hS.1 M_CI0, D.hw_pos, hlab_len, ?_, hpart_iff, ?_, ?_, ?_, ?_,
    ccStripNativeInnerColumns_count_le D M_CI0 hM_CI0⟩
  · intro u hu
    rw [hlab_val u hu]
    exact D.ccStripInnerColumnLabels_le (subOrigV_getD_lt_and_pred hu).1
  · intro i j hne
    refine Finset.disjoint_left.mpr fun u hui huj => ?_
    have hu : u < H₁.n := flatNativeColumnVerts_bounded S.graph M_CI0 _ hui
    have h1 := (hpart_iff u hu i).mp hui
    have h2 := (hpart_iff u hu j).mp huj
    exact hne (Fin.ext (by wr_omega))
  · intro X hX
    rcases Finset.mem_image.mp hX with ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩
  · intro u hu
    rw [flatConsecutiveFamily_union]
    simp only [seqVerts, Finset.mem_biUnion, Finset.mem_univ, true_and, flatNativeColSubgraph]
    constructor
    · intro hne
      have hle : labels₁.getD u 0 ≤ w := by
        rw [hlab_val u hu]; exact D.ccStripInnerColumnLabels_le (subOrigV_getD_lt_and_pred hu).1
      let i : Fin w := ⟨labels₁.getD u 0 - 1, by wr_omega⟩
      exact ⟨i, (hpart_iff u hu i).mpr (by dsimp [i]; wr_omega)⟩
    · rintro ⟨i, hui⟩
      have heq := (hpart_iff u hu i).mp hui; wr_omega
  · exact D.ccStripNative_no_family_linkage hS hCyl hp hps hnoKp M_CI0 hM_CI0
      (fun i => flatNativeColSubgraph S.graph M_CI0 (D.innerHVerts i)) (fun _ => rfl)
      id strictMono_id hw2

/-- All graph/family/label preconditions of `flatForestSearchSpec` for Pass 2 on
`H₂ = inducedGraph S.graph M_2` in the crosscap case. -/
theorem ccStripPass2_pre
    {S : Society} (hS : S.IsValid) {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {p : ℕ} (hp : 5 ≤ p) (hps : p < s)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph)
    (M_2 blocked₁ labels₂ : List ℕ)
    (hM_2_sub : ∀ v < S.graph.n, M_2.getD v 0 ≠ 0 →
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts)
    {w_sub : ℕ} (hw_sub : 2 ≤ w_sub) (hw_sub_eq : w_sub = flatSurvCount blocked₁ w)
    (f₁ : Fin w_sub → Fin w) (hf₁_mono : StrictMono f₁)
    (hf₁_map : ∀ (i : Fin w) (k : Fin w_sub),
      (flatSurvColMap w blocked₁).getD i.1 0 = k.1 + 1 ↔ i = f₁ k)
    (hkeep : ∀ k v, v < S.graph.n → v ∈ D.innerHVerts (f₁ k) → M_2.getD v 0 ≠ 0)
    (hlab_len : labels₂.length = (inducedGraph S.graph M_2).n)
    (hlab_val : ∀ u < (inducedGraph S.graph M_2).n,
      labels₂.getD u 0 =
        (flatRemapLabels S.graph.n D.ccStripInnerColumnLabels (flatSurvColMap w blocked₁)).getD
          ((inducedOrigV S.graph M_2).getD u 0) 0) :
    let H₂ := inducedGraph S.graph M_2
    let parts₂ : Fin w_sub → Finset ℕ := fun k => flatNativeColumnVerts S.graph M_2 (D.innerHVerts (f₁ k))
    let 𝒜₂ := flatConsecutiveFamily hw_sub (fun k : Fin w_sub => flatNativeColSubgraph S.graph M_2 (D.innerHVerts (f₁ k)))
    H₂.IsValid ∧ 0 < w_sub ∧ labels₂.length = H₂.n ∧
    (∀ u < H₂.n, labels₂.getD u 0 ≤ w_sub) ∧
    (∀ u < H₂.n, ∀ k : Fin w_sub, u ∈ parts₂ k ↔ labels₂.getD u 0 = k.1 + 1) ∧
    (∀ k₁ k₂ : Fin w_sub, k₁ ≠ k₂ → Disjoint (parts₂ k₁) (parts₂ k₂)) ∧
    (∀ X ∈ 𝒜₂, ∃ k : Fin (w_sub - 1), X = parts₂ ⟨k.1, by wr_omega⟩ ∪ parts₂ ⟨k.1 + 1, by wr_omega⟩) ∧
    (∀ u < H₂.n, labels₂.getD u 0 ≠ 0 ↔ u ∈ unionFamily 𝒜₂) ∧
    (¬ ∃ ℛ : Finset (List ℕ), IsFamilyLinkage H₂.adj 𝒜₂ ℛ ∧ ℛ.card = p ^ 3) ∧
    w_sub ≤ H₂.n := by
  classical
  intro H₂ parts₂ 𝒜₂
  have hle_lab : ∀ u < H₂.n, labels₂.getD u 0 ≤ w_sub := by
    intro u hu
    have horig_lt : (inducedOrigV S.graph M_2).getD u 0 < S.graph.n :=
      (subOrigV_getD_lt_and_pred hu).1
    rw [hlab_val u hu, flatRemapLabels_getD _ _ _ horig_lt]
    dsimp only
    split_ifs with hz
    · wr_omega
    · have hle := D.ccStripInnerColumnLabels_le horig_lt
      have hcm := flatSurvColMap_le w blocked₁
        (show D.ccStripInnerColumnLabels.getD ((inducedOrigV S.graph M_2).getD u 0) 0 - 1 < w by wr_omega)
      wr_omega
  have hpart_iff : ∀ u < H₂.n, ∀ k : Fin w_sub, u ∈ parts₂ k ↔ labels₂.getD u 0 = k.1 + 1 := by
    intro u hu k
    have horig_lt : (inducedOrigV S.graph M_2).getD u 0 < S.graph.n :=
      (subOrigV_getD_lt_and_pred hu).1
    rw [hlab_val u hu, flatRemapLabels_getD _ _ _ horig_lt]
    dsimp only
    simp only [parts₂, flatNativeColumnVerts, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hmem⟩
      have heq := (D.ccStripInnerColumnLabels_eq_iff (f₁ k) horig_lt).mpr hmem
      rw [heq]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      exact (hf₁_map (f₁ k) k).mpr rfl
    · intro hEq
      refine ⟨hu, ?_⟩
      by_cases hz : D.ccStripInnerColumnLabels.getD ((inducedOrigV S.graph M_2).getD u 0) 0 = 0
      · rw [ite_eq_left hz] at hEq; wr_omega
      · rw [ite_eq_right hz] at hEq
        have hle := D.ccStripInnerColumnLabels_le horig_lt
        let i : Fin w := ⟨D.ccStripInnerColumnLabels.getD ((inducedOrigV S.graph M_2).getD u 0) 0 - 1, by wr_omega⟩
        have hif : i = f₁ k := (hf₁_map i k).mp hEq
        rw [← hif]
        exact (D.ccStripInnerColumnLabels_eq_iff i horig_lt).mp (by dsimp [i]; wr_omega)
  refine ⟨inducedGraph_isValid hS.1 M_2, by wr_omega, hlab_len, hle_lab, hpart_iff, ?_, ?_, ?_, ?_,
    ccStripNativeSubColumns_count_le D M_2 f₁ hf₁_mono hkeep⟩
  · intro k₁ k₂ hne
    refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
    have hu : u < H₂.n := flatNativeColumnVerts_bounded S.graph M_2 _ hu1
    have h1 := (hpart_iff u hu k₁).mp hu1
    have h2 := (hpart_iff u hu k₂).mp hu2
    exact hne (Fin.ext (by wr_omega))
  · intro X hX
    rcases Finset.mem_image.mp hX with ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩
  · intro u hu
    rw [flatConsecutiveFamily_union]
    simp only [seqVerts, Finset.mem_biUnion, Finset.mem_univ, true_and, flatNativeColSubgraph]
    constructor
    · intro hne
      have hle := hle_lab u hu
      let k : Fin w_sub := ⟨labels₂.getD u 0 - 1, by wr_omega⟩
      exact ⟨k, (hpart_iff u hu k).mpr (by dsimp [k]; wr_omega)⟩
    · rintro ⟨k, huk⟩
      have heq := (hpart_iff u hu k).mp huk; wr_omega
  · exact D.ccStripNativeSubregion_no_family_linkage hS hCyl hp hps hnoKp M_2 hM_2_sub
      (fun i => flatNativeColSubgraph S.graph M_2 (D.innerHVerts i)) (fun _ => rfl)
      f₁ hf₁_mono hkeep hw_sub

end

end MinorDecomp.Wall
