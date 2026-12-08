module

public import MinorDecomp.Society.PieceDecomp
public import MinorDecomp.Society.FrameSplit
import MinorDecomp.Society.LiftDepth
import MinorDecomp.Society.Peel
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import MinorDecomp.Wram.FastArithHook
set_option fastArith false

/-!
# Lifting cylindrical renditions through terminal partitions (Lemma 8.7, Step 9 and main theorem)

This file completes Step 9 and proves **Lemma 8.7 (Lifting through terminal partitions)** (Section
8) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version
of November 27, 2026):

> Let `s` and `d` be nonnegative integer bounds on attachment order and depth, respectively. Let
> `R` be a vertex set, and let `Ω` be a cyclic order on a subset of `R`. Suppose `G` and `J` are
> formed from the same graph on `R` and corresponding lists of pieces. Each edge is assigned to one
> piece. Distinct pieces meet only in their listed attachment vertices in `R`, and each piece has at
> most `s` attachment vertices. Corresponding pieces realize the same disjoint terminal partitions.
> Each piece of `J` is a clique on the attachment set or is connected and has an interior component
> adjacent to every attachment vertex. Given a depth-`d` cylindrical rendition of a society
> `(J, Ω)` that has no vortex-free disk rendition, find a cylindrical rendition of `(G, Ω)` of
> depth at most `d + 2⌊s/2⌋ + 6`, in linear represented time for fixed `s`.

## Proof summary (Step 9)

Given the mixed cylindrical rendition `FS.R_new` of `(I.M_graph, I.Ω)` with vortex `c_new` on `D`
and depth at most `I.d + 2 * (I.s / 2) + 6` (from Steps 1–8 in `CapSetup`, `Cap`, `Frame`,
`FrameSplit`, and `LiftDepth`):

1. Relabel every non-remaining, non-dummy vertex of `I.M_graph` into `I.G` via `toG I` (fixing `R`
   and mapping exterior `P_G` piece vertices from their `assembleEmb` IDs to `I.A_G.emb`), and map
   every non-remaining edge of `I.M_graph` bijectively to the non-remaining edges of `I.G` via
   `toGEdge I`.
2. Replace the remaining `P_J` pieces inside the new vortex cell `c_new` by the original remaining
   `P_G` pieces to form `c_new_G`, and relabel `FS.R_new.map` and every non-vortex cell of
   `FS.R_new` via `toG I` and `toGEdge I`, producing a valid cylindrical rendition `R_G` of
   `(I.G, I.Ω)`.
3. Bound `(c_new_G.toSociety I.G).depth` via `exchange_society_depth_eq` (`PieceDecomp.lean`)
   through the intermediate assembled graphs `H_G_asm` and `H_J_asm` over the non-remaining edges
   of `c_new`, obtaining `(c_new_G.toSociety I.G).depth ≤ (c_new.toSociety I.M_graph).depth ≤
   I.d + 2 * (I.s / 2) + 6`.
-/

namespace MinorDecomp

/-! ## Section 1: Relabeling and depth-transfer helpers -/

/-- Mapping a segment of `Ω` by `f` yields a segment of `Ω.map f`. -/
private theorem isSegment_image_map {Ω : List ℕ} {A : Finset ℕ} (hA : IsSegment Ω (A : Set ℕ))
    (f : ℕ → ℕ) : IsSegment (Ω.map f) ((A.image f : Finset ℕ) : Set ℕ) := by
  rcases hA with ⟨i, len, hlen, hEq⟩
  refine ⟨i, len, by simpa using hlen, ?_⟩
  ext w
  simp only [Finset.mem_coe, Finset.mem_image, Set.mem_ofPred_eq, List.length_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv' : v ∈ (A : Set ℕ) := hv
    rw [hEq] at hv'
    obtain ⟨j, hj, rfl⟩ := hv'
    refine ⟨j, hj, ?_⟩
    have hpos : 0 < Ω.length := by omega
    have hlt : (i + j) % Ω.length < Ω.length := Nat.mod_lt _ hpos
    rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getD_eq_getElem _ _ hlt,
      List.getElem_map]
  · rintro ⟨j, hj, rfl⟩
    have hpos : 0 < Ω.length := by omega
    have hlt : (i + j) % Ω.length < Ω.length := Nat.mod_lt _ hpos
    rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map]
    refine ⟨Ω[(i + j) % Ω.length]'hlt, ?_, rfl⟩
    change Ω[(i + j) % Ω.length]'hlt ∈ (A : Set ℕ)
    rw [hEq]
    exact ⟨j, hj, List.getD_eq_getElem _ _ hlt⟩

/-- If `f` maps `S₁.sites` to `S₂.sites`, preserves adjacency, and is injective on all society
vertices and non-isolated vertices of `S₁`, then `S₁.depth ≤ S₂.depth`. -/
private theorem depth_le_of_inj_adj_map {S₁ S₂ : Society}
    (hS₁ : S₁.IsValid) (hS₂ : S₂.IsValid) (f : ℕ → ℕ)
    (hsites : S₁.sites.map f = S₂.sites)
    (hinj : Set.InjOn f {v | v < S₁.graph.n ∧ (v ∈ S₁.sites ∨ ∃ w, S₁.graph.adj.Adj v w)})
    (hadj : ∀ u v, S₁.graph.adj.Adj u v → S₂.graph.adj.Adj (f u) (f v)) :
    S₁.depth ≤ S₂.depth := by
  classical
  rw [lemma_8_5 hS₁, lemma_8_5 hS₂]
  unfold Society.maxIntervalCut
  apply csSup_le'
  rintro m ⟨A, B, hpart, rfl⟩
  have hA_sub_sites : ∀ v ∈ A, v ∈ S₁.sites := fun v hv =>
    List.mem_toFinset.mp (hpart.2.2.2.2.2 ▸ Finset.mem_union_left B hv)
  have hB_sub_sites : ∀ v ∈ B, v ∈ S₁.sites := fun v hv =>
    List.mem_toFinset.mp (hpart.2.2.2.2.2 ▸ Finset.mem_union_right A hv)
  have hA_range : A ⊆ Finset.range S₁.graph.n := fun v hv =>
    Finset.mem_range.mpr (hS₁.2.2 v (hA_sub_sites v hv))
  have hB_range : B ⊆ Finset.range S₁.graph.n := fun v hv =>
    Finset.mem_range.mpr (hS₁.2.2 v (hB_sub_sites v hv))
  let A' : Finset ℕ := A.image f
  let B' : Finset ℕ := B.image f
  have hpart' : IsIntervalPartition S₂.sites A' B' := by
    refine ⟨hsites ▸ isSegment_image_map hpart.1 f, hsites ▸ isSegment_image_map hpart.2.1 f,
      hpart.2.2.1.image f, hpart.2.2.2.1.image f, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro w hwA hwB
      obtain ⟨u, huA, rfl⟩ := Finset.mem_image.mp hwA
      obtain ⟨v, hvB, huv⟩ := Finset.mem_image.mp hwB
      have hEq : v = u := hinj ⟨hS₁.2.2 v (hB_sub_sites v hvB), Or.inl (hB_sub_sites v hvB)⟩
        ⟨hS₁.2.2 u (hA_sub_sites u huA), Or.inl (hA_sub_sites u huA)⟩ huv
      exact Finset.disjoint_left.mp hpart.2.2.2.2.1 huA (hEq ▸ hvB)
    · ext w
      simp only [A', B', ← hsites, Finset.mem_union, Finset.mem_image, List.mem_toFinset, List.mem_map]
      constructor
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
        · exact ⟨u, hA_sub_sites u hu, rfl⟩
        · exact ⟨u, hB_sub_sites u hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        have hu' : u ∈ A ∪ B := hpart.2.2.2.2.2.symm ▸ List.mem_toFinset.mpr hu
        rcases Finset.mem_union.mp hu' with hA | hB
        · exact Or.inl ⟨u, hA, rfl⟩
        · exact Or.inr ⟨u, hB, rfl⟩
  have hA'_range : A' ⊆ Finset.range S₂.graph.n := fun w hw => by
    obtain ⟨u, huA, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_range.mpr (hS₂.2.2 (f u) (hsites ▸ List.mem_map_of_mem (hA_sub_sites u huA)))
  have hB'_range : B' ⊆ Finset.range S₂.graph.n := fun w hw => by
    obtain ⟨u, huB, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_range.mpr (hS₂.2.2 (f u) (hsites ▸ List.mem_map_of_mem (hB_sub_sites u huB)))
  obtain ⟨P, hP_disj⟩ := (Graph.hasDisjointPaths_iff_le_minCut hS₁.1 hA_range hB_range).mpr le_rfl
  let hom : S₁.graph.adj →g S₂.graph.adj := ⟨f, fun {u v} h => hadj u v h⟩
  have hwalk_noniso : ∀ {u v : ℕ} (w : S₁.graph.adj.Walk u v), ¬ w.Nil →
      ∀ x ∈ w.support, x < S₁.graph.n ∧ ∃ y, S₁.graph.adj.Adj x y := by
    intro u v w hne x hx
    induction w with
    | nil => exact (hne SimpleGraph.Walk.Nil.nil).elim
    | @cons a b c hab tl ih =>
      rcases List.mem_cons.mp hx with rfl | hx_tl
      · exact ⟨(hS₁.1.adj_lt hab).1, b, hab⟩
      · cases tl with
        | nil =>
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx_tl
          subst hx_tl
          exact ⟨(hS₁.1.adj_lt hab).2, a, hab.symm⟩
        | cons hbd tl' =>
          exact ih (fun h => by cases h) hx_tl
  let P' : Fin (S₁.graph.minCut A B) → S₂.graph.XYPath A' B' := fun t =>
    let w' := (P t).walk.map hom
    ⟨f (P t).start, f (P t).finish,
      Finset.mem_image_of_mem f (P t).start_mem,
      Finset.mem_image_of_mem f (P t).finish_mem,
      w'.toPath.1, w'.toPath.2⟩
  have hP'_disj : S₂.graph.HasDisjointPaths A' B' (S₁.graph.minCut A B) := by
    refine ⟨P', fun i j hij w hwi hwj => ?_⟩
    have hwi' : w ∈ ((P i).walk.map hom).support :=
      SimpleGraph.Walk.support_toPath_subset_support _ hwi
    have hwj' : w ∈ ((P j).walk.map hom).support :=
      SimpleGraph.Walk.support_toPath_subset_support _ hwj
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map hom (P i).walk ▸ hwi')
    obtain ⟨v, hv, huv⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map hom (P j).walk ▸ hwj')
    have hnotnil : ∀ {u v : ℕ} (w : S₁.graph.adj.Walk u v), u ≠ v → ¬ w.Nil := by
      rintro u v _ hne ⟨⟩; exact hne rfl
    have hne_i : ¬ (P i).walk.Nil := hnotnil (P i).walk fun h =>
      Finset.disjoint_left.mp hpart.2.2.2.2.1 (P i).start_mem (h ▸ (P i).finish_mem)
    have hne_j : ¬ (P j).walk.Nil := hnotnil (P j).walk fun h =>
      Finset.disjoint_left.mp hpart.2.2.2.2.1 (P j).start_mem (h ▸ (P j).finish_mem)
    have hu_dom := hwalk_noniso (P i).walk hne_i u hu
    have hv_dom := hwalk_noniso (P j).walk hne_j v hv
    have hEq : v = u := hinj ⟨hv_dom.1, Or.inr hv_dom.2⟩ ⟨hu_dom.1, Or.inr hu_dom.2⟩ huv
    exact hP_disj i j hij u hu (hEq ▸ hv)
  have hle : S₁.graph.minCut A B ≤ S₂.graph.minCut A' B' :=
    (Graph.hasDisjointPaths_iff_le_minCut hS₂.1 hA'_range hB'_range).mp hP'_disj
  exact le_trans hle (le_csSup S₂.bddAbove_intervalCuts ⟨A', B', hpart', rfl⟩)

/-! ## Section 2: Vertex relabeling `toG` from `M_graph` to `G` -/

/-- A vertex of `I.M_graph` is *non-remaining and non-dummy* if it lies in `I.R` or is an assembled
private vertex of an exterior `P_G` piece (`I.C_M_graph.n ≤ v < I.M_graph.n`). -/
@[expose] public def nonRemNonDummy (I : LiftInput) (v : ℕ) : Prop :=
  v ∈ I.R ∨ (I.C_M_graph.n ≤ v ∧ v < I.M_graph.n)

/-- Exact trichotomy for vertices of `I.M_graph`: non-remaining/non-dummy, dummy, or remaining-piece
private vertex. -/
private theorem M_vert_trichotomy (I : LiftInput) {v : ℕ} (hv : v < I.M_graph.n) :
    nonRemNonDummy I v ∨ isDummyM I v ∨
      ∃ i : Fin I.k, ¬ I.IsExteriorPiece i ∧ v ∈ remVerts I i ∧ v ∉ I.R := by
  by_cases hge : I.C_M_graph.n ≤ v
  · exact Or.inl (Or.inr ⟨hge, hv⟩)
  · have hlt_CM : v < I.J.n + I.C.length := by change v < I.C_M_graph.n; omega
    by_cases hJ : v < I.J.n
    · by_cases hR : v ∈ I.R
      · exact Or.inl (Or.inl hR)
      · rcases I.A_J.vert_cover v hJ with hR' | ⟨i, x, hx, hxv⟩
        · exact (hR hR').elim
        · by_cases hext : I.IsExteriorPiece i
          · obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp ((I.mem_extList_iff i).mpr hext)
            refine Or.inr (Or.inl (Or.inr ⟨hJ, ⟨j, hj⟩, x, ?_, ?_, hR⟩))
            · change x < (I.P_J I.extList[j]).graph.n; rw [hji]; exact hx
            · change I.A_J.emb I.extList[j] x = v; rw [hji]; exact hxv
          · exact Or.inr (Or.inr ⟨i, hext, ⟨x, hx, hxv⟩, hR⟩)
    · exact Or.inr (Or.inl (Or.inl (I.mem_C'_iff.mpr ⟨by omega, hlt_CM⟩)))

/-- Every vertex in `FS.V_out` is non-remaining and non-dummy. -/
private theorem nonRemNonDummy_of_mem_V_out (I : LiftInput) (M : MixedCylinder I)
    (FS : AnnulusSplit I M) {v : ℕ} (hv : v ∈ FS.V_out) : nonRemNonDummy I v := by
  have hnode : FS.R_new.map.IsNode v := (FS.hR_new_nodes v).mpr hv
  have hv_lt : v < I.M_graph.n := FS.hR_new_rend.2.2.1 v hnode
  rcases M_vert_trichotomy I hv_lt with hgood | hdummy | ⟨i, hrem, hv_rem, hv_notR⟩
  · exact hgood
  · exact ((FS.hdummy_isolated_new v hdummy).2.1 hv).elim
  · have hv_cnew : v ∈ (FS.R_new.cells[FS.R_new.center]'FS.hR_new_cyl.1).verts :=
      FS.hrem_verts_in_vortex i hrem v hv_rem
    have hv_D : v ∈ FS.D := FS.hR_new_vortex_ports ▸
      FS.hR_new_rend.2.2.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem FS.hR_new_cyl.1) v hv_cnew hnode
    exact (hv_notR (I.A_J.ports_subset i (FS.hD_no_rem_priv v hv_D i hrem hv_rem))).elim

/-- Every assembled private vertex `v ≥ I.C_M_graph.n` of `I.M_graph` comes from a unique exterior
`P_G` piece and private vertex inside it. -/
private theorem M_priv_exists (I : LiftInput) {v : ℕ}
    (hv1 : I.C_M_graph.n ≤ v) (hv2 : v < I.M_graph.n) :
    ∃ j : Fin I.kExt, ∃ x < (I.PGext j).graph.n,
      assembleEmb I.C_M_graph I.portsExt I.PGext j x = v ∧
      ¬ ∃ p ∈ I.portsExt j, (I.PGext j).portVert p = x := by
  let hA := assemble_assembly I.C_M_graph_isValid I.portsExt I.PGext I.portsExt_subset_M
  rcases hA.vert_cover v hv2 with hctx | ⟨j, x, hx, hxv⟩
  · change v ∈ Finset.range I.C_M_graph.n at hctx
    rw [Finset.mem_range] at hctx; omega
  · refine ⟨j, x, hx, hxv, ?_⟩
    rintro ⟨p, hp, rfl⟩
    rw [hA.emb_port j p hp] at hxv
    have hp_lt : p < I.C_M_graph.n := Finset.mem_range.mp (I.portsExt_subset_M j hp)
    omega

/-- Vertex map sending non-remaining, non-dummy vertices of `I.M_graph` to their counterparts in
`I.G`: fixing `I.R` and translating assembled exterior `P_G` private vertices to `I.A_G.emb`. -/
public noncomputable def toG (I : LiftInput) (v : ℕ) : ℕ := by
  classical
  exact if h : I.C_M_graph.n ≤ v ∧ v < I.M_graph.n then
    let hEx := M_priv_exists I h.1 h.2
    I.A_G.emb I.extList[hEx.choose] hEx.choose_spec.choose
  else v

public theorem toG_of_mem_R (I : LiftInput) {v : ℕ} (hv : v ∈ I.R) : toG I v = v := by
  classical
  unfold toG
  have hlt : v < I.C_M_graph.n := by
    have := I.A_J.R_lt v hv; change v < I.J.n + I.C.length; omega
  have hnot : ¬ (I.C_M_graph.n ≤ v ∧ v < I.M_graph.n) := by omega
  simp only [hnot, ↓reduceDIte]

public theorem toG_assembleEmb (I : LiftInput) (j : Fin I.kExt) {x : ℕ}
    (hx : x < (I.PGext j).graph.n) :
    toG I (assembleEmb I.C_M_graph I.portsExt I.PGext j x) = I.A_G.emb I.extList[j] x := by
  classical
  let hA := assemble_assembly I.C_M_graph_isValid I.portsExt I.PGext I.portsExt_subset_M
  by_cases hp : ∃ p ∈ I.portsExt j, (I.PGext j).portVert p = x
  · obtain ⟨p, hp_mem, rfl⟩ := hp
    rw [assembleEmb_port j hp_mem, toG_of_mem_R I (I.A_G.ports_subset _ hp_mem)]
    exact (I.A_G.emb_port _ p hp_mem).symm
  · have hge : I.C_M_graph.n ≤ assembleEmb I.C_M_graph I.portsExt I.PGext j x := by
      rw [assembleEmb_priv j hp]; unfold assembleOffset; omega
    have hlt : assembleEmb I.C_M_graph I.portsExt I.PGext j x < I.M_graph.n :=
      assembleEmb_lt I.portsExt_subset_M j hx
    unfold toG
    split_ifs with hc
    · have hEx := M_priv_exists I hc.1 hc.2
      have hx'_lt : hEx.choose_spec.choose < (I.PGext hEx.choose).graph.n :=
        hEx.choose_spec.choose_spec.1
      have hx'_eq : assembleEmb I.C_M_graph I.portsExt I.PGext hEx.choose hEx.choose_spec.choose =
          assembleEmb I.C_M_graph I.portsExt I.PGext j x := hEx.choose_spec.choose_spec.2.1
      have hj_eq : hEx.choose = j := by
        by_contra hne
        have hctx := hA.private_disjoint hEx.choose j hne hEx.choose_spec.choose hx'_lt x hx hx'_eq
        change assembleEmb I.C_M_graph I.portsExt I.PGext hEx.choose hEx.choose_spec.choose ∈
          Finset.range I.C_M_graph.n at hctx
        rw [hx'_eq, Finset.mem_range] at hctx; omega
      have hx_eq : hEx.choose_spec.choose = x := by
        have h1 : ∀ (j₁ : Fin I.kExt) (x₁ : ℕ), j₁ = j →
            x₁ < (I.PGext j₁).graph.n →
            assembleEmb I.C_M_graph I.portsExt I.PGext j₁ x₁ =
              assembleEmb I.C_M_graph I.portsExt I.PGext j x → x₁ = x := by
          rintro j₁ x₁ rfl hx₁ hEq₁; exact hA.emb_inj j₁ hx₁ hx hEq₁
        exact h1 hEx.choose hEx.choose_spec.choose hj_eq hx'_lt hx'_eq
      have hcongr : ∀ {j₁ j₂ : Fin I.kExt} {x₁ x₂ : ℕ}, j₁ = j₂ → x₁ = x₂ →
          I.A_G.emb I.extList[j₁] x₁ = I.A_G.emb I.extList[j₂] x₂ := by
        rintro _ _ _ _ rfl rfl; rfl
      exact hcongr hj_eq hx_eq
    · exact (hc ⟨hge, hlt⟩).elim

private theorem toG_mem_G (I : LiftInput) {v : ℕ} (hv : nonRemNonDummy I v) :
    toG I v < I.G.n ∧
    (∀ i : Fin I.k, ¬ I.IsExteriorPiece i → ∀ x < (I.P_G i).graph.n,
      I.A_G.emb i x = toG I v → toG I v ∈ I.ports i) := by
  classical
  rcases hv with hR | ⟨hge, hlt⟩
  · rw [toG_of_mem_R I hR]
    refine ⟨I.A_G.R_lt v hR, fun i _ x hx hEq => ?_⟩
    obtain ⟨p, hp, rfl⟩ := (I.A_G.emb_mem_R i x hx).mp (hEq.symm ▸ hR)
    rw [← hEq, I.A_G.emb_port i p hp]; exact hp
  · obtain ⟨j, x, hx, hxv, hnp⟩ := M_priv_exists I hge hlt
    rw [← hxv, toG_assembleEmb I j hx]
    refine ⟨I.A_G.emb_lt _ x hx, fun i hrem y hy hEq => ?_⟩
    have hne : i ≠ I.extList[j] := fun h =>
      hrem (h ▸ (I.mem_extList_iff _).mp (List.getElem_mem j.2))
    have hR := I.A_G.private_disjoint i I.extList[j] hne y hy x hx hEq
    have hR' : I.A_G.emb I.extList[j] x ∈ I.R := hEq ▸ hR
    obtain ⟨p, hp, rfl⟩ := (I.A_G.emb_mem_R I.extList[j] x hx).mp hR'
    exact (hnp ⟨p, hp, rfl⟩).elim

private theorem toG_injOn (I : LiftInput) : Set.InjOn (toG I) {v | nonRemNonDummy I v} := by
  classical
  intro v₁ hv₁ v₂ hv₂ hEq
  rcases hv₁ with hR₁ | ⟨hge₁, hlt₁⟩ <;> rcases hv₂ with hR₂ | ⟨hge₂, hlt₂⟩
  · rwa [toG_of_mem_R I hR₁, toG_of_mem_R I hR₂] at hEq
  · obtain ⟨j₂, x₂, hx₂, hxv₂, hnp₂⟩ := M_priv_exists I hge₂ hlt₂
    rw [toG_of_mem_R I hR₁, ← hxv₂, toG_assembleEmb I j₂ hx₂] at hEq
    obtain ⟨p, hp, rfl⟩ := (I.A_G.emb_mem_R _ x₂ hx₂).mp (hEq ▸ hR₁)
    exact (hnp₂ ⟨p, hp, rfl⟩).elim
  · obtain ⟨j₁, x₁, hx₁, hxv₁, hnp₁⟩ := M_priv_exists I hge₁ hlt₁
    rw [toG_of_mem_R I hR₂, ← hxv₁, toG_assembleEmb I j₁ hx₁] at hEq
    obtain ⟨p, hp, rfl⟩ := (I.A_G.emb_mem_R _ x₁ hx₁).mp (hEq.symm ▸ hR₂)
    exact (hnp₁ ⟨p, hp, rfl⟩).elim
  · obtain ⟨j₁, x₁, hx₁, hxv₁, hnp₁⟩ := M_priv_exists I hge₁ hlt₁
    obtain ⟨j₂, x₂, hx₂, hxv₂, hnp₂⟩ := M_priv_exists I hge₂ hlt₂
    rw [← hxv₁, ← hxv₂, toG_assembleEmb I j₁ hx₁, toG_assembleEmb I j₂ hx₂] at hEq
    have hj : j₁ = j₂ := by
      by_contra hne
      have hne_i : I.extList[j₁] ≠ I.extList[j₂] := fun h => hne (I.extList_inj h)
      have hR := I.A_G.private_disjoint _ _ hne_i x₁ hx₁ x₂ hx₂ hEq
      obtain ⟨p, hp, rfl⟩ := (I.A_G.emb_mem_R _ x₁ hx₁).mp hR
      exact hnp₁ ⟨p, hp, rfl⟩
    subst hj
    have hx : x₁ = x₂ := I.A_G.emb_inj _ hx₁ hx₂ hEq
    rw [← hxv₁, ← hxv₂, hx]

private theorem nonRemNonDummy_assembleEmb (I : LiftInput) (j : Fin I.kExt) {x : ℕ}
    (hx : x < (I.PGext j).graph.n) :
    nonRemNonDummy I (assembleEmb I.C_M_graph I.portsExt I.PGext j x) := by
  by_cases hp : ∃ p ∈ I.portsExt j, (I.PGext j).portVert p = x
  · obtain ⟨p, hp_mem, rfl⟩ := hp
    rw [assembleEmb_port j hp_mem]; exact Or.inl (I.A_G.ports_subset _ hp_mem)
  · refine Or.inr ⟨?_, assembleEmb_lt I.portsExt_subset_M j hx⟩
    rw [assembleEmb_priv j hp]; unfold assembleOffset; omega

/-! ## Section 3: Edge bijection `toGEdge` on non-remaining edges -/

/-- List of exterior `P_G` piece edge tags `(j, f)` in the exact order they appear in
`I.M_graph.edges` after `I.C_M_graph.edges`. -/
private noncomputable def extEdgeTags (I : LiftInput) :
    List (Σ j : Fin I.kExt, Fin (I.PGext j).graph.m) :=
  (List.finRange I.kExt).flatMap fun j =>
    (List.finRange (I.PGext j).graph.m).map fun f => ⟨j, f⟩

private theorem M_graph_edges_eq_kept_append_ext (I : LiftInput) :
    I.M_graph.edges =
      (mKeptEdgeList I).map I.J.edge ++
      (extEdgeTags I).map fun t =>
        (assembleEmb I.C_M_graph I.portsExt I.PGext t.1 ((I.PGext t.1).graph.edge t.2).1,
         assembleEmb I.C_M_graph I.portsExt I.PGext t.1 ((I.PGext t.1).graph.edge t.2).2) := by
  unfold LiftInput.M_graph assemble LiftInput.C_M_graph LiftInput.mKeepEdges mKeptEdgeList extEdgeTags
  dsimp only
  congr 1
  rw [List.map_flatMap]
  congr 1
  funext j
  rw [List.map_map]
  refine List.ext_getElem (by simp only [List.length_map, List.length_finRange]; rfl) fun k hk1 hk2 => ?_
  simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply]
  rfl

private theorem extEdgeTags_nodup (I : LiftInput) : (extEdgeTags I).Nodup := by
  unfold extEdgeTags
  rw [List.nodup_flatMap]
  refine ⟨fun j _ => (List.nodup_finRange _).map (fun _ _ h => by injection h), ?_⟩
  exact (List.nodup_finRange I.kExt).imp_of_mem fun {j₁ j₂} _ _ hne => by
    intro t ht₁ ht₂
    obtain ⟨f₁, _, rfl⟩ := List.mem_map.mp ht₁
    obtain ⟨f₂, _, hEq⟩ := List.mem_map.mp ht₂
    exact hne (congrArg Sigma.fst hEq).symm

/-- Any non-remaining kept `J`-edge in `mKeptEdgeList I` is a base edge. -/
private theorem kept_nonRem_is_baseEdge (I : LiftInput) {idx : ℕ}
    (hidx : idx < (mKeptEdgeList I).length)
    (hnonrem : ∀ i : Fin I.k, ¬ I.IsExteriorPiece i → ¬ isRemEdgeM I i idx) :
    ∃ b : Fin I.base.m, I.A_J.baseEdge b = (mKeptEdgeList I)[idx] := by
  let eJ := (mKeptEdgeList I)[idx]'hidx
  rcases I.A_J.edge_cover eJ with ⟨b, hb⟩ | ⟨i, f, hf⟩
  · exact ⟨b, hb⟩
  · exfalso
    by_cases hext : I.IsExteriorPiece i
    · have hkm : I.keepMEdge eJ = true := (List.mem_filter.mp (List.getElem_mem hidx)).2
      obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp ((I.mem_extList_iff i).mpr hext)
      have hne := (I.keepMEdge_eq_true_iff eJ).mp hkm ⟨j, hj⟩
      have hf' : ∃ f' : Fin (I.PJext ⟨j, hj⟩).graph.m, I.A_J.pieceEdge I.extList[j] f' = eJ := by
        cases hji; exact ⟨f, hf⟩
      obtain ⟨f', hf'⟩ := hf'
      exact hne f' hf'
    · exact hnonrem i hext ⟨hidx, f, hf⟩

/-- Map every non-remaining edge index of `I.M_graph` to its edge index in `I.G` (returning `ℕ` so
no edge-existence proof is needed on the unused remaining-edge branch). -/
public noncomputable def toGEdgeIdx (I : LiftInput) (j : ℕ) : ℕ := by
  classical
  exact if h : j < (mKeptEdgeList I).length then
    if hb : ∃ b : Fin I.base.m, I.A_J.baseEdge b = (mKeptEdgeList I)[j]'h then
      (I.A_G.baseEdge hb.choose).1
    else 0
  else if h2 : j - (mKeptEdgeList I).length < (extEdgeTags I).length then
    let t := (extEdgeTags I)[j - (mKeptEdgeList I).length]'h2
    (I.A_G.pieceEdge I.extList[t.1] t.2).1
  else 0

public theorem toGEdgeIdx_of_baseEdge (I : LiftInput) (b : Fin I.base.m)
    {eM : Fin I.M_graph.m}
    (hlt : eM.1 < ((List.finRange I.J.m).filter I.keepMEdge).length)
    (hget : ((List.finRange I.J.m).filter I.keepMEdge)[eM.1]'hlt = I.A_J.baseEdge b) :
    toGEdgeIdx I eM.1 = (I.A_G.baseEdge b).1 := by
  classical
  have hlt' : eM.1 < (mKeptEdgeList I).length := hlt
  have hb : ∃ b' : Fin I.base.m, I.A_J.baseEdge b' = (mKeptEdgeList I)[eM.1]'hlt' := ⟨b, hget.symm⟩
  unfold toGEdgeIdx
  simp only [hlt', hb, ↓reduceDIte]
  rw [I.A_J.baseEdge_inj (hb.choose_spec.trans hget)]

public theorem toGEdgeIdx_spec (I : LiftInput) {e : Fin I.M_graph.m}
    (hnonrem : ∀ i : Fin I.k, ¬ I.IsExteriorPiece i → ¬ isRemEdgeM I i e.1) :
    ∃ hlt : toGEdgeIdx I e.1 < I.G.m,
      nonRemNonDummy I (I.M_graph.edge e).1 ∧
      nonRemNonDummy I (I.M_graph.edge e).2 ∧
      I.G.edge ⟨toGEdgeIdx I e.1, hlt⟩ =
        (toG I (I.M_graph.edge e).1, toG I (I.M_graph.edge e).2) ∧
      (∀ i : Fin I.k, ¬ I.IsExteriorPiece i → ∀ f : Fin (I.P_G i).graph.m,
        I.A_G.pieceEdge i f ≠ ⟨toGEdgeIdx I e.1, hlt⟩) := by
  classical
  have hm := congrArg List.length (M_graph_edges_eq_kept_append_ext I)
  simp only [List.length_append, List.length_map] at hm
  by_cases hlt_k : e.1 < (mKeptEdgeList I).length
  · have hb : ∃ b : Fin I.base.m, I.A_J.baseEdge b = (mKeptEdgeList I)[e.1]'hlt_k :=
      kept_nonRem_is_baseEdge I hlt_k hnonrem
    have hidx_eq : toGEdgeIdx I e.1 = (I.A_G.baseEdge hb.choose).1 := by
      unfold toGEdgeIdx; simp only [hlt_k, hb, ↓reduceDIte]
    have hlt_G : toGEdgeIdx I e.1 < I.G.m := hidx_eq ▸ (I.A_G.baseEdge hb.choose).2
    have hMe : I.M_graph.edge e = I.base.edge hb.choose := by
      rw [I.M_graph_edge_of_lt_kept e hlt_k]
      have hbeq : I.A_J.baseEdge hb.choose = (mKeptEdgeList I)[e.1]'hlt_k := hb.choose_spec
      change I.J.edge ((mKeptEdgeList I)[e.1]'hlt_k) = _
      conv_lhs => rw [← hbeq]
      exact I.A_J.baseEdge_eq hb.choose
    have hR := I.A_J.base_edges_in_R _ (List.getElem_mem hb.choose.2)
    have hR1 : (I.base.edge hb.choose).1 ∈ I.R := hR.1
    have hR2 : (I.base.edge hb.choose).2 ∈ I.R := hR.2
    refine ⟨hlt_G, hMe ▸ Or.inl hR1, hMe ▸ Or.inl hR2, ?_, ?_⟩
    · have hfin : (⟨toGEdgeIdx I e.1, hlt_G⟩ : Fin I.G.m) = I.A_G.baseEdge hb.choose :=
        Fin.ext hidx_eq
      rw [hfin, I.A_G.baseEdge_eq, hMe, toG_of_mem_R I hR1, toG_of_mem_R I hR2]
    · intro i _ f hEq
      have hfin : (⟨toGEdgeIdx I e.1, hlt_G⟩ : Fin I.G.m) = I.A_G.baseEdge hb.choose :=
        Fin.ext hidx_eq
      rw [hfin] at hEq
      exact I.A_G.base_piece_disjoint hb.choose i f hEq.symm
  · have hlt_ext : e.1 - (mKeptEdgeList I).length < (extEdgeTags I).length := by
      have he : e.1 < I.M_graph.edges.length := e.2; omega
    let t := (extEdgeTags I)[e.1 - (mKeptEdgeList I).length]'hlt_ext
    have hidx_eq : toGEdgeIdx I e.1 = (I.A_G.pieceEdge I.extList[t.1] t.2).1 := by
      unfold toGEdgeIdx
      rw [dite_eq_right_of_eq_false (eq_false hlt_k), dite_eq_left_of_eq_true (eq_true hlt_ext)]
    have hlt_G : toGEdgeIdx I e.1 < I.G.m := hidx_eq ▸ (I.A_G.pieceEdge I.extList[t.1] t.2).2
    have hMe : I.M_graph.edge e =
        (assembleEmb I.C_M_graph I.portsExt I.PGext t.1 ((I.PGext t.1).graph.edge t.2).1,
         assembleEmb I.C_M_graph I.portsExt I.PGext t.1 ((I.PGext t.1).graph.edge t.2).2) := by
      change I.M_graph.edges[e.1]'e.2 = _
      have h1 : I.M_graph.edges[e.1]'e.2 =
          ((mKeptEdgeList I).map I.J.edge ++
            (extEdgeTags I).map fun s =>
              (assembleEmb I.C_M_graph I.portsExt I.PGext s.1 ((I.PGext s.1).graph.edge s.2).1,
               assembleEmb I.C_M_graph I.portsExt I.PGext s.1 ((I.PGext s.1).graph.edge s.2).2))[e.1]'(by
            rw [← M_graph_edges_eq_kept_append_ext]; exact e.2) := by
        congr 1; exact M_graph_edges_eq_kept_append_ext I
      rw [h1, List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.getElem_map, t]
    have hval := (I.PGext t.1).valid _ (List.getElem_mem t.2.2)
    have hv1 : ((I.PGext t.1).graph.edge t.2).1 < (I.PGext t.1).graph.n := hval.1
    have hv2 : ((I.PGext t.1).graph.edge t.2).2 < (I.PGext t.1).graph.n := hval.2
    refine ⟨hlt_G, hMe ▸ nonRemNonDummy_assembleEmb I t.1 hv1,
      hMe ▸ nonRemNonDummy_assembleEmb I t.1 hv2, ?_, ?_⟩
    · have hfin : (⟨toGEdgeIdx I e.1, hlt_G⟩ : Fin I.G.m) = I.A_G.pieceEdge I.extList[t.1] t.2 :=
        Fin.ext hidx_eq
      rw [hfin, hMe, toG_assembleEmb I t.1 hv1, toG_assembleEmb I t.1 hv2]
      exact I.A_G.pieceEdge_eq I.extList[t.1] t.2
    · intro i hrem f hEq
      have hfin : (⟨toGEdgeIdx I e.1, hlt_G⟩ : Fin I.G.m) = I.A_G.pieceEdge I.extList[t.1] t.2 :=
        Fin.ext hidx_eq
      rw [hfin] at hEq
      have hne : i ≠ I.extList[t.1] := fun h =>
        hrem (h ▸ (I.mem_extList_iff _).mp (List.getElem_mem t.1.2))
      exact I.A_G.piece_edge_disjoint i I.extList[t.1] hne f t.2 hEq

public theorem toGEdgeIdx_injOn (I : LiftInput) {e₁ e₂ : Fin I.M_graph.m}
    (h1 : ∀ i : Fin I.k, ¬ I.IsExteriorPiece i → ¬ isRemEdgeM I i e₁.1)
    (h2 : ∀ i : Fin I.k, ¬ I.IsExteriorPiece i → ¬ isRemEdgeM I i e₂.1)
    (hEq : toGEdgeIdx I e₁.1 = toGEdgeIdx I e₂.1) : e₁ = e₂ := by
  classical
  have hm := congrArg List.length (M_graph_edges_eq_kept_append_ext I)
  simp only [List.length_append, List.length_map] at hm
  have he₁_lt : e₁.1 < I.M_graph.edges.length := e₁.2
  have he₂_lt : e₂.1 < I.M_graph.edges.length := e₂.2
  by_cases hk₁ : e₁.1 < (mKeptEdgeList I).length <;> by_cases hk₂ : e₂.1 < (mKeptEdgeList I).length
  · have hb₁ := kept_nonRem_is_baseEdge I hk₁ h1
    have hb₂ := kept_nonRem_is_baseEdge I hk₂ h2
    unfold toGEdgeIdx at hEq
    simp only [hk₁, hb₁, hk₂, hb₂, ↓reduceDIte] at hEq
    have hb_eq : hb₁.choose = hb₂.choose := I.A_G.baseEdge_inj (Fin.ext hEq)
    have heJ_eq : (mKeptEdgeList I)[e₁.1]'hk₁ = (mKeptEdgeList I)[e₂.1]'hk₂ := by
      rw [← hb₁.choose_spec, ← hb₂.choose_spec, hb_eq]
    have hnd : (mKeptEdgeList I).Nodup := (List.nodup_finRange _).filter _
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heJ_eq)
  · have hb₁ := kept_nonRem_is_baseEdge I hk₁ h1
    have he₂ : e₂.1 - (mKeptEdgeList I).length < (extEdgeTags I).length := by omega
    unfold toGEdgeIdx at hEq
    simp only [hk₁, hb₁, hk₂, he₂, ↓reduceDIte] at hEq
    exact (I.A_G.base_piece_disjoint _ _ _ (Fin.ext hEq)).elim
  · have hb₂ := kept_nonRem_is_baseEdge I hk₂ h2
    have he₁ : e₁.1 - (mKeptEdgeList I).length < (extEdgeTags I).length := by omega
    unfold toGEdgeIdx at hEq
    simp only [hk₁, he₁, hk₂, hb₂, ↓reduceDIte] at hEq
    exact (I.A_G.base_piece_disjoint _ _ _ (Fin.ext hEq.symm)).elim
  · have he₁ : e₁.1 - (mKeptEdgeList I).length < (extEdgeTags I).length := by omega
    have he₂ : e₂.1 - (mKeptEdgeList I).length < (extEdgeTags I).length := by omega
    unfold toGEdgeIdx at hEq
    simp only [hk₁, he₁, hk₂, he₂, ↓reduceDIte] at hEq
    let t₁ := (extEdgeTags I)[e₁.1 - (mKeptEdgeList I).length]'he₁
    let t₂ := (extEdgeTags I)[e₂.1 - (mKeptEdgeList I).length]'he₂
    have hj_eq : t₁.1 = t₂.1 := by
      by_contra hne
      exact I.A_G.piece_edge_disjoint _ _ (fun h => hne (I.extList_inj h)) t₁.2 t₂.2 (Fin.ext hEq)
    have ht_eq : t₁ = t₂ := by
      have hEq' : (I.A_G.pieceEdge I.extList[t₁.1] t₁.2).1 = (I.A_G.pieceEdge I.extList[t₂.1] t₂.2).1 := hEq
      cases ht₁ : t₁ with
      | mk j₁ f₁ =>
        cases ht₂ : t₂ with
        | mk j₂ f₂ =>
          rw [ht₁, ht₂] at hj_eq hEq'
          dsimp only at hj_eq hEq'
          subst hj_eq
          congr 1
          exact I.A_G.pieceEdge_inj _ (Fin.ext hEq')
    have hidx_eq := (List.Nodup.getElem_inj_iff (extEdgeTags_nodup I)).mp ht_eq
    exact Fin.ext (by omega)

public theorem toGEdgeIdx_surj (I : LiftInput) (eG : Fin I.G.m)
    (hnot_rem : ∀ i : Fin I.k, ¬ I.IsExteriorPiece i → ∀ f : Fin (I.P_G i).graph.m,
      I.A_G.pieceEdge i f ≠ eG) :
    ∃ eM : Fin I.M_graph.m,
      (∀ i : Fin I.k, ¬ I.IsExteriorPiece i → ¬ isRemEdgeM I i eM.1) ∧
      toGEdgeIdx I eM.1 = eG.1 := by
  classical
  have hm := congrArg List.length (M_graph_edges_eq_kept_append_ext I)
  simp only [List.length_append, List.length_map] at hm
  rcases I.A_G.edge_cover eG with ⟨b, hb⟩ | ⟨i, f, hf⟩
  · let eJ := I.A_J.baseEdge b
    have hkm : I.keepMEdge eJ = true := by
      rw [I.keepMEdge_eq_true_iff]
      intro j f' hEq
      exact I.A_J.base_piece_disjoint b I.extList[j] f' hEq.symm
    have hmem : eJ ∈ mKeptEdgeList I := List.mem_filter.mpr ⟨List.mem_finRange eJ, hkm⟩
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
    have hidx_M : idx < I.M_graph.m := by
      change idx < I.M_graph.edges.length; omega
    refine ⟨⟨idx, hidx_M⟩, ?_, ?_⟩
    · rintro i _ ⟨_, f', hf'⟩
      rw [hget] at hf'
      exact I.A_J.base_piece_disjoint b i f' hf'.symm
    · have hb_ex : ∃ b' : Fin I.base.m, I.A_J.baseEdge b' = (mKeptEdgeList I)[idx]'hidx :=
        ⟨b, hget.symm⟩
      unfold toGEdgeIdx
      simp only [hidx, hb_ex, ↓reduceDIte]
      have hb_eq : hb_ex.choose = b := I.A_J.baseEdge_inj (hb_ex.choose_spec.trans hget)
      rw [hb_eq, hb]
  · by_cases hext : I.IsExteriorPiece i
    · obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp ((I.mem_extList_iff i).mpr hext)
      let j' : Fin I.kExt := ⟨j, hj⟩
      have hf' : ∃ f' : Fin (I.PGext j').graph.m, I.A_G.pieceEdge I.extList[j'] f' = eG := by
        change ∃ f' : Fin (I.P_G I.extList[j]).graph.m, I.A_G.pieceEdge I.extList[j] f' = eG
        cases hji; exact ⟨f, hf⟩
      obtain ⟨f', hf'⟩ := hf'
      let t : Σ j : Fin I.kExt, Fin (I.PGext j).graph.m := ⟨j', f'⟩
      have ht_mem : t ∈ extEdgeTags I := by
        unfold extEdgeTags
        exact List.mem_flatMap.mpr ⟨j', List.mem_finRange j',
          List.mem_map.mpr ⟨f', List.mem_finRange f', rfl⟩⟩
      obtain ⟨pos, hpos, hget⟩ := List.mem_iff_getElem.mp ht_mem
      let idx := (mKeptEdgeList I).length + pos
      have hidx_M : idx < I.M_graph.m := by
        change idx < I.M_graph.edges.length; omega
      refine ⟨⟨idx, hidx_M⟩, ?_, ?_⟩
      · rintro i' _ ⟨hlt, _, _⟩; dsimp only at hlt; omega
      · unfold toGEdgeIdx
        have hnot_k : ¬ idx < (mKeptEdgeList I).length := by omega
        have hsub : idx - (mKeptEdgeList I).length = pos := by omega
        have hpos' : idx - (mKeptEdgeList I).length < (extEdgeTags I).length := hsub ▸ hpos
        rw [dite_eq_right_of_eq_false (eq_false hnot_k), dite_eq_left_of_eq_true (eq_true hpos')]
        have hget' : (extEdgeTags I)[idx - (mKeptEdgeList I).length]'hpos' = t := by
          simpa [hsub] using hget
        have hcongr : ∀ t₁ t₂ : Σ j : Fin I.kExt, Fin (I.PGext j).graph.m, t₁ = t₂ →
            (I.A_G.pieceEdge I.extList[t₁.1] t₁.2).1 = (I.A_G.pieceEdge I.extList[t₂.1] t₂.2).1 := by
          rintro _ _ rfl; rfl
        exact (hcongr _ t hget').trans (congrArg Fin.val hf')
    · exact (hnot_rem i hext f hf).elim

/-! ## Section 4: Remaining pieces and vortex depth transfer (Step 9 depth bound) -/

/-- Duplicate-free list of all remaining (non-exterior) piece indices. -/
private noncomputable def remList (I : LiftInput) : List (Fin I.k) := by
  classical
  exact (List.finRange I.k).filter fun i => !decide (I.IsExteriorPiece i)

private theorem remList_nodup (I : LiftInput) : (remList I).Nodup :=
  (List.nodup_finRange I.k).filter _

private theorem mem_remList_iff (I : LiftInput) (i : Fin I.k) :
    i ∈ remList I ↔ ¬ I.IsExteriorPiece i := by
  classical
  simp [remList]

private theorem remList_inj (I : LiftInput) {j₁ j₂ : Fin (remList I).length}
    (h : (remList I)[j₁] = (remList I)[j₂]) : j₁ = j₂ :=
  Fin.ext ((List.Nodup.getElem_inj_iff (remList_nodup I)).mp h)

/-- Bundled construction of the new vortex cell `c_new_G` in `I.G` and its depth bound. -/
private structure LiftedVortex (I : LiftInput) (M : MixedCylinder I) (FS : AnnulusSplit I M) where
  c_new_G : Cell
  hc_ports : c_new_G.ports = FS.D.map (toG I)
  hc_face : c_new_G.face = (FS.R_new.cells[FS.R_new.center]'FS.hR_new_cyl.1).face
  hc_verts_iff : ∀ w, w ∈ c_new_G.verts ↔
    (∃ v ∈ (FS.R_new.cells[FS.R_new.center]'FS.hR_new_cyl.1).verts,
      nonRemNonDummy I v ∧ toG I v = w) ∨
    (∃ i : Fin I.k, ¬ I.IsExteriorPiece i ∧ ∃ x < (I.P_G i).graph.n, I.A_G.emb i x = w)
  hc_edges_iff : ∀ e, e ∈ c_new_G.edges ↔
    (∃ eM : Fin I.M_graph.m,
      eM.1 ∈ (FS.R_new.cells[FS.R_new.center]'FS.hR_new_cyl.1).edges ∧
      (∀ i : Fin I.k, ¬ I.IsExteriorPiece i → ¬ isRemEdgeM I i eM.1) ∧
      toGEdgeIdx I eM.1 = e) ∨
    (∃ i : Fin I.k, ¬ I.IsExteriorPiece i ∧ ∃ f : Fin (I.P_G i).graph.m,
      (I.A_G.pieceEdge i f).1 = e)
  hc_depth : (c_new_G.toSociety I.G).depth ≤ I.d + 2 * (I.s / 2) + 6

/-- Construct `c_new_G` by replacing remaining `P_J` pieces inside `c_new` with `P_G` pieces and
prove its society depth is at most `I.d + 2 * (I.s / 2) + 6` via `exchange_society_depth_eq`. -/
private noncomputable def build_lifted_vortex (I : LiftInput) (M : MixedCylinder I)
    (FS : AnnulusSplit I M) : LiftedVortex I M FS := by
  classical
  let c_new := FS.R_new.cells[FS.R_new.center]'FS.hR_new_cyl.1
  let kRem := (remList I).length
  let portsRem : Fin kRem → Finset ℕ := fun j => I.ports (remList I)[j]
  let PGrem : ∀ j : Fin kRem, Piece (portsRem j) := fun j => I.P_G (remList I)[j]
  let PJrem : ∀ j : Fin kRem, Piece (portsRem j) := fun j => I.P_J (remList I)[j]
  let ctxEdges : List (Fin I.M_graph.m) := (List.finRange I.M_graph.m).filter fun e =>
    decide (e.1 ∈ c_new.edges ∧ ∀ i : Fin I.k, ¬ I.IsExteriorPiece i → ¬ isRemEdgeM I i e.1)
  let remGEdges : List ℕ := (List.finRange kRem).flatMap fun j =>
    (List.finRange (PGrem j).graph.m).map fun f => (I.A_G.pieceEdge (remList I)[j] f).1
  let remGVerts : List ℕ := (List.finRange kRem).flatMap fun j =>
    (List.range (PGrem j).graph.n).map fun x => I.A_G.emb (remList I)[j] x
  let D_G : List ℕ := FS.D.map (toG I)
  let c_new_G : Cell := {
    ports := D_G
    verts := (c_new.verts.filter fun v => decide (nonRemNonDummy I v)).map (toG I) ++ remGVerts
    edges := ctxEdges.map (fun e => toGEdgeIdx I e.1) ++ remGEdges
    face := c_new.face
  }
  have hc_verts_iff : ∀ w, w ∈ c_new_G.verts ↔
      (∃ v ∈ c_new.verts, nonRemNonDummy I v ∧ toG I v = w) ∨
      (∃ i : Fin I.k, ¬ I.IsExteriorPiece i ∧ ∃ x < (I.P_G i).graph.n, I.A_G.emb i x = w) := by
    intro w
    simp only [c_new_G, remGVerts, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq,
      List.mem_flatMap, List.mem_finRange, true_and, List.mem_range]
    constructor
    · rintro (⟨v, ⟨hv1, hv2⟩, rfl⟩ | ⟨j, x, hx, rfl⟩)
      · exact Or.inl ⟨v, hv1, hv2, rfl⟩
      · exact Or.inr ⟨(remList I)[j], (mem_remList_iff I _).mp (List.getElem_mem j.2), x, hx, rfl⟩
    · rintro (⟨v, hv1, hv2, rfl⟩ | ⟨i, hrem, x, hx, rfl⟩)
      · exact Or.inl ⟨v, ⟨hv1, hv2⟩, rfl⟩
      · obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp ((mem_remList_iff I i).mpr hrem)
        refine Or.inr ⟨⟨j, hj⟩, x, ?_, ?_⟩
        · change x < (I.P_G (remList I)[j]).graph.n; rw [hji]; exact hx
        · change I.A_G.emb (remList I)[j] x = _; rw [hji]
  have hc_edges_iff : ∀ e, e ∈ c_new_G.edges ↔
      (∃ eM : Fin I.M_graph.m, eM.1 ∈ c_new.edges ∧
        (∀ i : Fin I.k, ¬ I.IsExteriorPiece i → ¬ isRemEdgeM I i eM.1) ∧
        toGEdgeIdx I eM.1 = e) ∨
      (∃ i : Fin I.k, ¬ I.IsExteriorPiece i ∧ ∃ f : Fin (I.P_G i).graph.m,
        (I.A_G.pieceEdge i f).1 = e) := by
    intro e
    simp only [c_new_G, ctxEdges, remGEdges, List.mem_append, List.mem_map, List.mem_filter,
      List.mem_finRange, true_and, decide_eq_true_eq, List.mem_flatMap]
    constructor
    · rintro (⟨eM, ⟨h1, h2⟩, rfl⟩ | ⟨j, f, rfl⟩)
      · exact Or.inl ⟨eM, h1, h2, rfl⟩
      · exact Or.inr ⟨(remList I)[j], (mem_remList_iff I _).mp (List.getElem_mem j.2), f, rfl⟩
    · rintro (⟨eM, h1, h2, rfl⟩ | ⟨i, hrem, f, rfl⟩)
      · exact Or.inl ⟨eM, ⟨h1, h2⟩, rfl⟩
      · obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp ((mem_remList_iff I i).mpr hrem)
        have hf' : ∃ f' : Fin (PGrem ⟨j, hj⟩).graph.m,
            (I.A_G.pieceEdge (remList I)[j] f').1 = (I.A_G.pieceEdge i f).1 := by
          cases hji; exact ⟨f, rfl⟩
        obtain ⟨f', hf'⟩ := hf'
        exact Or.inr ⟨⟨j, hj⟩, f', hf'⟩
  -- Build context graph `ctxGraph` from `ctxEdges`, and assembled graphs `H_G_asm` and `H_J_asm`.
  let ctxGraph : Graph := {
    n := I.G.n
    edges := ctxEdges.map fun e => I.G.edges.getD (toGEdgeIdx I e.1) (0, 0)
  }
  have hctx_valid : ctxGraph.IsValid := by
    intro ed hed
    simp only [ctxGraph, List.mem_map, ctxEdges, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hed
    obtain ⟨eM, ⟨_, hnonrem⟩, rfl⟩ := hed
    obtain ⟨hlt, _, _, _, _⟩ := toGEdgeIdx_spec I hnonrem
    rw [List.getD_eq_getElem _ _ hlt]
    exact I.hSG.1 _ (List.getElem_mem hlt)
  have hportsRem_lt : ∀ j : Fin kRem, portsRem j ⊆ Finset.range ctxGraph.n := fun j p hp =>
    Finset.mem_range.mpr (I.A_G.R_lt p (I.A_G.ports_subset _ hp))
  let H_G_asm : Graph := assemble ctxGraph portsRem PGrem
  let H_J_asm : Graph := assemble ctxGraph portsRem PJrem
  let hA_G := assemble_assembly hctx_valid portsRem PGrem hportsRem_lt
  let hA_J := assemble_assembly hctx_valid portsRem PJrem hportsRem_lt
  have hHG_valid : H_G_asm.IsValid := assemble_isValid hctx_valid portsRem PGrem hportsRem_lt
  have hHJ_valid : H_J_asm.IsValid := assemble_isValid hctx_valid portsRem PJrem hportsRem_lt
  have hDG_nd : D_G.Nodup := by
    refine List.Nodup.map_on ?_ FS.hD_nodup
    intro u hu v hv hEq
    exact toG_injOn I (nonRemNonDummy_of_mem_V_out I M FS ((FS.hV_inter u).mpr hu).1)
      (nonRemNonDummy_of_mem_V_out I M FS ((FS.hV_inter v).mpr hv).1) hEq
  have hDG_sub_ctx : D_G.toFinset ⊆ Finset.range ctxGraph.n := by
    intro w hw
    obtain ⟨v, hvD, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    exact Finset.mem_range.mpr
      (toG_mem_G I (nonRemNonDummy_of_mem_V_out I M FS ((FS.hV_inter v).mpr hvD).1)).1
  have hScnewG_valid : (c_new_G.toSociety I.G).IsValid := by
    refine ⟨?_, hDG_nd, fun w hw => Finset.mem_range.mp (hDG_sub_ctx (List.mem_toFinset.mpr hw))⟩
    intro ed hed
    simp only [Cell.toSociety, List.mem_map] at hed
    obtain ⟨e, he, rfl⟩ := hed
    rcases (hc_edges_iff e).mp he with ⟨eM, _, hnonrem, rfl⟩ | ⟨i, _, f, rfl⟩
    · obtain ⟨hlt, _, _, _, _⟩ := toGEdgeIdx_spec I hnonrem
      rw [List.getD_eq_getElem _ _ hlt]; exact I.hSG.1 _ (List.getElem_mem hlt)
    · rw [List.getD_eq_getElem _ _ (I.A_G.pieceEdge i f).2]
      exact I.hSG.1 _ (List.getElem_mem (I.A_G.pieceEdge i f).2)
  have hSHG_valid : (Society.mk H_G_asm D_G).IsValid :=
    ⟨hHG_valid, hDG_nd, fun w hw => hA_G.ctx_lt w (hDG_sub_ctx (List.mem_toFinset.mpr hw))⟩
  have hSHJ_valid : (Society.mk H_J_asm D_G).IsValid :=
    ⟨hHJ_valid, hDG_nd, fun w hw => hA_J.ctx_lt w (hDG_sub_ctx (List.mem_toFinset.mpr hw))⟩
  have hScnewM_valid : (c_new.toSociety I.M_graph).IsValid :=
    Cell.toSociety_isValid FS.hR_new_rend (List.getElem_mem FS.hR_new_cyl.1)
  -- Step 9a: `(c_new_G.toSociety I.G).depth ≤ (Society.mk H_G_asm D_G).depth` via `ψ_G`.
  let ψ_G : ℕ → ℕ := fun w =>
    if h : ∃ j : Fin kRem, ∃ x < (PGrem j).graph.n, I.A_G.emb (remList I)[j] x = w ∧ w ∉ I.R then
      assembleEmb ctxGraph portsRem PGrem h.choose h.choose_spec.choose
    else w
  have hψG_emb : ∀ (j : Fin kRem) (x : ℕ), x < (PGrem j).graph.n →
      ψ_G (I.A_G.emb (remList I)[j] x) = assembleEmb ctxGraph portsRem PGrem j x := by
    intro j x hx
    by_cases hR : I.A_G.emb (remList I)[j] x ∈ I.R
    · obtain ⟨p, hp, rfl⟩ := (I.A_G.emb_mem_R _ x hx).mp hR
      rw [I.A_G.emb_port _ p hp, assembleEmb_port j hp]
      have hnot : ¬ ∃ j' : Fin kRem, ∃ x' < (PGrem j').graph.n,
          I.A_G.emb (remList I)[j'] x' = p ∧ p ∉ I.R := by
        rintro ⟨_, _, _, _, hnp⟩; exact hnp (I.A_G.ports_subset _ hp)
      dsimp only [ψ_G]; split_ifs with h
      · exact (hnot h).elim
      · rfl
    · have hex : ∃ j' : Fin kRem, ∃ x' < (PGrem j').graph.n,
          I.A_G.emb (remList I)[j'] x' = I.A_G.emb (remList I)[j] x ∧
          I.A_G.emb (remList I)[j] x ∉ I.R := ⟨j, x, hx, rfl, hR⟩
      dsimp only [ψ_G]; split_ifs with hex'
      · have hx' : hex'.choose_spec.choose < (PGrem hex'.choose).graph.n :=
          hex'.choose_spec.choose_spec.1
        have hEq : I.A_G.emb (remList I)[hex'.choose] hex'.choose_spec.choose =
            I.A_G.emb (remList I)[j] x := hex'.choose_spec.choose_spec.2.1
        have hj_eq : hex'.choose = j := by
          by_contra hne
          have hR' := I.A_G.private_disjoint _ _ (fun h => hne (remList_inj I h))
            hex'.choose_spec.choose hx' x hx hEq
          exact hR (hEq ▸ hR')
        have hx_eq : hex'.choose_spec.choose = x := by
          have h1 : ∀ (j₁ : Fin kRem) (x₁ : ℕ), j₁ = j → x₁ < (PGrem j₁).graph.n →
              I.A_G.emb (remList I)[j₁] x₁ = I.A_G.emb (remList I)[j] x → x₁ = x := by
            rintro _ x₁ rfl hx₁ hEq₁; exact I.A_G.emb_inj _ hx₁ hx hEq₁
          exact h1 hex'.choose hex'.choose_spec.choose hj_eq hx' hEq
        have hcongr : ∀ {j₁ j₂ : Fin kRem} {x₁ x₂ : ℕ}, j₁ = j₂ → x₁ = x₂ →
            assembleEmb ctxGraph portsRem PGrem j₁ x₁ =
              assembleEmb ctxGraph portsRem PGrem j₂ x₂ := by
          rintro _ _ _ _ rfl rfl; rfl
        exact hcongr hj_eq hx_eq
      · exact (hex' hex).elim
  have hψG_toG : ∀ {v : ℕ}, nonRemNonDummy I v → ψ_G (toG I v) = toG I v := by
    intro v hv
    have hnot : ¬ ∃ j : Fin kRem, ∃ x < (PGrem j).graph.n,
        I.A_G.emb (remList I)[j] x = toG I v ∧ toG I v ∉ I.R := by
      rintro ⟨j, x, hx, hEq, hnotR⟩
      have hp := (toG_mem_G I hv).2 (remList I)[j]
        ((mem_remList_iff I _).mp (List.getElem_mem j.2)) x hx hEq
      exact hnotR (I.A_G.ports_subset _ hp)
    dsimp only [ψ_G]; simp only [hnot, ↓reduceDIte]
  have hdepth_a : (c_new_G.toSociety I.G).depth ≤ (Society.mk H_G_asm D_G).depth := by
    refine depth_le_of_inj_adj_map hScnewG_valid hSHG_valid ψ_G ?_ ?_ ?_
    · change D_G.map ψ_G = D_G
      conv_rhs => rw [← List.map_id D_G]
      refine List.map_congr_left fun w hw => ?_
      obtain ⟨v, hvD, rfl⟩ := List.mem_map.mp hw
      exact hψG_toG (nonRemNonDummy_of_mem_V_out I M FS ((FS.hV_inter v).mpr hvD).1)
    · intro w₁ hw₁ w₂ hw₂ hEq
      have hw₁_lt : w₁ < I.G.n := hw₁.1
      have hw₂_lt : w₂ < I.G.n := hw₂.1
      dsimp only [ψ_G] at hEq
      by_cases h1 : ∃ j : Fin kRem, ∃ x < (PGrem j).graph.n,
          I.A_G.emb (remList I)[j] x = w₁ ∧ w₁ ∉ I.R <;>
      by_cases h2 : ∃ j : Fin kRem, ∃ x < (PGrem j).graph.n,
          I.A_G.emb (remList I)[j] x = w₂ ∧ w₂ ∉ I.R
      · simp only [h1, h2, ↓reduceDIte] at hEq
        have hx₁ := h1.choose_spec.choose_spec.1
        have hEq₁ := h1.choose_spec.choose_spec.2.1
        have hR₁ := h1.choose_spec.choose_spec.2.2
        have hx₂ := h2.choose_spec.choose_spec.1
        have hEq₂ := h2.choose_spec.choose_spec.2.1
        have hnp₁ : ¬ ∃ p ∈ portsRem h1.choose, (PGrem h1.choose).portVert p = h1.choose_spec.choose := by
          rintro ⟨p, hp, hpv⟩
          have hp_eq := I.A_G.emb_port (remList I)[h1.choose] p hp
          change I.A_G.emb (remList I)[h1.choose] ((PGrem h1.choose).portVert p) = p at hp_eq
          rw [hpv, hEq₁] at hp_eq
          exact hR₁ (hp_eq ▸ I.A_G.ports_subset _ hp)
        have hj : h1.choose = h2.choose := by
          by_contra hne
          have hctx := hA_G.private_disjoint h1.choose h2.choose hne h1.choose_spec.choose hx₁
            h2.choose_spec.choose hx₂ hEq
          have hge : ctxGraph.n ≤ assembleEmb ctxGraph portsRem PGrem h1.choose h1.choose_spec.choose := by
            rw [assembleEmb_priv h1.choose hnp₁]; unfold assembleOffset; omega
          change assembleEmb ctxGraph portsRem PGrem h1.choose h1.choose_spec.choose ∈
            Finset.range ctxGraph.n at hctx
          rw [Finset.mem_range] at hctx; omega
        have hx : h1.choose_spec.choose = h2.choose_spec.choose := by
          have haux : ∀ (j₁ : Fin kRem) (x₁ : ℕ), j₁ = h2.choose → x₁ < (PGrem j₁).graph.n →
              assembleEmb ctxGraph portsRem PGrem j₁ x₁ =
                assembleEmb ctxGraph portsRem PGrem h2.choose h2.choose_spec.choose →
              x₁ = h2.choose_spec.choose := by
            rintro _ x₁ rfl hx₁ hEq₁; exact hA_G.emb_inj h2.choose hx₁ hx₂ hEq₁
          exact haux h1.choose h1.choose_spec.choose hj hx₁ hEq
        have hcongr : ∀ {j₁ j₂ : Fin kRem} {x₁ x₂ : ℕ}, j₁ = j₂ → x₁ = x₂ →
            I.A_G.emb (remList I)[j₁] x₁ = I.A_G.emb (remList I)[j₂] x₂ := by
          rintro _ _ _ _ rfl rfl; rfl
        exact hEq₁.symm.trans ((hcongr hj hx).trans hEq₂)
      · simp only [h1, h2, ↓reduceDIte] at hEq
        have hnp₁ : ¬ ∃ p ∈ portsRem h1.choose, (PGrem h1.choose).portVert p = h1.choose_spec.choose := by
          rintro ⟨p, hp, hpv⟩
          have hp_eq := I.A_G.emb_port (remList I)[h1.choose] p hp
          change I.A_G.emb (remList I)[h1.choose] ((PGrem h1.choose).portVert p) = p at hp_eq
          rw [hpv, h1.choose_spec.choose_spec.2.1] at hp_eq
          exact h1.choose_spec.choose_spec.2.2 (hp_eq ▸ I.A_G.ports_subset _ hp)
        have hge : ctxGraph.n ≤ assembleEmb ctxGraph portsRem PGrem h1.choose h1.choose_spec.choose := by
          rw [assembleEmb_priv h1.choose hnp₁]; unfold assembleOffset; omega
        change I.G.n ≤ _ at hge; omega
      · simp only [h1, h2, ↓reduceDIte] at hEq
        have hnp₂ : ¬ ∃ p ∈ portsRem h2.choose, (PGrem h2.choose).portVert p = h2.choose_spec.choose := by
          rintro ⟨p, hp, hpv⟩
          have hp_eq := I.A_G.emb_port (remList I)[h2.choose] p hp
          change I.A_G.emb (remList I)[h2.choose] ((PGrem h2.choose).portVert p) = p at hp_eq
          rw [hpv, h2.choose_spec.choose_spec.2.1] at hp_eq
          exact h2.choose_spec.choose_spec.2.2 (hp_eq ▸ I.A_G.ports_subset _ hp)
        have hge : ctxGraph.n ≤ assembleEmb ctxGraph portsRem PGrem h2.choose h2.choose_spec.choose := by
          rw [assembleEmb_priv h2.choose hnp₂]; unfold assembleOffset; omega
        change I.G.n ≤ _ at hge; omega
      · simpa only [h1, h2, ↓reduceDIte] using hEq
    · intro u v huv
      rcases huv with ⟨hne, ed, hed, hjoins⟩
      simp only [Cell.toSociety, List.mem_map] at hed
      obtain ⟨e, he, rfl⟩ := hed
      rcases (hc_edges_iff e).mp he with ⟨eM, heM_cnew, hnonrem, rfl⟩ | ⟨i, hrem, f, rfl⟩
      · obtain ⟨hlt, hnr1, hnr2, hGe, _⟩ := toGEdgeIdx_spec I hnonrem
        rw [List.getD_eq_getElem _ _ hlt] at hjoins
        have hGe' : I.G.edges[toGEdgeIdx I eM.1]'hlt =
            (toG I (I.M_graph.edge eM).1, toG I (I.M_graph.edge eM).2) := hGe
        rw [hGe'] at hjoins
        have hψu : ψ_G u = u := by
          rcases hjoins with ⟨h1, _⟩ | ⟨_, h2⟩
          · rw [← h1]; exact hψG_toG hnr1
          · rw [← h2]; exact hψG_toG hnr2
        have hψv : ψ_G v = v := by
          rcases hjoins with ⟨_, h2⟩ | ⟨h1, _⟩
          · rw [← h2]; exact hψG_toG hnr2
          · rw [← h1]; exact hψG_toG hnr1
        rw [hψu, hψv]
        refine (hA_G.adj_iff u v).mpr (Or.inl ⟨hne, I.G.edges.getD (toGEdgeIdx I eM.1) (0, 0), ?_, ?_⟩)
        · simp only [ctxGraph, List.mem_map, ctxEdges, List.mem_filter, List.mem_finRange, true_and,
            decide_eq_true_eq]
          exact ⟨eM, ⟨heM_cnew, hnonrem⟩, rfl⟩
        · rw [List.getD_eq_getElem _ _ hlt, hGe']; exact hjoins
      · obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp ((mem_remList_iff I i).mpr hrem)
        have hf' : ∃ f' : Fin (PGrem ⟨j, hj⟩).graph.m,
            I.A_G.pieceEdge (remList I)[j] f' = I.A_G.pieceEdge i f := by
          cases hji; exact ⟨f, rfl⟩
        obtain ⟨f', hf'⟩ := hf'
        rw [List.getD_eq_getElem _ _ (I.A_G.pieceEdge i f).2] at hjoins
        have hGe : I.G.edges[(I.A_G.pieceEdge i f).1]'(I.A_G.pieceEdge i f).2 =
            (I.A_G.emb (remList I)[j] ((PGrem ⟨j, hj⟩).graph.edge f').1,
             I.A_G.emb (remList I)[j] ((PGrem ⟨j, hj⟩).graph.edge f').2) := by
          change I.G.edge (I.A_G.pieceEdge i f) = _
          rw [← hf']
          exact I.A_G.pieceEdge_eq (remList I)[j] f'
        rw [hGe] at hjoins
        have hval := (PGrem ⟨j, hj⟩).valid _ (List.getElem_mem f'.2)
        have hv1 : ((PGrem ⟨j, hj⟩).graph.edge f').1 < (PGrem ⟨j, hj⟩).graph.n := hval.1
        have hv2 : ((PGrem ⟨j, hj⟩).graph.edge f').2 < (PGrem ⟨j, hj⟩).graph.n := hval.2
        refine (hA_G.adj_iff _ _).mpr (Or.inr ?_)
        rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨⟨j, hj⟩, _, hv1, _, hv2, ⟨fun heq => hne (by rw [← h1, ← h2, heq]),
            (PGrem ⟨j, hj⟩).graph.edge f', List.getElem_mem f'.2, Or.inl ⟨rfl, rfl⟩⟩, ?_, ?_⟩
          · rw [← h1]; exact (hψG_emb ⟨j, hj⟩ _ hv1).symm
          · rw [← h2]; exact (hψG_emb ⟨j, hj⟩ _ hv2).symm
        · refine ⟨⟨j, hj⟩, _, hv2, _, hv1, ⟨fun heq => hne (by rw [← h1, ← h2, heq]),
            (PGrem ⟨j, hj⟩).graph.edge f', List.getElem_mem f'.2, Or.inr ⟨rfl, rfl⟩⟩, ?_, ?_⟩
          · rw [← h2]; exact (hψG_emb ⟨j, hj⟩ _ hv2).symm
          · rw [← h1]; exact (hψG_emb ⟨j, hj⟩ _ hv1).symm
  -- Step 9b: `(Society.mk H_G_asm D_G).depth = (Society.mk H_J_asm D_G).depth`.
  have hdepth_b : (Society.mk H_G_asm D_G).depth = (Society.mk H_J_asm D_G).depth :=
    exchange_society_depth_eq hHG_valid hHJ_valid hA_G hA_J
      (fun j => I.hfolio (remList I)[j]) hDG_nd hDG_sub_ctx
  -- Step 9c: `(Society.mk H_J_asm D_G).depth ≤ (c_new.toSociety I.M_graph).depth` via `ψ_J`.
  have hHJ_priv : ∀ {w : ℕ}, ctxGraph.n ≤ w → w < H_J_asm.n →
      ∃ j : Fin kRem, ∃ x < (PJrem j).graph.n,
        assembleEmb ctxGraph portsRem PJrem j x = w ∧
        ¬ ∃ p ∈ portsRem j, (PJrem j).portVert p = x := by
    intro w hw1 hw2
    rcases hA_J.vert_cover w hw2 with hctx | ⟨j, x, hx, hxw⟩
    · change w ∈ Finset.range ctxGraph.n at hctx; rw [Finset.mem_range] at hctx; omega
    · refine ⟨j, x, hx, hxw, ?_⟩
      rintro ⟨p, hp, rfl⟩
      rw [hA_J.emb_port j p hp] at hxw
      have hlt := Finset.mem_range.mp (hportsRem_lt j hp)
      omega
  let ψ_J : ℕ → ℕ := fun w =>
    if h : ctxGraph.n ≤ w ∧ w < H_J_asm.n then
      let hEx := hHJ_priv h.1 h.2
      I.A_J.emb (remList I)[hEx.choose] hEx.choose_spec.choose
    else if h2 : ∃ v, nonRemNonDummy I v ∧ toG I v = w then
      h2.choose
    else 0
  have hψJ_toG : ∀ {v : ℕ}, nonRemNonDummy I v → ψ_J (toG I v) = v := by
    intro v hv
    have hlt : toG I v < ctxGraph.n := (toG_mem_G I hv).1
    have hnot : ¬ (ctxGraph.n ≤ toG I v ∧ toG I v < H_J_asm.n) := by omega
    have h2 : ∃ u, nonRemNonDummy I u ∧ toG I u = toG I v := ⟨v, hv, rfl⟩
    dsimp only [ψ_J]
    simp only [hnot, h2, ↓reduceDIte]
    exact toG_injOn I h2.choose_spec.1 hv h2.choose_spec.2
  have hψJ_emb : ∀ (j : Fin kRem) (x : ℕ), x < (PJrem j).graph.n →
      ψ_J (assembleEmb ctxGraph portsRem PJrem j x) = I.A_J.emb (remList I)[j] x := by
    intro j x hx
    by_cases hp : ∃ p ∈ portsRem j, (PJrem j).portVert p = x
    · obtain ⟨p, hp_mem, rfl⟩ := hp
      rw [assembleEmb_port j hp_mem]
      have hport : I.A_J.emb (remList I)[j] ((PJrem j).portVert p) = p := I.A_J.emb_port _ p hp_mem
      rw [hport]
      have hR : p ∈ I.R := I.A_J.ports_subset _ hp_mem
      simpa [toG_of_mem_R I hR] using hψJ_toG (Or.inl hR)
    · have hge : ctxGraph.n ≤ assembleEmb ctxGraph portsRem PJrem j x := by
        rw [assembleEmb_priv j hp]; unfold assembleOffset; omega
      have hlt : assembleEmb ctxGraph portsRem PJrem j x < H_J_asm.n :=
        assembleEmb_lt hportsRem_lt j hx
      have hcond : ctxGraph.n ≤ assembleEmb ctxGraph portsRem PJrem j x ∧
          assembleEmb ctxGraph portsRem PJrem j x < H_J_asm.n := ⟨hge, hlt⟩
      dsimp only [ψ_J]
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      have hEx := hHJ_priv hge hlt
      have hx' := hEx.choose_spec.choose_spec.1
      have hEq := hEx.choose_spec.choose_spec.2.1
      have hj : hEx.choose = j := by
        by_contra hne
        have hctx := hA_J.private_disjoint hEx.choose j hne hEx.choose_spec.choose hx' x hx hEq
        change assembleEmb ctxGraph portsRem PJrem hEx.choose hEx.choose_spec.choose ∈
          Finset.range ctxGraph.n at hctx
        rw [hEq, Finset.mem_range] at hctx; omega
      have hx_eq : hEx.choose_spec.choose = x := by
        have haux : ∀ (j₁ : Fin kRem) (x₁ : ℕ), j₁ = j → x₁ < (PJrem j₁).graph.n →
            assembleEmb ctxGraph portsRem PJrem j₁ x₁ =
              assembleEmb ctxGraph portsRem PJrem j x → x₁ = x := by
          rintro j₁ x₁ rfl hx₁ hEq₁; exact hA_J.emb_inj j₁ hx₁ hx hEq₁
        exact haux hEx.choose hEx.choose_spec.choose hj hx' hEq
      have hcongr : ∀ {j₁ j₂ : Fin kRem} {x₁ x₂ : ℕ}, j₁ = j₂ → x₁ = x₂ →
          I.A_J.emb (remList I)[j₁] x₁ = I.A_J.emb (remList I)[j₂] x₂ := by
        rintro _ _ _ _ rfl rfl; rfl
      exact hcongr hj hx_eq
  have hHJ_active_in_im : ∀ {w : ℕ}, w < ctxGraph.n →
      (w ∈ D_G ∨ ∃ u, H_J_asm.adj.Adj w u) →
      ∃ v, nonRemNonDummy I v ∧ toG I v = w := by
    intro w hw_lt hact
    rcases hact with hwD | ⟨u, hwu⟩
    · obtain ⟨v, hvD, rfl⟩ := List.mem_map.mp hwD
      exact ⟨v, nonRemNonDummy_of_mem_V_out I M FS ((FS.hV_inter v).mpr hvD).1, rfl⟩
    · rcases (hA_J.adj_iff w u).mp hwu with hctx | ⟨j, a, ha, _, _, _, hwa, _⟩
      · rcases hctx with ⟨_, ed, hed, hjoins⟩
        simp only [ctxGraph, List.mem_map, ctxEdges, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] at hed
        obtain ⟨eM, ⟨_, hnonrem⟩, rfl⟩ := hed
        obtain ⟨hlt, hnr1, hnr2, hGe, _⟩ := toGEdgeIdx_spec I hnonrem
        rw [List.getD_eq_getElem _ _ hlt] at hjoins
        have hGe' : I.G.edges[toGEdgeIdx I eM.1]'hlt =
            (toG I (I.M_graph.edge eM).1, toG I (I.M_graph.edge eM).2) := hGe
        rw [hGe'] at hjoins
        rcases hjoins with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ⟨_, hnr1, h1⟩
        · exact ⟨_, hnr2, h2⟩
      · have hmem_ctx : hA_J.emb j a ∈ Finset.range ctxGraph.n :=
          Finset.mem_range.mpr (by rw [hwa]; exact hw_lt)
        obtain ⟨p, hp, rfl⟩ := (hA_J.emb_mem_ctx j a ha).mp hmem_ctx
        rw [hA_J.emb_port j p hp] at hwa
        have hR : p ∈ I.R := I.A_J.ports_subset _ hp
        exact ⟨p, Or.inl hR, (toG_of_mem_R I hR).trans hwa⟩
  have hdepth_c : (Society.mk H_J_asm D_G).depth ≤ (c_new.toSociety I.M_graph).depth := by
    refine depth_le_of_inj_adj_map hSHJ_valid hScnewM_valid ψ_J ?_ ?_ ?_
    · change D_G.map ψ_J = c_new.ports
      rw [FS.hR_new_vortex_ports]
      dsimp only [D_G]
      rw [List.map_map]
      conv_rhs => rw [← List.map_id FS.D]
      exact List.map_congr_left fun v hv =>
        hψJ_toG (nonRemNonDummy_of_mem_V_out I M FS ((FS.hV_inter v).mpr hv).1)
    · intro w₁ hw₁ w₂ hw₂ hEq
      by_cases h1 : ctxGraph.n ≤ w₁ <;> by_cases h2 : ctxGraph.n ≤ w₂
      · have hc1 : ctxGraph.n ≤ w₁ ∧ w₁ < H_J_asm.n := ⟨h1, hw₁.1⟩
        have hc2 : ctxGraph.n ≤ w₂ ∧ w₂ < H_J_asm.n := ⟨h2, hw₂.1⟩
        dsimp only [ψ_J] at hEq
        rw [dite_eq_left_of_eq_true (eq_true hc1), dite_eq_left_of_eq_true (eq_true hc2)] at hEq
        have hEx₁ := hHJ_priv h1 hw₁.1
        have hEx₂ := hHJ_priv h2 hw₂.1
        have hx₁ := hEx₁.choose_spec.choose_spec.1
        have hEq₁ := hEx₁.choose_spec.choose_spec.2.1
        have hnp₁ := hEx₁.choose_spec.choose_spec.2.2
        have hx₂ := hEx₂.choose_spec.choose_spec.1
        have hEq₂ := hEx₂.choose_spec.choose_spec.2.1
        have hj : hEx₁.choose = hEx₂.choose := by
          by_contra hne
          have hR := I.A_J.private_disjoint _ _ (fun h => hne (remList_inj I h))
            hEx₁.choose_spec.choose hx₁ hEx₂.choose_spec.choose hx₂ hEq
          obtain ⟨p, hp, hpv⟩ := (I.A_J.emb_mem_R _ hEx₁.choose_spec.choose hx₁).mp hR
          exact hnp₁ ⟨p, hp, hpv⟩
        have hx : hEx₁.choose_spec.choose = hEx₂.choose_spec.choose := by
          have haux : ∀ (j₁ : Fin kRem) (x₁ : ℕ), j₁ = hEx₂.choose → x₁ < (PJrem j₁).graph.n →
              I.A_J.emb (remList I)[j₁] x₁ =
                I.A_J.emb (remList I)[hEx₂.choose] hEx₂.choose_spec.choose →
              x₁ = hEx₂.choose_spec.choose := by
            rintro _ x₁ rfl hx₁ hEq'; exact I.A_J.emb_inj _ hx₁ hx₂ hEq'
          exact haux hEx₁.choose hEx₁.choose_spec.choose hj hx₁ hEq
        have hcongr : ∀ {j₁ j₂ : Fin kRem} {x₁ x₂ : ℕ}, j₁ = j₂ → x₁ = x₂ →
            assembleEmb ctxGraph portsRem PJrem j₁ x₁ =
              assembleEmb ctxGraph portsRem PJrem j₂ x₂ := by
          rintro _ _ _ _ rfl rfl; rfl
        exact hEq₁.symm.trans ((hcongr hj hx).trans hEq₂)
      · obtain ⟨v₂, hv₂_nr, hv₂_eq⟩ := hHJ_active_in_im (by omega) hw₂.2
        have hEx₁ := hHJ_priv h1 hw₁.1
        have hx₁ := hEx₁.choose_spec.choose_spec.1
        have hnp₁ := hEx₁.choose_spec.choose_spec.2.2
        have hc1 : ctxGraph.n ≤ w₁ ∧ w₁ < H_J_asm.n := ⟨h1, hw₁.1⟩
        have hψ₁ : ψ_J w₁ = I.A_J.emb (remList I)[hEx₁.choose] hEx₁.choose_spec.choose := by
          dsimp only [ψ_J]; rw [dite_eq_left_of_eq_true (eq_true hc1)]
        have hψ₂ : ψ_J w₂ = v₂ := hv₂_eq ▸ hψJ_toG hv₂_nr
        rw [hψ₁, hψ₂] at hEq
        rcases hv₂_nr with hR₂ | ⟨hge₂, _⟩
        · obtain ⟨p, hp, hpv⟩ := (I.A_J.emb_mem_R _ hEx₁.choose_spec.choose hx₁).mp (hEq ▸ hR₂)
          exact (hnp₁ ⟨p, hp, hpv⟩).elim
        · have hlt_J : I.A_J.emb (remList I)[hEx₁.choose] hEx₁.choose_spec.choose < I.J.n :=
            I.A_J.emb_lt _ hEx₁.choose_spec.choose hx₁
          change I.J.n + I.C.length ≤ v₂ at hge₂; omega
      · obtain ⟨v₁, hv₁_nr, hv₁_eq⟩ := hHJ_active_in_im (by omega) hw₁.2
        have hEx₂ := hHJ_priv h2 hw₂.1
        have hx₂ := hEx₂.choose_spec.choose_spec.1
        have hnp₂ := hEx₂.choose_spec.choose_spec.2.2
        have hc2 : ctxGraph.n ≤ w₂ ∧ w₂ < H_J_asm.n := ⟨h2, hw₂.1⟩
        have hψ₁ : ψ_J w₁ = v₁ := hv₁_eq ▸ hψJ_toG hv₁_nr
        have hψ₂ : ψ_J w₂ = I.A_J.emb (remList I)[hEx₂.choose] hEx₂.choose_spec.choose := by
          dsimp only [ψ_J]; rw [dite_eq_left_of_eq_true (eq_true hc2)]
        rw [hψ₁, hψ₂] at hEq
        rcases hv₁_nr with hR₁ | ⟨hge₁, _⟩
        · obtain ⟨p, hp, hpv⟩ := (I.A_J.emb_mem_R _ hEx₂.choose_spec.choose hx₂).mp (hEq.symm ▸ hR₁)
          exact (hnp₂ ⟨p, hp, hpv⟩).elim
        · have hlt_J : I.A_J.emb (remList I)[hEx₂.choose] hEx₂.choose_spec.choose < I.J.n :=
            I.A_J.emb_lt _ hEx₂.choose_spec.choose hx₂
          change I.J.n + I.C.length ≤ v₁ at hge₁; omega
      · obtain ⟨v₁, hv₁_nr, hv₁_eq⟩ := hHJ_active_in_im (by omega) hw₁.2
        obtain ⟨v₂, hv₂_nr, hv₂_eq⟩ := hHJ_active_in_im (by omega) hw₂.2
        rw [← hv₁_eq, ← hv₂_eq, hψJ_toG hv₁_nr, hψJ_toG hv₂_nr] at hEq
        rw [← hv₁_eq, ← hv₂_eq, hEq]
    · intro w₁ w₂ hw
      rcases (hA_J.adj_iff w₁ w₂).mp hw with hctx | ⟨j, a, ha, b, hb, hab, rfl, rfl⟩
      · rcases hctx with ⟨hne, ed, hed, hjoins⟩
        simp only [ctxGraph, List.mem_map, ctxEdges, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] at hed
        obtain ⟨eM, ⟨heM_cnew, hnonrem⟩, rfl⟩ := hed
        obtain ⟨hlt, hnr1, hnr2, hGe, _⟩ := toGEdgeIdx_spec I hnonrem
        rw [List.getD_eq_getElem _ _ hlt] at hjoins
        have hGe' : I.G.edges[toGEdgeIdx I eM.1]'hlt =
            (toG I (I.M_graph.edge eM).1, toG I (I.M_graph.edge eM).2) := hGe
        rw [hGe'] at hjoins
        rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2, hψJ_toG hnr1, hψJ_toG hnr2]
          refine ⟨fun heq => hne (by rw [← h1, ← h2, heq]),
            I.M_graph.edges.getD eM.1 (0, 0),
            List.mem_map.mpr ⟨eM.1, heM_cnew, rfl⟩, ?_⟩
          rw [List.getD_eq_getElem _ _ eM.2]; exact Or.inl ⟨rfl, rfl⟩
        · rw [← h1, ← h2, hψJ_toG hnr1, hψJ_toG hnr2]
          refine ⟨fun heq => hne (by rw [← h1, ← h2, heq]),
            I.M_graph.edges.getD eM.1 (0, 0),
            List.mem_map.mpr ⟨eM.1, heM_cnew, rfl⟩, ?_⟩
          rw [List.getD_eq_getElem _ _ eM.2]; exact Or.inr ⟨rfl, rfl⟩
      · change (c_new.toSociety I.M_graph).graph.adj.Adj
          (ψ_J (assembleEmb ctxGraph portsRem PJrem j a))
          (ψ_J (assembleEmb ctxGraph portsRem PJrem j b))
        rw [hψJ_emb j a ha, hψJ_emb j b hb]
        rcases hab with ⟨hne_ab, ep, hep, hjoins⟩
        obtain ⟨f, hf, hget_f⟩ := List.mem_iff_getElem.mp hep
        let i := (remList I)[j]
        have hi_rem : ¬ I.IsExteriorPiece i := (mem_remList_iff I i).mp (List.getElem_mem j.2)
        let eJ := I.A_J.pieceEdge i ⟨f, hf⟩
        have hkm : I.keepMEdge eJ = true := by
          rw [I.keepMEdge_eq_true_iff]
          intro j' f' hEq
          have hne_i : I.extList[j'] ≠ i := fun h =>
            hi_rem (h ▸ (I.mem_extList_iff _).mp (List.getElem_mem j'.2))
          exact I.A_J.piece_edge_disjoint _ _ hne_i f' ⟨f, hf⟩ hEq
        have heJ_mem : eJ ∈ mKeptEdgeList I := List.mem_filter.mpr ⟨List.mem_finRange eJ, hkm⟩
        obtain ⟨idx, hidx, hget_idx⟩ := List.mem_iff_getElem.mp heJ_mem
        have hm := congrArg List.length (M_graph_edges_eq_kept_append_ext I)
        simp only [List.length_append, List.length_map] at hm
        have hidx_M : idx < I.M_graph.m := by
          change idx < I.M_graph.edges.length; omega
        have hrem_e : isRemEdgeM I i idx := ⟨hidx, ⟨f, hf⟩, hget_idx.symm⟩
        have hidx_cnew : idx ∈ c_new.edges := FS.hrem_edges_in_vortex i hi_rem idx hidx_M hrem_e
        have hMe : I.M_graph.edge ⟨idx, hidx_M⟩ =
            (I.A_J.emb i ep.1, I.A_J.emb i ep.2) := by
          rw [I.M_graph_edge_of_lt_kept ⟨idx, hidx_M⟩ hidx]
          change I.J.edge (mKeptEdgeList I)[idx] = _
          rw [hget_idx, I.A_J.pieceEdge_eq]
          change (I.A_J.emb i ((PJrem j).graph.edges[f]'hf).1,
                  I.A_J.emb i ((PJrem j).graph.edges[f]'hf).2) = _
          rw [hget_f]
        refine ⟨fun heq => hne_ab (I.A_J.emb_inj i ha hb heq),
          I.M_graph.edges.getD idx (0, 0),
          List.mem_map.mpr ⟨idx, hidx_cnew, rfl⟩, ?_⟩
        rw [List.getD_eq_getElem _ _ hidx_M]
        change Joins (I.M_graph.edge ⟨idx, hidx_M⟩) _ _
        rw [hMe]
        rcases hjoins with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
  have hdepth_d : (c_new.toSociety I.M_graph).depth ≤ I.d + 2 * (I.s / 2) + 6 :=
    annulus_vortex_society_depth_le I M FS
  exact ⟨c_new_G, rfl, rfl, hc_verts_iff, hc_edges_iff,
    le_trans hdepth_a (hdepth_b ▸ le_trans hdepth_c hdepth_d)⟩

/-! ## Section 5: Relabeling `FS.R_new` to `R_G` and proof of Lemma 8.7 -/

public section

/-- Any valid vortex cell `c_G` of `I.G` with terminals `FS.D.map (toG I)` whose edges are contained
in the lifted vortex edges of `FS : AnnulusSplit I M` (non-remaining `c_new` edges mapped by
`toGEdgeIdx`, plus all remaining `P_G` edges) has society depth at most `I.d + 2 * (I.s / 2) + 6`. -/
theorem lifted_vortex_depth_le_of_annulus (I : LiftInput) (M : MixedCylinder I)
    (FS : AnnulusSplit I M) (c_G : Cell)
    (hcG_valid : (c_G.toSociety I.G).IsValid)
    (hcG_ports : c_G.ports = FS.D.map (toG I))
    (hcG_edges : ∀ e ∈ c_G.edges,
      (∃ eM : Fin I.M_graph.m,
        eM.1 ∈ (FS.R_new.cells[FS.R_new.center]'FS.hR_new_cyl.1).edges ∧
        (∀ i : Fin I.k, ¬ I.IsExteriorPiece i → ¬ isRemEdgeM I i eM.1) ∧
        toGEdgeIdx I eM.1 = e) ∨
      (∃ i : Fin I.k, ¬ I.IsExteriorPiece i ∧ ∃ f : Fin (I.P_G i).graph.m,
        (I.A_G.pieceEdge i f).1 = e)) :
    (c_G.toSociety I.G).depth ≤ I.d + 2 * (I.s / 2) + 6 := by
  let LV := build_lifted_vortex I M FS
  let c_new := FS.R_new.cells[FS.R_new.center]'FS.hR_new_cyl.1
  have hLV_valid : (LV.c_new_G.toSociety I.G).IsValid := by
    refine ⟨fun ed hed => ?_, ?_, ?_⟩
    · simp only [Cell.toSociety, List.mem_map] at hed
      obtain ⟨e, he, rfl⟩ := hed
      rcases (LV.hc_edges_iff e).mp he with ⟨eM, _, hnr, rfl⟩ | ⟨i, _, f, rfl⟩
      · obtain ⟨hlt, _, _, _, _⟩ := toGEdgeIdx_spec I hnr
        rw [List.getD_eq_getElem _ _ hlt]
        exact I.hSG.1 _ (List.getElem_mem hlt)
      · rw [List.getD_eq_getElem _ _ (I.A_G.pieceEdge i f).2]
        exact I.hSG.1 _ (List.getElem_mem _)
    · change LV.c_new_G.ports.Nodup
      rw [LV.hc_ports]
      refine List.Nodup.map_on ?_ FS.hD_nodup
      intro u hu v hv hEq
      exact toG_injOn I (nonRemNonDummy_of_mem_V_out I M FS ((FS.hV_inter u).mpr hu).1)
        (nonRemNonDummy_of_mem_V_out I M FS ((FS.hV_inter v).mpr hv).1) hEq
    · intro w hw
      change w ∈ LV.c_new_G.ports at hw
      rw [LV.hc_ports] at hw
      obtain ⟨v, hvD, rfl⟩ := List.mem_map.mp hw
      exact (toG_mem_G I (nonRemNonDummy_of_mem_V_out I M FS ((FS.hV_inter v).mpr hvD).1)).1
  have hle : (c_G.toSociety I.G).depth ≤ (LV.c_new_G.toSociety I.G).depth := by
    refine depth_le_of_inj_adj_map hcG_valid hLV_valid id ?_ (fun _ _ _ _ h => h) ?_
    · change c_G.ports.map id = LV.c_new_G.ports
      rw [List.map_id, hcG_ports, LV.hc_ports]
    · intro u v ⟨hne, ed, hed, hJ⟩
      simp only [Cell.toSociety, List.mem_map] at hed
      obtain ⟨e, he, rfl⟩ := hed
      exact ⟨hne, I.G.edges.getD e (0, 0),
        List.mem_map.mpr ⟨e, (LV.hc_edges_iff e).mpr (hcG_edges e he), rfl⟩, hJ⟩
  exact le_trans hle LV.hc_depth

end

end MinorDecomp
