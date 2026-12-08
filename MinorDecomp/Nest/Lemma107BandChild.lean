module

public import MinorDecomp.Nest.Lemma107BandHoles
public import MinorDecomp.Nest.SphereInnerMerge
import MinorDecomp.Wram.FastArithHook

/-!
# The child cylinder of one sphere

For an assignment at level `m`, the child of opening `o` is the part of its
sphere between the trace of `D_m` and the top trace, with a center that holds the part of the
inner region assigned to `o`. Its cycles are `D_{m+1}, …, D_{m+q}`.

For `m = 0` the center sits on the face of the opening, and `extractSphereChildCylinder` cuts the
sphere along the top trace. For `m > 0` the center replaces the inside of the trace of `D_m`, and
`cutInnerMergeDisk` cuts along both traces. `BandSphere.child` gives both cases in one form
(`SphereChild`). The flags kept below the top trace are those outside the trace of `D_m`
(`outM`). The center meets the rest at the boundary cycle nodes (`rimN`): the opening nodes for
`m = 0`, and the nodes of `D_m` otherwise.
-/

namespace MinorDecomp

public section

namespace BandSphere

variable {G : Graph} {n : ℕ} (B : BandSphere G n)

/-- The flag `z` is outside the trace of level `m - 1` (no condition for `m = 0`). -/
@[expose] def outM (m : ℕ) (z : Fin B.M.F) : Prop :=
  ∀ h : m - 1 < 3 * n + 2, 0 < m → onChosenSide B.M.toMap (B.Γ ⟨m - 1, h⟩) B.fOut z

/-- The flag `z` is inside the top trace. -/
@[expose] def inTop (z : Fin B.M.F) : Prop :=
  onChosenSide B.M.toMap (B.Γ (top n)) B.fOpen z

/-- The boundary cycle nodes at level `m`: the opening nodes for `m = 0`, the nodes of `D_m`
otherwise. -/
@[expose] def rimN (m : ℕ) : Set ℕ :=
  if m = 0 then {v | v ∈ B.ports}
  else {v | ∃ h : m - 1 < 3 * n + 2, v ∈ (B.D ⟨m - 1, h⟩).verts ∧ B.M.IsNode v}

theorem outM_zero (z : Fin B.M.F) : B.outM 0 z := fun _ h => absurd h (lt_irrefl 0)

theorem outM_of {m : ℕ} (hm : 0 < m) (h : m - 1 < 3 * n + 2) {z : Fin B.M.F}
    (hz : onChosenSide B.M.toMap (B.Γ ⟨m - 1, h⟩) B.fOut z) : B.outM m z := fun _ _ => hz

/-! ## Sides of the traces for a pair of levels -/

/-- A higher trace is outside a lower one, with both flags of each edge. -/
theorem out_t2 {i j : Fin (3 * n + 2)} (hij : i < j) {c : Fin B.M.F} (hc : c ∈ B.Γ j) :
    onChosenSide B.M.toMap (B.Γ i) B.fOut c ∧
      onChosenSide B.M.toMap (B.Γ i) B.fOut (B.M.t2 c) := by
  have h1 := B.trace_out' hij hc
  exact ⟨h1, bs_trans (bs_symm (B.side_t2 (B.trace_off (ne_of_lt hij) hc))) h1⟩

/-- A higher trace is off the opening side of a lower one, with both flags of each edge. -/
theorem not_in_t2 {i j : Fin (3 * n + 2)} (hij : i < j) {c : Fin B.M.F} (hc : c ∈ B.Γ j) :
    ¬ B.M.SameFaceSide (B.Γ i) B.fOpen c ∧ ¬ B.M.SameFaceSide (B.Γ i) B.fOpen (B.M.t2 c) := by
  have h1 := B.trace_out hij hc
  have ht2 := B.side_t2 (B.trace_off (ne_of_lt hij) hc)
  exact ⟨fun h => h1 (bs_symm h), fun h => h1 (bs_symm (bs_trans h (bs_symm ht2)))⟩

/-- Each edge of `G` drawn in the cells is in exactly one cell. -/
theorem cells_cov (e : ℕ) (he : ∃ c ∈ B.cells, e ∈ c.edges) :
    ∃ k : Fin B.cells.length, e ∈ B.cells[k].edges ∧
      ∀ k' : Fin B.cells.length, e ∈ B.cells[k'].edges → k' = k := by
  obtain ⟨c, hc, hec⟩ := he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  refine ⟨⟨i, hi⟩, hec, fun k' hk' => ?_⟩
  by_contra hne
  exact B.cell_edisj k' ⟨i, hi⟩ hne e hk' hec

/-- The chords of the cells crossed by `D i` are on its trace (`cycle_chord_match_of_pieces`). -/
theorem match_of (i : Fin (3 * n + 2)) :
    ∀ (a b : Fin (B.D i).verts.length), a ≠ b →
      B.M.IsNode (B.D i).verts[a] → B.M.IsNode (B.D i).verts[b] →
      (∀ d : ℕ, 0 < d → d < (if a.1 < b.1 then b.1 - a.1 else b.1 + (B.D i).verts.length - a.1) →
        ¬ B.M.IsNode ((B.D i).verts[(a.1 + d) % (B.D i).verts.length]'
          (Nat.mod_lt _ (B.D_cyc i).1))) →
      ∀ (k : Fin B.cells.length) (_ : true = true),
        (B.D i).edges[a.1]'((B.D_cyc i).2.1.symm ▸ a.2) ∈ B.cells[k].edges →
        B.M.OnCycle (B.Γ i) ((B.refs k).chord (B.D i).verts[a] (B.D i).verts[b]) :=
  fun a b hab ha hb hmid k _ hek =>
    cycle_chord_match_of_pieces B.valid B.refs B.cell_edges B.cells_cov B.cell_np B.cell_sh
      (B.D_cyc i) (fun e he => let ⟨k', hk'⟩ := B.D_cov i e he; ⟨_, List.getElem_mem k'.2, hk'⟩)
      (B.Γ_match i) a b hab ha hb hmid k hek

/-! ## The child -/

/-- **The child cylinder of a sphere at level `m`** with `q` cycles `D_{m+1}, …, D_{m+q}` and
center `(V_ctr, E_ctr)`. The fields are those of `SphereChildOutput` and `InnerMergeOutput`, with
the flags kept below the top trace written `outM m`. -/
structure SphereChild (m q : ℕ) (hmq : m + q ≤ 3 * n) (V_ctr E_ctr : List ℕ) (rev : Bool) where
  H_c : Subgraph
  Ω_c : List ℕ
  S_c : Society
  emb : SocietyEmbed S_c G H_c.verts H_c.edges Ω_c
  vInv : ℕ → ℕ
  eInv : ℕ → ℕ
  R_c : Rendition
  hR_c : R_c.IsRendition S_c
  hCyl_c : R_c.IsCylindrical
  T_c : TracedMap S_c R_c
  arcChoice_c : Fin R_c.cells.length → Bool
  C_c : Fin q → Cycle
  hN_c : T_c.IsNest hR_c C_c
  hS_c : S_c.IsValid
  hH_sub : H_c.IsSubgraphOf G
  hΩ_eq : Ω_c = if rev then B.topList.reverse else B.topList
  hv_left : ∀ u < S_c.graph.n, vInv (emb.vEmb u) = u
  hv_right : ∀ v ∈ H_c.verts, emb.vEmb (vInv v) = v ∧ vInv v < S_c.graph.n
  he_left : ∀ i < S_c.graph.m, eInv (emb.eEmb i) = i
  he_right : ∀ e ∈ H_c.edges, emb.eEmb (eInv e) = e ∧ eInv e < S_c.graph.m
  hCc_eq : ∀ i : Fin q, C_c i = pullCycle vInv eInv (B.D ⟨m + i.1, by wr_omega⟩)
  hH_verts : ∀ v, v ∈ H_c.verts ↔
    (∃ z : Fin B.M.F, B.outM m z ∧ (B.inTop z ∨ B.M.OnCycle (B.Γ (top n)) z) ∧
      B.M.lab z = some v) ∨
    v ∈ V_ctr ∨
    ∃ k : Fin B.cells.length, B.outM m (B.refs k).faceA ∧ B.inTop (B.refs k).faceA ∧
      v ∈ B.cells[k].verts
  hH_edges : ∀ e, e ∈ H_c.edges ↔
    e ∈ E_ctr ∨
    ∃ k : Fin B.cells.length, B.outM m (B.refs k).faceA ∧ B.inTop (B.refs k).faceA ∧
      e ∈ B.cells[k].edges
  hIV_M : ∀ (i : Fin q) (u : ℕ), u < S_c.graph.n →
    (u ∈ (T_c.innerSubgraph arcChoice_c
        (T_c.fullTrace hR_c (hN_c.grounded i) (hN_c.avoids_center i))).verts ↔
      (emb.vEmb u ∈ (B.D ⟨m + i.1, by wr_omega⟩).verts ∧ B.M.IsNode (emb.vEmb u)) ∨
      emb.vEmb u ∈ V_ctr ∨
      (∃ k : Fin B.cells.length, B.outM m (B.refs k).faceA ∧ B.inTop (B.refs k).faceA ∧
        B.M.SameFaceSide (B.Γ ⟨m + i.1, by wr_omega⟩) (B.refs k).faceA B.fOpen ∧
        emb.vEmb u ∈ B.cells[k].verts) ∨
      (∃ z : Fin B.M.F, B.outM m z ∧ B.inTop z ∧ B.M.lab z = some (emb.vEmb u) ∧
        B.M.SameFaceSide (B.Γ ⟨m + i.1, by wr_omega⟩) z B.fOpen))
  hIE_M : ∀ (i : Fin q) (e : ℕ), e < S_c.graph.m →
    (e ∈ (T_c.innerSubgraph arcChoice_c
        (T_c.fullTrace hR_c (hN_c.grounded i) (hN_c.avoids_center i))).edges ↔
      emb.eEmb e ∈ E_ctr ∨
      ∃ k : Fin B.cells.length, B.outM m (B.refs k).faceA ∧ B.inTop (B.refs k).faceA ∧
        B.M.SameFaceSide (B.Γ ⟨m + i.1, by wr_omega⟩) (B.refs k).faceA B.fOpen ∧
        emb.eEmb e ∈ B.cells[k].edges)

/-- **The child cylinder of a sphere**: cut the sphere along the top trace,
and for `m > 0` also along the trace of `D_m`, and put the center `(V_ctr, E_ctr)` on the cut.
The center contains the boundary cycle nodes, lies in `G`, has no edge in a cell kept below the top
trace, and meets the kept flags and cells only at boundary cycle nodes. -/
theorem child (m q : ℕ) (hmq : m + q ≤ 3 * n) (V_ctr E_ctr : List ℕ) (rev : Bool)
    (c1 : ∀ v ∈ B.rimN m, v ∈ V_ctr) (c2 : ∀ v ∈ V_ctr, v < G.n)
    (c3 : ∀ e ∈ E_ctr, ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ V_ctr ∧ (G.edge ⟨e, h⟩).2 ∈ V_ctr)
    (c4 : ∀ e ∈ E_ctr, ∀ k : Fin B.cells.length, B.outM m (B.refs k).faceA →
      e ∉ B.cells[k].edges)
    (c5 : ∀ v ∈ V_ctr, ∀ z, B.outM m z → B.M.lab z = some v → v ∈ B.rimN m)
    (c6 : ∀ k : Fin B.cells.length, B.outM m (B.refs k).faceA →
      ∀ v ∈ V_ctr, v ∈ B.cells[k].verts → v ∈ B.rimN m) :
    Nonempty (B.SphereChild m q hmq V_ctr E_ctr rev) := by
  classical
  have hlt : ∀ i : Fin q, m + i.1 < 3 * n + 2 := fun i => by have := i.2; wr_omega
  let Dc : Fin q → Cycle := fun i => B.D ⟨m + i.1, hlt i⟩
  let Γc : Fin q → List (Fin B.M.F) := fun i => B.Γ ⟨m + i.1, hlt i⟩
  have hDtop : ∀ i : Fin q, (⟨m + i.1, hlt i⟩ : Fin (3 * n + 2)) < top n := fun i => by
    show m + i.1 < 3 * n + 1
    have := i.2
    wr_omega
  have hDne : ∀ i j : Fin q, i ≠ j →
      (⟨m + i.1, hlt i⟩ : Fin (3 * n + 2)) ≠ ⟨m + j.1, hlt j⟩ := fun i j hne h =>
    hne (Fin.ext (by have := congrArg Fin.val h; simp only at this; wr_omega))
  have hDlt : ∀ i j : Fin q, i < j →
      (⟨m + i.1, hlt i⟩ : Fin (3 * n + 2)) < ⟨m + j.1, hlt j⟩ := fun i j hij => by
    show m + i.1 < m + j.1
    have : i.1 < j.1 := hij
    wr_omega
  have hlab : ∀ (i : Fin (3 * n + 2)), ∀ c ∈ B.Γ i, ∃ v, B.M.lab c = some v :=
    fun i c hc => let ⟨v, _, hl⟩ := B.lab_of_trace hc; ⟨v, hl⟩
  have hfaces : ∀ k₁ k₂ : Fin B.cells.length, k₁ ≠ k₂ →
      ¬ B.M.SameFace (B.refs k₁).faceA (B.refs k₂).faceA ∧
      (∀ _ : true = true, ¬ B.M.SameFace (B.refs k₁).faceB (B.refs k₂).faceA) ∧
      (∀ _ : true = true, ¬ B.M.SameFace (B.refs k₁).faceA (B.refs k₂).faceB) ∧
      (∀ (_ : true = true) (_ : true = true),
        ¬ B.M.SameFace (B.refs k₁).faceB (B.refs k₂).faceB) := fun k₁ k₂ hne =>
    let h := B.cell_faces k₁ k₂ hne
    ⟨h.1, fun _ => h.2.2.1, fun _ => h.2.1, fun _ _ => h.2.2.2⟩
  by_cases hm : m = 0
  · -- the center on the face of the opening
    have hrim : ∀ v, v ∈ B.rimN m ↔ v ∈ B.ports := by
      intro v
      unfold rimN
      rw [if_pos hm]
      exact Iff.rfl
    have hout : ∀ z, B.outM m z := fun z => hm ▸ B.outM_zero z
    obtain ⟨ch⟩ := extractSphereChildCylinder B.valid B.sphere B.fOpen B.nodes_lt
      B.cells (fun k => (B.refs k).faceA) (fun _ => true) (fun k _ => B.refs k)
      (fun _ _ => rfl) B.cell_ord B.cell_nd (fun _ h => Bool.noConfusion h) hfaces
      (fun k => ⟨(B.cell_open k).1, fun _ => (B.cell_open k).2⟩)
      (fun k₁ k₂ _ _ hne => B.cell_chords k₁ k₂ hne)
      B.cell_edges B.cell_edisj B.cell_np B.cell_sh
      B.ports V_ctr E_ctr B.ports_nodup (fun v hv => c1 v ((hrim v).mpr hv)) c2 B.ports_app c3
      (fun e he c hc hec => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
        exact c4 e he ⟨i, hi⟩ (hout _) hec)
      (fun v hv ⟨z, hz⟩ => (hrim v).mp (c5 v hv z (hout z) hz))
      (fun c hc v hv hvc => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
        exact (hrim v).mp (c6 ⟨i, hi⟩ (hout _) v hv hvc))
      (B.Γ (top n)) (B.Γ_cyc _) (hlab _) rev Dc Γc
      (fun i => B.D_cyc _)
      (fun i e he => let ⟨k, hk⟩ := B.D_cov _ e he; ⟨k, B.cells_in_face (hDtop i) he hk, hk⟩)
      (fun i => (B.cells_on_side (ne_of_lt (hDtop i)) (side := B.fOpen)
        (fun _ hc => (B.trace_in (hDtop i) hc).1)).2.1)
      (fun i j hne => B.D_disj _ _ (hDne i j hne))
      (fun i => B.D_miss (ne_of_lt (hDtop i)))
      (fun _ _ h => Bool.noConfusion h)
      (fun i => B.Γ_cyc _) (fun i => hlab _)
      (fun i c hc => B.trace_in (hDtop i) hc)
      (fun i => B.Γ_nodes _)
      (fun i c hc => B.not_in_t2 (hDtop i) hc)
      (fun i j hij c hc => (B.trace_in (hDlt i j hij) hc).1)
      (fun i => B.match_of _)
    refine ⟨⟨ch.H_c, ch.Ω_c, ch.S_c, ch.emb, ch.vInv, ch.eInv, ch.R_c, ch.hR_c, ch.hCyl_c, ch.T_c,
      ch.arcChoice_c, ch.C_c, ch.hN_c, ch.hS_c, ch.hH_sub, ch.hΩ_eq, ch.hv_left, ch.hv_right,
      ch.he_left, ch.he_right, ch.hCc_eq, ?_, ?_, ?_, ?_⟩⟩
    · intro v
      rw [ch.hH_verts v]
      constructor
      · rintro (⟨z, hz, hl⟩ | hv | ⟨k, hk, hv⟩)
        · exact Or.inl ⟨z, hout z, hz, hl⟩
        · exact Or.inr (Or.inl hv)
        · exact Or.inr (Or.inr ⟨k, hout _, hk, hv⟩)
      · rintro (⟨z, _, hz, hl⟩ | hv | ⟨k, _, hk, hv⟩)
        · exact Or.inl ⟨z, hz, hl⟩
        · exact Or.inr (Or.inl hv)
        · exact Or.inr (Or.inr ⟨k, hk, hv⟩)
    · intro e
      rw [ch.hH_edges e]
      constructor
      · rintro (he | ⟨k, hk, he⟩)
        · exact Or.inl he
        · exact Or.inr ⟨k, hout _, hk, he⟩
      · rintro (he | ⟨k, _, hk, he⟩)
        · exact Or.inl he
        · exact Or.inr ⟨k, hk, he⟩
    · intro i u hu
      rw [ch.hIV_M i u hu]
      constructor
      · rintro (h | h | ⟨k, hk, hs, hv⟩ | ⟨z, hz, hl, hs⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl ⟨k, hout _, hk, hs, hv⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨z, hout z, hz, hl, hs⟩))
      · rintro (h | h | ⟨k, _, hk, hs, hv⟩ | ⟨z, _, hz, hl, hs⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl ⟨k, hk, hs, hv⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨z, hz, hl, hs⟩))
    · intro i e he
      rw [ch.hIE_M i e he]
      constructor
      · rintro (h | ⟨k, hk, hs, he⟩)
        · exact Or.inl h
        · exact Or.inr ⟨k, hout _, hk, hs, he⟩
      · rintro (h | ⟨k, _, hk, hs, he⟩)
        · exact Or.inl h
        · exact Or.inr ⟨k, hk, hs, he⟩
  · -- the center replaces the inside of the trace of `D_m`
    have hm1 : m - 1 < 3 * n + 2 := by wr_omega
    let iM : Fin (3 * n + 2) := ⟨m - 1, hm1⟩
    have hpos : 0 < m := Nat.pos_of_ne_zero hm
    have hrim : ∀ v, v ∈ B.rimN m ↔ v ∈ (B.D iM).verts ∧ B.M.IsNode v := by
      intro v
      unfold rimN
      rw [if_neg hm]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hm1, h⟩⟩
    have hout : ∀ z, B.outM m z ↔ onChosenSide B.M.toMap (B.Γ iM) B.fOut z :=
      fun z => ⟨fun h => h hm1 hpos, fun h => B.outM_of hpos hm1 h⟩
    have hMi : ∀ i : Fin q, iM < ⟨m + i.1, hlt i⟩ := fun i => by
      show m - 1 < m + i.1
      wr_omega
    have hMtop : iM < top n := by
      show m - 1 < 3 * n + 1
      wr_omega
    have hrimΓ : ∀ v, v ∈ B.rimN m → ∃ c ∈ B.Γ iM, B.M.lab c = some v := fun v hv =>
      (B.Γ_nodes iM v).mpr ((hrim v).mp hv)
    obtain ⟨ch⟩ := cutInnerMergeDisk B.valid B.sphere B.fOpen B.fOut B.nodes_lt
      B.cells (fun k => (B.refs k).faceA) (fun _ => true) (fun k _ => B.refs k)
      (fun _ _ => rfl) B.cell_ord B.cell_nd (fun _ h => Bool.noConfusion h) hfaces
      (fun k₁ k₂ _ _ hne => B.cell_chords k₁ k₂ hne)
      B.cell_edges B.cell_edisj B.cell_np B.cell_sh
      (B.Γ iM) (B.Γ_cyc _) (hlab _) V_ctr E_ctr
      (fun c hc v hl => c1 v ((hrim v).mpr ⟨by
        obtain ⟨w, hw, hlw⟩ := B.lab_of_trace hc
        rw [hl] at hlw
        cases hlw
        exact hw, c, hl⟩))
      c2 c3
      (fun e he k hk => c4 e he k ((hout _).mpr hk))
      (fun v hv ⟨z, hz, hl⟩ => by
        rcases hz with hz | hz
        · exact hrimΓ v (c5 v hv z ((hout z).mpr hz) hl)
        · obtain ⟨w, hw, hlw⟩ := B.lab_of_onCycle hz
          rw [hl] at hlw
          cases hlw
          exact (B.Γ_nodes iM v).mpr ⟨hw, z, hl⟩)
      (fun k hk v hv hvk => hrimΓ v (c6 k ((hout _).mpr hk) v hv hvk))
      (B.Γ (top n)) (B.Γ_cyc _) (hlab _)
      (fun c hc => B.out_t2 hMtop hc)
      (fun c hc => B.trace_in hMtop hc)
      rev Dc Γc
      (fun i => B.D_cyc _)
      (fun i e he => let ⟨k, hk⟩ := B.D_cov _ e he;
        ⟨k, B.cells_out_face (hMi i) he hk, B.cells_in_face (hDtop i) he hk, hk⟩)
      (fun i => by
        obtain ⟨k₁, k₂, hne, h₁, h₂, ⟨e₁, he₁, hk₁⟩, ⟨e₂, he₂, hk₂⟩⟩ :=
          (B.cells_on_side (ne_of_lt (hDtop i)) (side := B.fOpen)
            (fun _ hc => (B.trace_in (hDtop i) hc).1)).2.1
        exact ⟨k₁, k₂, hne, B.cells_out_face (hMi i) he₁ hk₁, h₁,
          B.cells_out_face (hMi i) he₂ hk₂, h₂, ⟨e₁, he₁, hk₁⟩, ⟨e₂, he₂, hk₂⟩⟩)
      (fun i j hne => B.D_disj _ _ (hDne i j hne))
      (fun i => B.D_miss (ne_of_lt (hDtop i)))
      (fun i => B.D_miss (ne_of_gt (hMi i)))
      (fun _ _ h => Bool.noConfusion h)
      (fun i => B.Γ_cyc _) (fun i => hlab _)
      (fun i c hc => B.out_t2 (hMi i) hc)
      (fun i c hc => B.trace_in (hDtop i) hc)
      (fun i => B.Γ_nodes _)
      (fun i c hc => B.trace_in (hMi i) hc)
      (fun i c hc => B.not_in_t2 (hDtop i) hc)
      (fun i j hij c hc => (B.trace_in (hDlt i j hij) hc).1)
      (fun i => B.match_of _)
    refine ⟨⟨ch.H_c, ch.Ω_c, ch.S_c, ch.emb, ch.vInv, ch.eInv, ch.R_c, ch.hR_c, ch.hCyl_c, ch.T_c,
      ch.arcChoice_c, ch.C_c, ch.hN_c, ch.hS_c, ch.hH_sub, ch.hΩ_eq, ch.hv_left, ch.hv_right,
      ch.he_left, ch.he_right, ch.hCc_eq, ?_, ?_, ?_, ?_⟩⟩
    · intro v
      rw [ch.hH_verts v]
      constructor
      · rintro (⟨z, hm', hz, hl⟩ | hv | ⟨k, hm', hk, hv⟩)
        · exact Or.inl ⟨z, (hout z).mpr hm', hz, hl⟩
        · exact Or.inr (Or.inl hv)
        · exact Or.inr (Or.inr ⟨k, (hout _).mpr hm', hk, hv⟩)
      · rintro (⟨z, hm', hz, hl⟩ | hv | ⟨k, hm', hk, hv⟩)
        · exact Or.inl ⟨z, (hout z).mp hm', hz, hl⟩
        · exact Or.inr (Or.inl hv)
        · exact Or.inr (Or.inr ⟨k, (hout _).mp hm', hk, hv⟩)
    · intro e
      rw [ch.hH_edges e]
      constructor
      · rintro (he | ⟨k, hm', hk, he⟩)
        · exact Or.inl he
        · exact Or.inr ⟨k, (hout _).mpr hm', hk, he⟩
      · rintro (he | ⟨k, hm', hk, he⟩)
        · exact Or.inl he
        · exact Or.inr ⟨k, (hout _).mp hm', hk, he⟩
    · intro i u hu
      rw [ch.hIV_M i u hu]
      constructor
      · rintro (h | h | ⟨k, hm', hk, hs, hv⟩ | ⟨z, hm', hz, hl, hs⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl ⟨k, (hout _).mpr hm', hk, hs, hv⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨z, (hout z).mpr hm', hz, hl, hs⟩))
      · rintro (h | h | ⟨k, hm', hk, hs, hv⟩ | ⟨z, hm', hz, hl, hs⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl ⟨k, (hout _).mp hm', hk, hs, hv⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨z, (hout z).mp hm', hz, hl, hs⟩))
    · intro i e he
      rw [ch.hIE_M i e he]
      constructor
      · rintro (h | ⟨k, hm', hk, hs, he⟩)
        · exact Or.inl h
        · exact Or.inr ⟨k, (hout _).mpr hm', hk, hs, he⟩
      · rintro (h | ⟨k, hm', hk, hs, he⟩)
        · exact Or.inl h
        · exact Or.inr ⟨k, (hout _).mp hm', hk, hs, he⟩

end BandSphere

end

end MinorDecomp
