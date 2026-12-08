module

public import MinorDecomp.Society.PieceDecomp
public import MinorDecomp.Society.CapCross
public import MinorDecomp.Society.CapMap
import MinorDecomp.Society.Peel
import MinorDecomp.Maps.KeepSurface
import Mathlib.Data.Finset.Card
import MinorDecomp.Wram.FastArithHook

/-!
# Capped and mixed graphs for Lemma 8.7 (Steps 1–2)

This file sets up the capped graphs `G_cap0` (before exterior exchanges), `G_cap` (after exterior
exchanges), and the mixed graph `M_graph` for **Lemma 8.7 (Lifting through terminal partitions)** of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of
November 27, 2026):

> Call a piece exterior if it is assigned no edge of `H` and meets `V(H)` only at its attachment
> vertices on `C`. Keep separate auxiliary copies of the steps of `C` and `Ω`. Remove the interior
> vertices and edges of `H`. Let `m` be the number of contacts, and list them as `c_1, …, c_m` in
> the order of `C`. Inside `C` draw a second cycle on `c'_1, …, c'_m` and, for each cyclic index
> `i`, join `c'_i` to `c_i, c_{i+1}`. … Exchange all exterior pieces for their originals and run
> `Disk` on the society with this auxiliary graph. It is cross-free: a cross transfers through the
> attachment vertices to the drawing with the auxiliary graph before the exchanges, which is
> vortex-free. … Four disjoint end segments therefore link `C` to `Ω` outside `H` and transfer
> through the exchanges.

## Design note (vertex-ID alignment)

Both context graphs `C_cap_graph` and `C_M_graph` are given the exact same vertex count
`J.n + C.length` (with `c'_r = J.n + r`), and `G_cap = assemble C_cap_graph portsExt PGext` and
`M_graph = assemble C_M_graph portsExt PGext` assemble the exact same exterior pieces `PGext`.
Consequently `G_cap.n = M_graph.n` and `assembleEmb` agree definitionally, while `G_cap0` and
`G_cap` share the exact same `Context.ofGraph C_cap_graph` so `exchange_hasProperCross_iff` and
`exchange_hasDisjointPaths_iff` apply directly.

## Main definitions and results

* `LiftInput`: bundle of all hypotheses of Lemma 8.7.
* `LiftInput.IsExteriorPiece`, `LiftInput.extList`, `LiftInput.C_cap_graph`, `LiftInput.C_M_graph`,
  `LiftInput.G_cap0`, `LiftInput.G_cap`, `LiftInput.M_J_graph`, `LiftInput.M_graph`.
* `LiftInput.cap0_hasOrdinaryRendition`: `(G_cap0, Ω)` admits an vortex-free disk rendition.
* `LiftInput.cap_not_hasProperCross`: `(G_cap, Ω)` has no proper cross.
* `LiftInput.cap_has_four_disjoint_paths`: `G_cap.HasDisjointPaths C.toFinset Ω.toFinset 4`.
* `LiftInput.M_graph_hasProperCross`: `(M_graph, Ω)` has a proper cross.
-/

namespace MinorDecomp

/-! ## Section 1: Input bundle and graph constructions -/

@[expose] public section

/-- Bundle of the hypotheses of Lemma 8.7 (Lifting through terminal partitions). -/
structure LiftInput where
  G : Graph
  J : Graph
  base : Graph
  Ω : List ℕ
  R : Finset ℕ
  k : ℕ
  s : ℕ
  d : ℕ
  ports : Fin k → Finset ℕ
  P_G : ∀ i : Fin k, Piece (ports i)
  P_J : ∀ i : Fin k, Piece (ports i)
  A_G : EdgeAssembly G base R ports P_G
  A_J : EdgeAssembly J base R ports P_J
  hSG : (Society.mk G Ω).IsValid
  hSJ : (Society.mk J Ω).IsValid
  hΩR : Ω.toFinset ⊆ R
  hports_s : ∀ i, (ports i).card ≤ s
  hfolio : ∀ i, (P_G i).terminalFolio = (P_J i).terminalFolio
  hcompact : ∀ i, (P_J i).IsCompactPiece
  hnonrural : ¬ (Society.mk J Ω).HasOrdinaryRendition
  R_J : Rendition
  hRJ_rend : R_J.IsRendition ⟨J, Ω⟩
  hRJ_cyl : R_J.IsCylindrical
  hRJ_depth : R_J.DepthAtMost ⟨J, Ω⟩ d

namespace LiftInput

/-- The distinguished vortex cell `c_H` of `R_J`. -/
def cH (I : LiftInput) : Cell := I.R_J.cells[I.R_J.center]'I.hRJ_cyl.1

/-- The cyclic contact list `C` of the vortex `c_H`. -/
def C (I : LiftInput) : List ℕ := I.cH.ports

/-- Both `|Ω| ≥ 4` and `|C| ≥ 4`. -/
theorem four_le_Ω_and_C (I : LiftInput) : 4 ≤ I.Ω.length ∧ 4 ≤ I.C.length :=
  four_le_sites_of_not_hasOrdinaryRendition I.hSJ I.hnonrural I.hRJ_rend I.hRJ_cyl

/-- A piece `i` is *exterior* if it owns no edge of `H` and meets `V(H)` only at
its terminals on `C`. -/
def IsExteriorPiece (I : LiftInput) (i : Fin I.k) : Prop :=
  (∀ f : Fin (I.P_J i).graph.m, (I.A_J.pieceEdge i f).1 ∉ I.cH.edges) ∧
  (∀ v < (I.P_J i).graph.n, I.A_J.emb i v ∈ I.cH.verts →
    I.A_J.emb i v ∈ I.ports i ∧ I.A_J.emb i v ∈ I.C)

/-- Duplicate-free list of all exterior piece indices. -/
noncomputable def extList (I : LiftInput) : List (Fin I.k) := by
  classical
  exact (List.finRange I.k).filter (fun i => decide (I.IsExteriorPiece i))

/-- Number of exterior pieces. -/
noncomputable def kExt (I : LiftInput) : ℕ := I.extList.length

/-- Terminal sets of the exterior pieces. -/
noncomputable def portsExt (I : LiftInput) (j : Fin I.kExt) : Finset ℕ :=
  I.ports (I.extList[j])

/-- Compact exterior pieces (from `J`). -/
noncomputable def PJext (I : LiftInput) (j : Fin I.kExt) : Piece (I.portsExt j) :=
  I.P_J (I.extList[j])

/-- Original exterior pieces (from `G`). -/
noncomputable def PGext (I : LiftInput) (j : Fin I.kExt) : Piece (I.portsExt j) :=
  I.P_G (I.extList[j])

/-- Fresh cap vertex labels `C' = [J.n, J.n + 1, …, J.n + |C| - 1]`. -/
def C' (I : LiftInput) : List ℕ :=
  (List.range I.C.length).map (fun r => I.J.n + r)

/-- Predicate selecting edges of `J` kept in the mixed context `C_M_graph`: all edges not owned by
any exterior piece (including `c_H.edges`, base edges, and remaining-piece edges). -/
noncomputable def keepMEdge (I : LiftInput) (e : Fin I.J.m) : Bool := by
  classical
  exact decide (∀ j : Fin I.kExt, ∀ f : Fin (I.PJext j).graph.m, I.A_J.pieceEdge I.extList[j] f ≠ e)

/-- Predicate selecting edges of `J` kept in the capped context `C_cap_graph`: all edges not in
`c_H.edges` and not owned by any exterior piece. -/
noncomputable def keepCapEdge (I : LiftInput) (e : Fin I.J.m) : Bool := by
  classical
  exact decide (e.1 ∉ I.cH.edges ∧
    ∀ j : Fin I.kExt, ∀ f : Fin (I.PJext j).graph.m, I.A_J.pieceEdge I.extList[j] f ≠ e)

/-- Auxiliary boundary cycle edges on `Ω`. -/
def ΩRimEdges (I : LiftInput) : List (ℕ × ℕ) :=
  (List.finRange I.Ω.length).map fun t =>
    (I.Ω[t], I.Ω[(t.1 + 1) % I.Ω.length]'(Nat.mod_lt _ (by have := I.four_le_Ω_and_C.1; omega)))

/-- Auxiliary boundary cycle edges on `C`. -/
def CRimEdges (I : LiftInput) : List (ℕ × ℕ) :=
  (List.finRange I.C.length).map fun r =>
    (I.C[r], I.C[(r.1 + 1) % I.C.length]'(Nat.mod_lt _ (by have := I.four_le_Ω_and_C.2; omega)))

/-- Auxiliary inner cap cycle edges on `C'`. -/
def C'RimEdges (I : LiftInput) : List (ℕ × ℕ) :=
  (List.finRange I.C.length).map fun r =>
    (I.J.n + r.1, I.J.n + (r.1 + 1) % I.C.length)

/-- Auxiliary cap spoke edges `(c'_r, c_r)`. -/
def spoke1Edges (I : LiftInput) : List (ℕ × ℕ) :=
  (List.finRange I.C.length).map fun r => (I.J.n + r.1, I.C[r])

/-- Auxiliary cap spoke edges `(c'_r, c_{(r+1)%m})`. -/
def spoke2Edges (I : LiftInput) : List (ℕ × ℕ) :=
  (List.finRange I.C.length).map fun r =>
    (I.J.n + r.1, I.C[(r.1 + 1) % I.C.length]'(Nat.mod_lt _ (by have := I.four_le_Ω_and_C.2; omega)))

/-- Kept `J`-edges in the capped context. -/
noncomputable def capKeepEdges (I : LiftInput) : List (ℕ × ℕ) :=
  ((List.finRange I.J.m).filter I.keepCapEdge).map I.J.edge

/-- Kept `J`-edges in the mixed context. -/
noncomputable def mKeepEdges (I : LiftInput) : List (ℕ × ℕ) :=
  ((List.finRange I.J.m).filter I.keepMEdge).map I.J.edge

/-- Context graph for the capped societies `G_cap0` and `G_cap` (vertex count `J.n + |C|`). -/
noncomputable def C_cap_graph (I : LiftInput) : Graph where
  n := I.J.n + I.C.length
  edges := I.capKeepEdges ++ I.ΩRimEdges ++ I.CRimEdges ++ I.C'RimEdges ++ I.spoke1Edges ++ I.spoke2Edges

/-- Context graph for the mixed societies `M_J_graph` and `M_graph` (vertex count `J.n + |C|`). -/
noncomputable def C_M_graph (I : LiftInput) : Graph where
  n := I.J.n + I.C.length
  edges := I.mKeepEdges

/-- Capped graph BEFORE exchanging exterior pieces (`P_J` pieces assembled onto `C_cap_graph`). -/
noncomputable def G_cap0 (I : LiftInput) : Graph :=
  assemble I.C_cap_graph I.portsExt I.PJext

/-- Capped graph AFTER exchanging exterior pieces (`P_G` pieces assembled onto `C_cap_graph`). -/
noncomputable def G_cap (I : LiftInput) : Graph :=
  assemble I.C_cap_graph I.portsExt I.PGext

/-- Mixed graph BEFORE exchanging exterior pieces (`P_J` pieces assembled onto `C_M_graph`). -/
noncomputable def M_J_graph (I : LiftInput) : Graph :=
  assemble I.C_M_graph I.portsExt I.PJext

/-- Mixed graph AFTER exchanging exterior pieces (`P_G` pieces assembled onto `C_M_graph`). -/
noncomputable def M_graph (I : LiftInput) : Graph :=
  assemble I.C_M_graph I.portsExt I.PGext

/-- Vertex map sending old private IDs of exterior `P_J` pieces in `J` to their assembled IDs in
`G_cap0` (and identically in `M_J_graph`), while fixing all other vertices of `J`. -/
noncomputable def phi (I : LiftInput) (u : ℕ) : ℕ := by
  classical
  exact if h : ∃ j : Fin I.kExt, ∃ v < (I.PJext j).graph.n,
      I.A_J.emb I.extList[j] v = u ∧ u ∉ I.R then
    let j := h.choose
    let v := h.choose_spec.choose
    assembleEmb I.C_cap_graph I.portsExt I.PJext j v
  else u

end LiftInput

end

/-! ## Section 2: Basic structural lemmas on `LiftInput` -/

public section

namespace LiftInput

theorem extList_nodup (I : LiftInput) : I.extList.Nodup :=
  (List.nodup_finRange I.k).filter _

theorem mem_extList_iff (I : LiftInput) (i : Fin I.k) :
    i ∈ I.extList ↔ I.IsExteriorPiece i := by
  classical
  simp [extList]

theorem extList_inj (I : LiftInput) {j₁ j₂ : Fin I.kExt}
    (h : I.extList[j₁] = I.extList[j₂]) : j₁ = j₂ :=
  Fin.ext ((List.Nodup.getElem_inj_iff I.extList_nodup).mp h)

theorem cH_mem (I : LiftInput) : I.cH ∈ I.R_J.cells :=
  List.getElem_mem I.hRJ_cyl.1

theorem C_nodup (I : LiftInput) : I.C.Nodup :=
  (I.hRJ_rend.2.2.2.2.1 _ I.cH_mem).1

theorem C_lt (I : LiftInput) {v : ℕ} (hv : v ∈ I.C) : v < I.J.n :=
  (I.hRJ_rend.2.2.2.2.1 _ I.cH_mem).2.2.1 v ((I.hRJ_rend.2.2.2.2.1 _ I.cH_mem).2.1 v hv)

theorem C'_length (I : LiftInput) : I.C'.length = I.C.length := by
  simp [C']

theorem C'_get (I : LiftInput) (r : Fin I.C.length) :
    I.C'[r.1]'(by rw [I.C'_length]; exact r.2) = I.J.n + r.1 := by
  simp [C']

theorem C'_nodup (I : LiftInput) : I.C'.Nodup := by
  unfold C'
  exact (List.nodup_range).map (fun a b h => by omega)

theorem mem_C'_iff (I : LiftInput) {v : ℕ} :
    v ∈ I.C' ↔ I.J.n ≤ v ∧ v < I.J.n + I.C.length := by
  simp only [C', List.mem_map, List.mem_range]
  constructor
  · rintro ⟨r, hr, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨v - I.J.n, by omega, by omega⟩

theorem CC'_nodup (I : LiftInput) : (I.C ++ I.C').Nodup := by
  rw [List.nodup_append]
  refine ⟨I.C_nodup, I.C'_nodup, fun a ha b hb h => ?_⟩
  have h1 := I.C_lt ha
  have h2 := (I.mem_C'_iff.mp hb).1
  omega

theorem portsExt_subset_cap (I : LiftInput) (j : Fin I.kExt) :
    I.portsExt j ⊆ Finset.range I.C_cap_graph.n := by
  intro v hv
  have hvR : v ∈ I.R := I.A_J.ports_subset I.extList[j] hv
  have hvJ : v < I.J.n := I.A_J.R_lt v hvR
  exact Finset.mem_range.mpr (by change v < I.J.n + I.C.length; omega)

theorem portsExt_subset_M (I : LiftInput) (j : Fin I.kExt) :
    I.portsExt j ⊆ Finset.range I.C_M_graph.n :=
  I.portsExt_subset_cap j

theorem keepMEdge_eq_true_iff (I : LiftInput) (e : Fin I.J.m) :
    I.keepMEdge e = true ↔
      ∀ j : Fin I.kExt, ∀ f : Fin (I.PJext j).graph.m, I.A_J.pieceEdge I.extList[j] f ≠ e := by
  classical
  unfold keepMEdge; simp

theorem keepCapEdge_eq_true_iff (I : LiftInput) (e : Fin I.J.m) :
    I.keepCapEdge e = true ↔
      e.1 ∉ I.cH.edges ∧
      ∀ j : Fin I.kExt, ∀ f : Fin (I.PJext j).graph.m, I.A_J.pieceEdge I.extList[j] f ≠ e := by
  classical
  unfold keepCapEdge; simp

theorem C_cap_graph_isValid (I : LiftInput) : I.C_cap_graph.IsValid := by
  have hΩ4 : 4 ≤ I.Ω.length := I.four_le_Ω_and_C.1
  have hC4 : 4 ≤ I.C.length := I.four_le_Ω_and_C.2
  intro e he
  simp only [C_cap_graph, List.mem_append] at he
  change e.1 < I.J.n + I.C.length ∧ e.2 < I.J.n + I.C.length
  rcases he with ((((h | h) | h) | h) | h) | h
  · simp only [capKeepEdges, List.mem_map] at h
    obtain ⟨idx, _, rfl⟩ := h
    have hvalid : (I.J.edge idx).1 < I.J.n ∧ (I.J.edge idx).2 < I.J.n :=
      I.hSJ.1 (I.J.edge idx) (List.getElem_mem idx.2)
    exact ⟨by omega, by omega⟩
  · simp only [ΩRimEdges, List.mem_map] at h
    obtain ⟨t, _, rfl⟩ := h
    have h1 : I.Ω[t] < I.J.n := I.hSJ.2.2 _ (List.getElem_mem t.2)
    have hlt2 : (t.1 + 1) % I.Ω.length < I.Ω.length := Nat.mod_lt _ (by omega)
    have h2 : I.Ω[(t.1 + 1) % I.Ω.length]'hlt2 < I.J.n := I.hSJ.2.2 _ (List.getElem_mem hlt2)
    exact ⟨by omega, by omega⟩
  · simp only [CRimEdges, List.mem_map] at h
    obtain ⟨r, _, rfl⟩ := h
    have h1 : I.C[r] < I.J.n := I.C_lt (List.getElem_mem r.2)
    have hlt2 : (r.1 + 1) % I.C.length < I.C.length := Nat.mod_lt _ (by omega)
    have h2 : I.C[(r.1 + 1) % I.C.length]'hlt2 < I.J.n := I.C_lt (List.getElem_mem hlt2)
    exact ⟨by omega, by omega⟩
  · simp only [C'RimEdges, List.mem_map] at h
    obtain ⟨r, _, rfl⟩ := h
    have hr : r.1 < I.C.length := r.2
    have hm : (r.1 + 1) % I.C.length < I.C.length := Nat.mod_lt _ (by omega)
    exact ⟨by omega, by omega⟩
  · simp only [spoke1Edges, List.mem_map] at h
    obtain ⟨r, _, rfl⟩ := h
    have hr : r.1 < I.C.length := r.2
    have h2 : I.C[r] < I.J.n := I.C_lt (List.getElem_mem r.2)
    exact ⟨by omega, by omega⟩
  · simp only [spoke2Edges, List.mem_map] at h
    obtain ⟨r, _, rfl⟩ := h
    have hr : r.1 < I.C.length := r.2
    have hlt2 : (r.1 + 1) % I.C.length < I.C.length := Nat.mod_lt _ (by omega)
    have h2 : I.C[(r.1 + 1) % I.C.length]'hlt2 < I.J.n := I.C_lt (List.getElem_mem hlt2)
    exact ⟨by omega, by omega⟩

theorem C_M_graph_isValid (I : LiftInput) : I.C_M_graph.IsValid := by
  intro e he
  simp only [C_M_graph, mKeepEdges, List.mem_map] at he
  obtain ⟨idx, _, rfl⟩ := he
  have hvalid : (I.J.edge idx).1 < I.J.n ∧ (I.J.edge idx).2 < I.J.n :=
    I.hSJ.1 (I.J.edge idx) (List.getElem_mem idx.2)
  change (I.J.edge idx).1 < I.J.n + I.C.length ∧ (I.J.edge idx).2 < I.J.n + I.C.length
  omega

theorem G_cap0_isValid (I : LiftInput) : I.G_cap0.IsValid :=
  assemble_isValid I.C_cap_graph_isValid I.portsExt I.PJext I.portsExt_subset_cap

theorem G_cap_isValid (I : LiftInput) : I.G_cap.IsValid :=
  assemble_isValid I.C_cap_graph_isValid I.portsExt I.PGext I.portsExt_subset_cap

theorem M_J_graph_isValid (I : LiftInput) : I.M_J_graph.IsValid :=
  assemble_isValid I.C_M_graph_isValid I.portsExt I.PJext I.portsExt_subset_M

theorem M_graph_isValid (I : LiftInput) : I.M_graph.IsValid :=
  assemble_isValid I.C_M_graph_isValid I.portsExt I.PGext I.portsExt_subset_M

theorem G_cap_n_eq_M_graph_n (I : LiftInput) : I.G_cap.n = I.M_graph.n := rfl

theorem assembleEmb_PG_eq (I : LiftInput) :
    assembleEmb I.C_cap_graph I.portsExt I.PGext = assembleEmb I.C_M_graph I.portsExt I.PGext := rfl

theorem assembleEmb_PJ_eq (I : LiftInput) :
    assembleEmb I.C_cap_graph I.portsExt I.PJext = assembleEmb I.C_M_graph I.portsExt I.PJext := rfl

theorem Ω_subset_cap_ctx (I : LiftInput) :
    I.Ω.toFinset ⊆ (Context.ofGraph I.C_cap_graph I.C_cap_graph_isValid).verts := by
  intro v hv
  have hlt : v < I.J.n := I.hSJ.2.2 v (List.mem_toFinset.mp hv)
  exact Finset.mem_range.mpr (by change v < I.J.n + I.C.length; omega)

theorem C_subset_cap_ctx (I : LiftInput) :
    I.C.toFinset ⊆ (Context.ofGraph I.C_cap_graph I.C_cap_graph_isValid).verts := by
  intro v hv
  have := I.C_lt (List.mem_toFinset.mp hv)
  exact Finset.mem_range.mpr (by change v < I.J.n + I.C.length; omega)

theorem S_cap_isValid (I : LiftInput) : (Society.mk I.G_cap I.Ω).IsValid :=
  ⟨I.G_cap_isValid, I.hSJ.2.1, fun v hv =>
    (assemble_assembly I.C_cap_graph_isValid I.portsExt I.PGext I.portsExt_subset_cap).ctx_lt v
      (I.Ω_subset_cap_ctx (List.mem_toFinset.mpr hv))⟩

theorem S_M_isValid (I : LiftInput) : (Society.mk I.M_graph I.Ω).IsValid :=
  ⟨I.M_graph_isValid, I.hSJ.2.1, fun v hv =>
    (assemble_assembly I.C_M_graph_isValid I.portsExt I.PGext I.portsExt_subset_M).ctx_lt v
      (I.Ω_subset_cap_ctx (List.mem_toFinset.mpr hv))⟩

/-! ### Properties of `phi` -/

theorem phi_of_mem_R (I : LiftInput) {u : ℕ} (hu : u ∈ I.R) : I.phi u = u := by
  classical
  have hneg : ¬ ∃ j : Fin I.kExt, ∃ v < (I.PJext j).graph.n,
      I.A_J.emb I.extList[j] v = u ∧ u ∉ I.R := by
    rintro ⟨_, _, _, _, hnotR⟩; exact hnotR hu
  unfold phi; simp only [hneg, ↓reduceDIte]

theorem phi_of_mem_Ω (I : LiftInput) {u : ℕ} (hu : u ∈ I.Ω) : I.phi u = u :=
  I.phi_of_mem_R (I.hΩR (List.mem_toFinset.mpr hu))

theorem phi_of_mem_cH (I : LiftInput) {u : ℕ} (hu : u ∈ I.cH.verts) : I.phi u = u := by
  classical
  have hneg : ¬ ∃ j : Fin I.kExt, ∃ v < (I.PJext j).graph.n,
      I.A_J.emb I.extList[j] v = u ∧ u ∉ I.R := by
    rintro ⟨j, v, hv, rfl, hnotR⟩
    have hext : I.IsExteriorPiece I.extList[j] := (I.mem_extList_iff _).mp (List.getElem_mem j.2)
    have hp : I.A_J.emb I.extList[j] v ∈ I.ports I.extList[j] := (hext.2 v hv hu).1
    exact hnotR (I.A_J.ports_subset I.extList[j] hp)
  unfold phi; simp only [hneg, ↓reduceDIte]

theorem phi_of_ext_emb (I : LiftInput) (j : Fin I.kExt) {v : ℕ} (hv : v < (I.PJext j).graph.n) :
    I.phi (I.A_J.emb I.extList[j] v) = assembleEmb I.C_cap_graph I.portsExt I.PJext j v := by
  classical
  by_cases huR : I.A_J.emb I.extList[j] v ∈ I.R
  · obtain ⟨p, hp, rfl⟩ := (I.A_J.emb_mem_R I.extList[j] v hv).mp huR
    have hp' : p ∈ I.portsExt j := hp
    rw [I.A_J.emb_port I.extList[j] p hp, I.phi_of_mem_R (I.A_J.ports_subset I.extList[j] hp)]
    exact (assembleEmb_port (C := I.C_cap_graph) (ports := I.portsExt) (P := I.PJext) j hp').symm
  · have hex : ∃ j' : Fin I.kExt, ∃ v' < (I.PJext j').graph.n,
        I.A_J.emb I.extList[j'] v' = I.A_J.emb I.extList[j] v ∧ I.A_J.emb I.extList[j] v ∉ I.R :=
      ⟨j, v, hv, rfl, huR⟩
    unfold phi
    simp only [hex, ↓reduceDIte]
    have hv' : hex.choose_spec.choose < (I.PJext hex.choose).graph.n := hex.choose_spec.choose_spec.1
    have heq : I.A_J.emb I.extList[hex.choose] hex.choose_spec.choose = I.A_J.emb I.extList[j] v :=
      hex.choose_spec.choose_spec.2.1
    have hj_eq : hex.choose = j := by
      by_contra hne
      have hne_k : I.extList[hex.choose] ≠ I.extList[j] := fun h => hne (I.extList_inj h)
      have hR := I.A_J.private_disjoint _ _ hne_k _ hv' v hv heq
      exact huR (heq ▸ hR)
    have hv_eq : hex.choose_spec.choose = v := by
      have hlt' : ∀ {a b : Fin I.kExt} {x : ℕ}, a = b →
          x < (I.PJext a).graph.n → I.A_J.emb I.extList[a] x = I.A_J.emb I.extList[j] v →
          x < (I.PJext b).graph.n ∧ I.A_J.emb I.extList[b] x = I.A_J.emb I.extList[j] v := by
        rintro a _ x rfl h1 h2; exact ⟨h1, h2⟩
      obtain ⟨hv'', heq''⟩ := hlt' hj_eq hv' heq
      exact I.A_J.emb_inj I.extList[j] hv'' hv heq''
    have hcongr : ∀ {j1 j2 : Fin I.kExt} {v1 v2 : ℕ}, j1 = j2 → v1 = v2 →
        assembleEmb I.C_cap_graph I.portsExt I.PJext j1 v1 =
        assembleEmb I.C_cap_graph I.portsExt I.PJext j2 v2 := by
      rintro _ _ _ _ rfl rfl; rfl
    exact hcongr hj_eq hv_eq

theorem phi_of_not_ext_priv (I : LiftInput) {u : ℕ}
    (h : ¬ ∃ j : Fin I.kExt, ∃ v < (I.PJext j).graph.n, I.A_J.emb I.extList[j] v = u ∧ u ∉ I.R) :
    I.phi u = u := by
  classical
  unfold phi; simp only [h, ↓reduceDIte]

theorem phi_lt (I : LiftInput) {u : ℕ} (hu : u < I.J.n) : I.phi u < I.G_cap0.n := by
  classical
  unfold phi
  split_ifs with h
  · exact assembleEmb_lt I.portsExt_subset_cap h.choose h.choose_spec.choose_spec.1
  · have hctx := (assemble_assembly I.C_cap_graph_isValid I.portsExt I.PJext I.portsExt_subset_cap).ctx_lt
      u (Finset.mem_range.mpr (by change u < I.J.n + I.C.length; omega))
    exact hctx

private theorem assembleEmb_ge_of_ext_priv (I : LiftInput) {w : ℕ}
    (h : ∃ j : Fin I.kExt, ∃ x < (I.PJext j).graph.n, I.A_J.emb I.extList[j] x = w ∧ w ∉ I.R) :
    I.J.n + I.C.length ≤ assembleEmb I.C_cap_graph I.portsExt I.PJext h.choose h.choose_spec.choose := by
  have hnp : ¬ ∃ p ∈ I.portsExt h.choose, (I.PJext h.choose).portVert p = h.choose_spec.choose := by
    rintro ⟨p, hp, hpv⟩
    have hnotR : I.A_J.emb I.extList[h.choose] h.choose_spec.choose ∉ I.R :=
      h.choose_spec.choose_spec.2.1.symm ▸ h.choose_spec.choose_spec.2.2
    have hp' : p ∈ I.ports I.extList[h.choose] := hp
    have hport : I.A_J.emb I.extList[h.choose] ((I.PJext h.choose).portVert p) = p :=
      I.A_J.emb_port I.extList[h.choose] p hp'
    rw [← hpv, hport] at hnotR
    exact hnotR (I.A_J.ports_subset _ hp')
  rw [assembleEmb_priv (C := I.C_cap_graph) h.choose hnp]
  have hoff : I.C_cap_graph.n ≤ assembleOffset I.C_cap_graph I.portsExt I.PJext h.choose := by
    unfold assembleOffset; exact Nat.le_add_right _ _
  change I.J.n + I.C.length ≤ _ at hoff
  omega

theorem phi_not_mem_C' (I : LiftInput) {u : ℕ} (hu : u < I.J.n) : I.phi u ∉ I.C' := by
  classical
  intro hmem
  obtain ⟨h1, h2⟩ := I.mem_C'_iff.mp hmem
  unfold phi at h1 h2
  split_ifs at h1 h2 with h
  · have hge := I.assembleEmb_ge_of_ext_priv h
    dsimp only at h2
    omega
  · omega

theorem phi_injOn (I : LiftInput) : Set.InjOn I.phi (Set.Iio I.J.n) := by
  classical
  intro u hu v hv heq
  have hu' : u < I.J.n := hu
  have hv' : v < I.J.n := hv
  unfold phi at heq
  split_ifs at heq with h1 h2 h2
  · dsimp only at heq
    let hA := assemble_assembly I.C_cap_graph_isValid I.portsExt I.PJext I.portsExt_subset_cap
    have hx1 := h1.choose_spec.choose_spec.1
    have hx2 := h2.choose_spec.choose_spec.1
    have hj_eq : h1.choose = h2.choose := by
      by_contra hne
      have hctx : assembleEmb I.C_cap_graph I.portsExt I.PJext h1.choose h1.choose_spec.choose ∈
          Finset.range I.C_cap_graph.n :=
        hA.private_disjoint h1.choose h2.choose hne _ hx1 _ hx2 heq
      have hlt : assembleEmb I.C_cap_graph I.portsExt I.PJext h1.choose h1.choose_spec.choose <
          I.J.n + I.C.length := Finset.mem_range.mp hctx
      have hge := I.assembleEmb_ge_of_ext_priv h1
      omega
    have hx_eq : h1.choose_spec.choose = h2.choose_spec.choose := by
      have htrans : ∀ {a b : Fin I.kExt} {x y : ℕ}, a = b →
          x < (I.PJext a).graph.n → y < (I.PJext b).graph.n →
          assembleEmb I.C_cap_graph I.portsExt I.PJext a x =
          assembleEmb I.C_cap_graph I.portsExt I.PJext b y → x = y := by
        rintro a _ x y rfl hx hy h
        exact hA.emb_inj a hx hy h
      exact htrans hj_eq hx1 hx2 heq
    have hcongr : ∀ {a b : Fin I.kExt} {x y : ℕ}, a = b → x = y →
        I.A_J.emb I.extList[a] x = I.A_J.emb I.extList[b] y := by
      rintro _ _ _ _ rfl rfl; rfl
    rw [← h1.choose_spec.choose_spec.2.1, ← h2.choose_spec.choose_spec.2.1]
    exact hcongr hj_eq hx_eq
  · dsimp only at heq; have := I.assembleEmb_ge_of_ext_priv h1; omega
  · dsimp only at heq; have := I.assembleEmb_ge_of_ext_priv h2; omega
  · exact heq

/-- Every edge `e` of `J` with `keepMEdge e = true` has BOTH endpoints fixed by `phi`. -/
theorem phi_eq_of_keepMEdge (I : LiftInput) {e : Fin I.J.m} (hk : I.keepMEdge e = true) :
    I.phi (I.J.edge e).1 = (I.J.edge e).1 ∧ I.phi (I.J.edge e).2 = (I.J.edge e).2 := by
  classical
  have hno_ext := (I.keepMEdge_eq_true_iff e).mp hk
  have hnot_priv : ∀ w, (w = (I.J.edge e).1 ∨ w = (I.J.edge e).2) →
      ¬ ∃ j : Fin I.kExt, ∃ v < (I.PJext j).graph.n, I.A_J.emb I.extList[j] v = w ∧ w ∉ I.R := by
    rintro w hw ⟨j, v, hv, hvw, hwR⟩
    rcases I.A_J.edge_cover e with ⟨be, hbe⟩ | ⟨i, f, hif⟩
    · have hbase := I.A_J.base_edges_in_R _ (List.getElem_mem be.2)
      have hedge := I.A_J.baseEdge_eq be
      rw [hbe] at hedge
      rcases hw with rfl | rfl
      · exact hwR (hedge ▸ hbase.1)
      · exact hwR (hedge ▸ hbase.2)
    · have hne : i ≠ I.extList[j] := fun h => by
        subst h; exact hno_ext j f hif
      have hf_val := (I.P_J i).valid _ (List.getElem_mem f.2)
      have hedge := I.A_J.pieceEdge_eq i f
      rw [hif] at hedge
      rcases hw with rfl | rfl
      · have heq : I.A_J.emb I.extList[j] v = I.A_J.emb i ((I.P_J i).graph.edge f).1 := by
          rw [hvw, hedge]
        exact hwR (hvw ▸ I.A_J.private_disjoint _ _ hne.symm v hv _ hf_val.1 heq)
      · have heq : I.A_J.emb I.extList[j] v = I.A_J.emb i ((I.P_J i).graph.edge f).2 := by
          rw [hvw, hedge]
        exact hwR (hvw ▸ I.A_J.private_disjoint _ _ hne.symm v hv _ hf_val.2 heq)
  exact ⟨I.phi_of_not_ext_priv (hnot_priv _ (Or.inl rfl)),
    I.phi_of_not_ext_priv (hnot_priv _ (Or.inr rfl))⟩

/-- Every edge `e` of `J` maps under `phi` to an edge of `M_J_graph`. -/
theorem phi_edge_in_M_J (I : LiftInput) (e : Fin I.J.m) :
    (I.phi (I.J.edge e).1, I.phi (I.J.edge e).2) ∈ I.M_J_graph.edges := by
  classical
  by_cases hk : I.keepMEdge e = true
  · obtain ⟨h1, h2⟩ := I.phi_eq_of_keepMEdge hk
    rw [h1, h2]
    apply List.mem_append_left
    simp only [C_M_graph, mKeepEdges, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
    exact ⟨e, hk, rfl⟩
  · have hex : ∃ j : Fin I.kExt, ∃ f : Fin (I.PJext j).graph.m, I.A_J.pieceEdge I.extList[j] f = e := by
      unfold keepMEdge at hk
      simp only [decide_eq_true_eq, not_forall, Classical.not_not] at hk
      exact hk
    obtain ⟨j, f, hfe⟩ := hex
    have hedge := I.A_J.pieceEdge_eq I.extList[j] f
    rw [hfe] at hedge
    have hfv := (I.PJext j).valid _ (List.getElem_mem f.2)
    have h1 : I.phi (I.A_J.emb I.extList[j] ((I.P_J I.extList[j]).graph.edge f).1) =
        assembleEmb I.C_M_graph I.portsExt I.PJext j ((I.PJext j).graph.edge f).1 := by
      rw [← I.assembleEmb_PJ_eq]; exact I.phi_of_ext_emb j hfv.1
    have h2 : I.phi (I.A_J.emb I.extList[j] ((I.P_J I.extList[j]).graph.edge f).2) =
        assembleEmb I.C_M_graph I.portsExt I.PJext j ((I.PJext j).graph.edge f).2 := by
      rw [← I.assembleEmb_PJ_eq]; exact I.phi_of_ext_emb j hfv.2
    rw [hedge]; dsimp only; rw [h1, h2]
    apply List.mem_append_right
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
    exact ⟨j, (I.PJext j).graph.edge f, List.getElem_mem f.2, rfl⟩

/-- Every edge `e` of `J` NOT in `c_H.edges` maps under `phi` to an edge of `G_cap0`. -/
theorem phi_edge_in_G_cap0 (I : LiftInput) (e : Fin I.J.m) (he : e.1 ∉ I.cH.edges) :
    (I.phi (I.J.edge e).1, I.phi (I.J.edge e).2) ∈ I.G_cap0.edges := by
  classical
  by_cases hk : I.keepMEdge e = true
  · obtain ⟨h1, h2⟩ := I.phi_eq_of_keepMEdge hk
    rw [h1, h2]
    apply List.mem_append_left
    simp only [C_cap_graph, List.mem_append]
    left; left; left; left; left
    simp only [capKeepEdges, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
    exact ⟨e, (I.keepCapEdge_eq_true_iff e).mpr ⟨he, (I.keepMEdge_eq_true_iff e).mp hk⟩, rfl⟩
  · have hex : ∃ j : Fin I.kExt, ∃ f : Fin (I.PJext j).graph.m, I.A_J.pieceEdge I.extList[j] f = e := by
      have h := (I.keepMEdge_eq_true_iff e).not.mp hk
      push Not at h; exact h
    obtain ⟨j, f, hfe⟩ := hex
    have hedge := I.A_J.pieceEdge_eq I.extList[j] f
    rw [hfe] at hedge
    have hfv := (I.PJext j).valid _ (List.getElem_mem f.2)
    have h1 : I.phi (I.A_J.emb I.extList[j] ((I.P_J I.extList[j]).graph.edge f).1) =
        assembleEmb I.C_cap_graph I.portsExt I.PJext j ((I.PJext j).graph.edge f).1 :=
      I.phi_of_ext_emb j hfv.1
    have h2 : I.phi (I.A_J.emb I.extList[j] ((I.P_J I.extList[j]).graph.edge f).2) =
        assembleEmb I.C_cap_graph I.portsExt I.PJext j ((I.PJext j).graph.edge f).2 :=
      I.phi_of_ext_emb j hfv.2
    rw [hedge]; dsimp only; rw [h1, h2]
    apply List.mem_append_right
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
    exact ⟨j, (I.PJext j).graph.edge f, List.getElem_mem f.2, rfl⟩

/-! ## Section 3: Ordinary rendition of `(G_cap0, Ω)` and cross-freeness of `(G_cap, Ω)` -/

/-- Relabeling a valid `NodeMap` by a function injective on its node set preserves validity,
Euler characteristic, faces, and maps every `AppearsAround` list pointwise. -/
private def relabelNodeMap (M : NodeMap) (f : ℕ → ℕ) : NodeMap where
  toMap := M.toMap
  lab z := (M.lab z).map f

private theorem relabelNodeMap_isValid {M : NodeMap} (hM : M.IsValid) {f : ℕ → ℕ}
    (hinj : ∀ u v, M.IsNode u → M.IsNode v → f u = f v → u = v) :
    (relabelNodeMap M f).IsValid := by
  refine ⟨hM.1, fun z => ⟨?_, ?_⟩, fun a b w ha hb => ?_⟩
  · simp [relabelNodeMap, (hM.2.1 z).1]
  · simp [relabelNodeMap, (hM.2.1 z).2]
  · simp only [relabelNodeMap, Option.map_eq_some_iff] at ha hb
    obtain ⟨u, hua, rfl⟩ := ha
    obtain ⟨v, hvb, heq⟩ := hb
    have huv : u = v := hinj u v ⟨a, hua⟩ ⟨b, hvb⟩ heq.symm
    subst huv
    exact hM.2.2 a b u hua hvb

private theorem relabelNodeMap_isNode_iff (M : NodeMap) (f : ℕ → ℕ) (w : ℕ) :
    (relabelNodeMap M f).IsNode w ↔ ∃ u, M.IsNode u ∧ f u = w := by
  constructor
  · rintro ⟨z, hz⟩
    simp only [relabelNodeMap, Option.map_eq_some_iff] at hz
    obtain ⟨u, hzu, rfl⟩ := hz
    exact ⟨u, ⟨z, hzu⟩, rfl⟩
  · rintro ⟨u, ⟨z, hzu⟩, rfl⟩
    exact ⟨z, by simp [relabelNodeMap, hzu]⟩

private theorem relabelNodeMap_appearsAround {M : NodeMap} {x : Fin M.F} {ω : List ℕ}
    (f : ℕ → ℕ) (h : M.AppearsAround x ω) :
    (relabelNodeMap M f).AppearsAround x (ω.map f) := by
  obtain ⟨r, hfr, pos, hsm, hlt, hlab⟩ := h
  refine ⟨r, hfr, fun i => pos ⟨i.1, by have := i.2; simp at this; exact this⟩,
    fun i j hij => hsm (Fin.mk_lt_mk.mpr hij),
    fun i => hlt ⟨i.1, by have := i.2; simp at this; exact this⟩, fun i => ?_⟩
  have h1 := hlab ⟨i.1, by have := i.2; simp at this; exact this⟩
  simp only [relabelNodeMap, h1, Option.map_some, List.getElem_map, Fin.getElem_fin]

/-- Helper: if `M.faceLength f = ω.length` and `M.AppearsAround f ω`, then there is a flag `r`
in the same face with `M.faceLength r = ω.length` and `M.lab (M.faceStep^[i.1] r) = some ω[i]`. -/
private theorem exact_face_rep_of_appearsAround {M : NodeMap} (hM : M.IsValid) {f : Fin M.F}
    {ω : List ℕ} (hfl : M.faceLength f = ω.length) (happ : M.AppearsAround f ω) :
    ∃ r : Fin M.F, M.SameFace f r ∧ M.faceLength r = ω.length ∧
      ∀ i : Fin ω.length, M.lab (M.faceStep^[i.1] r) = some ω[i] := by
  obtain ⟨r, hfr, pos, hsm, hlt, hlab⟩ := happ
  have hfl_r : M.faceLength r = ω.length := (hM.1.faceLength_eq_of_sameFace hfr).trans hfl
  have hpos_eq : ∀ i : Fin ω.length, pos i = i.1 := by
    have hge : ∀ (k : ℕ) (hk : k < ω.length), k ≤ pos ⟨k, hk⟩ := by
      intro k; induction k with
      | zero => intro _; omega
      | succ k ihk =>
        intro hk
        have h1 := ihk (by omega)
        have h2 := hsm (show (⟨k, by omega⟩ : Fin ω.length) < ⟨k + 1, hk⟩ from Fin.mk_lt_mk.mpr (by omega))
        omega
    have hle : ∀ (k : ℕ) (hk : k < ω.length), pos ⟨k, hk⟩ ≤ k := by
      intro k hk
      have hback : ∀ d (hd : k + d < ω.length), pos ⟨k, hk⟩ + d ≤ pos ⟨k + d, hd⟩ := by
        intro d; induction d with
        | zero => intro _; simp
        | succ d ihd =>
          intro hd
          have h1 := ihd (by omega)
          have h2 : pos ⟨k + d, by omega⟩ < pos ⟨k + (d + 1), hd⟩ :=
            hsm (Fin.mk_lt_mk.mpr (by omega))
          omega
      have hlast := hback (ω.length - 1 - k) (by omega)
      have hlt_last := hlt ⟨k + (ω.length - 1 - k), by omega⟩
      rw [hfl_r] at hlt_last; omega
    intro i; exact le_antisymm (hle i.1 i.2) (hge i.1 i.2)
  exact ⟨r, hfr, hfl_r, fun i => by have h := hlab i; rwa [hpos_eq i] at h⟩

/-- Helper: construct the sphere `NodeMap` `M5` and pairwise distinct faces for `cap0_hasOrdinaryRendition`. -/
private theorem cap0_map_construct (I : LiftInput) :
    let ordIdxs : List (Fin I.R_J.cells.length) :=
      (List.finRange I.R_J.cells.length).filter (fun i => decide (i.1 ≠ I.R_J.center))
    ∃ (M5 : NodeMap) (fout5 fdummy5 : Fin M5.F)
      (ordFace : Fin ordIdxs.length → Fin M5.F)
      (bgFace : Fin I.Ω.length → Fin M5.F)
      (t1Face : Fin I.C.length → Fin M5.F)
      (t2Face : Fin I.C.length → Fin M5.F),
      M5.IsValid ∧ M5.eulerChar = 2 ∧
      (∀ v, M5.IsNode v ↔ (∃ u, I.R_J.map.IsNode u ∧ I.phi u = v) ∨ v ∈ I.C') ∧
      M5.AppearsAround fout5 I.Ω ∧
      M5.AppearsAround fdummy5 [] ∧
      (∀ i : Fin ordIdxs.length, M5.AppearsAround (ordFace i) (I.R_J.cells[ordIdxs[i]].ports.map I.phi)) ∧
      (∀ t : Fin I.Ω.length, M5.AppearsAround (bgFace t)
        [I.Ω[t], I.Ω[(t.1 + 1) % I.Ω.length]'(Nat.mod_lt _ (by have := I.four_le_Ω_and_C.1; omega))]) ∧
      (∀ r : Fin I.C.length, M5.AppearsAround (t1Face r)
        [I.C'[r.1]'(by rw [I.C'_length]; exact r.2), I.C[r],
         I.C[(r.1 + 1) % I.C.length]'(Nat.mod_lt _ (by have := I.four_le_Ω_and_C.2; omega))]) ∧
      (∀ r : Fin I.C.length, M5.AppearsAround (t2Face r)
        [I.C'[r.1]'(by rw [I.C'_length]; exact r.2),
         I.C[(r.1 + 1) % I.C.length]'(Nat.mod_lt _ (by have := I.four_le_Ω_and_C.2; omega)),
         I.C'[(r.1 + 1) % I.C.length]'(by rw [I.C'_length]; exact Nat.mod_lt _ (by have := I.four_le_Ω_and_C.2; omega))]) ∧
      (let N_tot := ordIdxs.length + I.Ω.length + I.C.length + I.C.length + 1
       let cFace : Fin N_tot → Fin M5.F := fun idx =>
         if h1 : idx.1 < ordIdxs.length then ordFace ⟨idx.1, h1⟩
         else if h2 : idx.1 < ordIdxs.length + I.Ω.length then bgFace ⟨idx.1 - ordIdxs.length, by omega⟩
         else if h3 : idx.1 < ordIdxs.length + I.Ω.length + I.C.length then t1Face ⟨idx.1 - (ordIdxs.length + I.Ω.length), by omega⟩
         else if h4 : idx.1 < ordIdxs.length + I.Ω.length + I.C.length + I.C.length then
           t2Face ⟨idx.1 - (ordIdxs.length + I.Ω.length + I.C.length), by omega⟩
         else fdummy5
       (∀ idx : Fin N_tot, ¬ M5.SameFace (cFace idx) fout5) ∧
       (∀ i j : Fin N_tot, i ≠ j → ¬ M5.SameFace (cFace i) (cFace j))) := by
  classical
  intro ordIdxs
  obtain ⟨hΩ4, hC4⟩ := I.four_le_Ω_and_C
  obtain ⟨ho_lt, ho_app⟩ := I.hRJ_rend.2.2.2.1
  obtain ⟨hC_nd, _, _, hfC_lt, hfC_app⟩ := I.hRJ_rend.2.2.2.2.1 _ I.cH_mem
  have hC_ne_out : ¬ I.R_J.map.SameFace ⟨I.cH.face, hfC_lt⟩ ⟨I.R_J.outer, ho_lt⟩ :=
    I.hRJ_rend.2.2.2.2.2.1 _ I.cH_mem hfC_lt ho_lt
  let M0 := relabelNodeMap I.R_J.map I.phi
  have hM0v : M0.IsValid := relabelNodeMap_isValid I.hRJ_rend.1 fun u v hu hv h =>
    I.phi_injOn (I.hRJ_rend.2.2.1 u hu) (I.hRJ_rend.2.2.1 v hv) h
  have hM0χ : M0.eulerChar = 2 := I.hRJ_rend.2.1
  have hmap_id : ∀ (l : List ℕ), (∀ v ∈ l, I.phi v = v) → l.map I.phi = l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, hl a (by simp), ih (fun v hv => hl v (by simp [hv]))]
  have hM0_out : M0.AppearsAround ⟨I.R_J.outer, ho_lt⟩ I.Ω := by
    have h := relabelNodeMap_appearsAround I.phi ho_app
    rw [hmap_id I.Ω (fun v hv => I.phi_of_mem_Ω hv)] at h
    exact h
  have hM0_C : M0.AppearsAround ⟨I.cH.face, hfC_lt⟩ I.C := by
    have h : M0.AppearsAround ⟨I.cH.face, hfC_lt⟩ (I.C.map I.phi) :=
      relabelNodeMap_appearsAround I.phi hfC_app
    rw [hmap_id I.C (fun v hv => I.phi_of_mem_cH ((I.hRJ_rend.2.2.2.2.1 _ I.cH_mem).2.1 v hv))] at h
    exact h
  obtain ⟨M1, emb1, fout1_raw, hM1v, hM1χ, hM1N, _, _, _, _, _, hunt1, hfl1_raw, happ1_raw, _, _, hnot1⟩ :=
    M0.addRimCycle hM0v hΩ4 I.hSJ.2.1 hM0_out
  obtain ⟨fout1, hfout1_sf, hfl1, hlab1⟩ := exact_face_rep_of_appearsAround hM1v hfl1_raw happ1_raw
  obtain ⟨M2, emb2, fout2, bgΩ, hM2v, hM2χ, hM2N, _, _, _, _, _, _, happ2, _, _, hbgΩ, hbgΩ_dist, hunt2⟩ :=
    M1.addRimBigons hM1v (by omega : 3 ≤ I.Ω.length) I.hSJ.2.1 hfl1 hlab1
  let fC1 : Fin M1.F := emb1 ⟨I.cH.face, hfC_lt⟩
  have hnot_fC1 : ¬ M1.SameFace fout1 fC1 := fun h => hnot1 ⟨I.cH.face, hfC_lt⟩ (fun hs => hC_ne_out hs.symm) (hfout1_sf.trans h)
  have hfC1_app : M1.AppearsAround fC1 I.C := (hunt1 ⟨I.cH.face, hfC_lt⟩ (fun hs => hC_ne_out hs.symm)).2.2.2 I.C hM0_C
  let fC2 : Fin M2.F := emb2 fC1
  have hfC2_app : M2.AppearsAround fC2 I.C := (hunt2 fC1 hnot_fC1).2.2.2.2.2 I.C hfC1_app
  obtain ⟨M3, emb3, fC3_raw, hM3v, hM3χ, hM3N, _, _, _, _, _, hunt3, hfl3_raw, happ3_raw, _, _, hnot3⟩ :=
    M2.addRimCycle hM2v hC4 hC_nd hfC2_app
  obtain ⟨fC3, hfC3_sf, hfl3, hlab3⟩ := exact_face_rep_of_appearsAround hM3v hfl3_raw happ3_raw
  have hC'_fresh3 : ∀ v ∈ I.C', ¬ M3.IsNode v := fun v hv hN => by
    have h0 : M0.IsNode v := (hM1N v).mp ((hM2N v).mp ((hM3N v).mp hN))
    obtain ⟨u, huN, rfl⟩ := (relabelNodeMap_isNode_iff I.R_J.map I.phi v).mp h0
    exact I.phi_not_mem_C' (I.hRJ_rend.2.2.1 u huN) hv
  obtain ⟨M4, emb4, tri1, tri2, hM4v, hM4χ, hM4N, htri1, htri2, htri1_dist, htri2_dist, htri12_dist, hunt4⟩ :=
    M3.addCapInFace hM3v hC4 hC_nd I.C'_length I.C'_nodup hC'_fresh3 hfl3 hlab3
  let fout4 : Fin M4.F := emb4 (emb3 fout2)
  let M5 : NodeMap := M4.addLoop fout4
  have hM5v : M5.IsValid := M4.addLoop_isValid hM4v fout4
  have hM5χ : M5.eulerChar = 2 := (M4.addLoop_eulerChar hM4v fout4).trans (hM4χ.trans (hM3χ.trans (hM2χ.trans (hM1χ.trans hM0χ))))
  have hM5N : ∀ v, M5.IsNode v ↔ (∃ u, I.R_J.map.IsNode u ∧ I.phi u = v) ∨ v ∈ I.C' := fun v => by
    rw [M4.addLoop_isNode_iff fout4 v, hM4N v, hM3N v, hM2N v, hM1N v, relabelNodeMap_isNode_iff]
  let embAll : Fin I.R_J.map.F ↪ Fin M5.F :=
    emb1.trans (emb2.trans (emb3.trans (emb4.trans ⟨M4.oldFlag, M4.oldFlag_injective⟩)))
  let fout5 : Fin M5.F := M4.oldFlag fout4
  let fdummy5 : Fin M5.F := M4.newFlag2
  have hfout2_ne_fC2 : ¬ M2.SameFace fC2 fout2 := fun h => (hunt2 fC1 hnot_fC1).1 h.symm
  have hfout3_ne_fC3 : ¬ M3.SameFace fC3 (emb3 fout2) := fun h => hnot3 fout2 hfout2_ne_fC2 (hfC3_sf.trans h)
  have hfout4_app : M4.AppearsAround fout4 I.Ω :=
    (hunt4 (emb3 fout2) hfout3_ne_fC3).2.2.2 I.Ω ((hunt3 fout2 hfout2_ne_fC2).2.2.2 I.Ω happ2)
  have hfout5_app : M5.AppearsAround fout5 I.Ω := M4.addLoop_appearsAround_all hM4v fout4 fout4 hfout4_app
  have hord_nd : ordIdxs.Nodup := (List.nodup_finRange _).filter _
  have hord_mem : ∀ i : Fin I.R_J.cells.length, i ∈ ordIdxs ↔ i.1 ≠ I.R_J.center := fun i => by
    simp [ordIdxs]
  have hord_face : ∀ i : Fin ordIdxs.length, I.R_J.cells[ordIdxs[i]].face < I.R_J.map.F := fun i =>
    (I.hRJ_rend.2.2.2.2.1 _ (List.getElem_mem _)).2.2.2.1
  let ordFace : Fin ordIdxs.length → Fin M5.F := fun i => embAll ⟨I.R_J.cells[ordIdxs[i]].face, hord_face i⟩
  let bgFace : Fin I.Ω.length → Fin M5.F := fun t => M4.oldFlag (emb4 (emb3 (bgΩ t)))
  let t1Face : Fin I.C.length → Fin M5.F := fun r => M4.oldFlag (tri1 r)
  let t2Face : Fin I.C.length → Fin M5.F := fun r => M4.oldFlag (tri2 r)
  have hord_track : ∀ i : Fin ordIdxs.length,
      let f0 : Fin M0.F := ⟨I.R_J.cells[ordIdxs[i]].face, hord_face i⟩
      ¬ M0.SameFace ⟨I.R_J.outer, ho_lt⟩ f0 ∧
      ¬ M1.SameFace fout1 (emb1 f0) ∧
      ¬ M2.SameFace fC2 (emb2 (emb1 f0)) ∧
      ¬ M3.SameFace fC3 (emb3 (emb2 (emb1 f0))) ∧
      M5.AppearsAround (ordFace i) (I.R_J.cells[ordIdxs[i]].ports.map I.phi) := by
    intro i f0
    have hcmem : I.R_J.cells[ordIdxs[i]] ∈ I.R_J.cells := List.getElem_mem _
    have hne_c : ordIdxs[i] ≠ ⟨I.R_J.center, I.hRJ_cyl.1⟩ := fun h =>
      ((hord_mem _).mp (List.getElem_mem i.2)) (congrArg Fin.val h)
    have hnot_o0 : ¬ M0.SameFace ⟨I.R_J.outer, ho_lt⟩ f0 := fun h =>
      I.hRJ_rend.2.2.2.2.2.1 _ hcmem (hord_face i) ho_lt h.symm
    have hnot_C0 : ¬ M0.SameFace ⟨I.cH.face, hfC_lt⟩ f0 :=
      I.hRJ_rend.2.2.2.2.2.2.1 ⟨I.R_J.center, I.hRJ_cyl.1⟩ ordIdxs[i] hne_c.symm hfC_lt (hord_face i)
    have hnot_1 : ¬ M1.SameFace fout1 (emb1 f0) := fun h => hnot1 f0 hnot_o0 (hfout1_sf.trans h)
    have hnot_C1 : ¬ M1.SameFace fC1 (emb1 f0) := by
      rw [(hunt1 ⟨I.cH.face, hfC_lt⟩ (fun hs => hC_ne_out hs.symm)).2.2.1 f0]; exact hnot_C0
    have hnot_C2 : ¬ M2.SameFace fC2 (emb2 (emb1 f0)) := by
      rw [(hunt2 fC1 hnot_fC1).2.2.1 (emb1 f0)]; exact hnot_C1
    have hnot_C3 : ¬ M3.SameFace fC3 (emb3 (emb2 (emb1 f0))) := fun h =>
      hnot3 (emb2 (emb1 f0)) hnot_C2 (hfC3_sf.trans h)
    have happ0 : M0.AppearsAround f0 (I.R_J.cells[ordIdxs[i]].ports.map I.phi) :=
      relabelNodeMap_appearsAround I.phi (I.hRJ_rend.2.2.2.2.1 _ hcmem).2.2.2.2
    have happ1 := (hunt1 f0 hnot_o0).2.2.2 _ happ0
    have happ2' := (hunt2 (emb1 f0) hnot_1).2.2.2.2.2 _ happ1
    have happ3 := (hunt3 (emb2 (emb1 f0)) hnot_C2).2.2.2 _ happ2'
    have happ4 := (hunt4 (emb3 (emb2 (emb1 f0))) hnot_C3).2.2.2 _ happ3
    exact ⟨hnot_o0, hnot_1, hnot_C2, hnot_C3, M4.addLoop_appearsAround_all hM4v fout4 _ happ4⟩
  have hbg_ne_fC2 : ∀ t : Fin I.Ω.length, ¬ M2.SameFace fC2 (bgΩ t) := fun t h =>
    (hunt2 fC1 hnot_fC1).2.1 t h.symm
  have hbg_ne_fC3 : ∀ t : Fin I.Ω.length, ¬ M3.SameFace fC3 (emb3 (bgΩ t)) := fun t h =>
    hnot3 (bgΩ t) (hbg_ne_fC2 t) (hfC3_sf.trans h)
  refine ⟨M5, fout5, fdummy5, ordFace, bgFace, t1Face, t2Face, hM5v, hM5χ, hM5N,
    hfout5_app, M4.addLoop_monogon_appearsAround_nil fout4,
    fun i => (hord_track i).2.2.2.2,
    fun t => M4.addLoop_appearsAround_all hM4v fout4 _
      ((hunt4 (emb3 (bgΩ t)) (hbg_ne_fC3 t)).2.2.2 _ ((hunt3 (bgΩ t) (hbg_ne_fC2 t)).2.2.2 _ (hbgΩ t).1)),
    fun r => M4.addLoop_appearsAround_all hM4v fout4 _ (htri1 r),
    fun r => M4.addLoop_appearsAround_all hM4v fout4 _ (htri2 r), ?_⟩
  let N_ord := ordIdxs.length; let N_bg := I.Ω.length; let N_c := I.C.length
  let N_tot := N_ord + N_bg + N_c + N_c + 1
  let cFace : Fin N_tot → Fin M5.F := fun idx =>
    if h1 : idx.1 < N_ord then ordFace ⟨idx.1, h1⟩
    else if h2 : idx.1 < N_ord + N_bg then bgFace ⟨idx.1 - N_ord, by omega⟩
    else if h3 : idx.1 < N_ord + N_bg + N_c then t1Face ⟨idx.1 - (N_ord + N_bg), by omega⟩
    else if h4 : idx.1 < N_ord + N_bg + N_c + N_c then t2Face ⟨idx.1 - (N_ord + N_bg + N_c), by omega⟩
    else fdummy5
  constructor
  · intro idx
    dsimp only [cFace, fout5]
    split_ifs with h1 h2 h3 h4
    · dsimp only [ordFace, embAll, Function.Embedding.trans_apply]
      change ¬ M5.SameFace (M4.oldFlag _) (M4.oldFlag fout4)
      rw [Map.sameFace_addLoop_old_iff hM4v.1 fout4]
      intro h
      have ht := hord_track ⟨idx.1, h1⟩
      have h1' := ((hunt4 _ ht.2.2.2.1).2.2.1 (emb3 fout2)).mp h
      have h2' := ((hunt3 _ ht.2.2.1).2.2.1 fout2).mp h1'
      exact (hunt2 _ ht.2.1).1 h2'.symm
    · dsimp only [bgFace]
      rw [Map.sameFace_addLoop_old_iff hM4v.1 fout4]
      rw [(hunt4 _ (hbg_ne_fC3 _)).2.2.1, (hunt3 _ (hbg_ne_fC2 _)).2.2.1]
      exact fun h => (hbgΩ _).2 h.symm
    · dsimp only [t1Face]
      rw [Map.sameFace_addLoop_old_iff hM4v.1 fout4]
      exact (hunt4 _ hfout3_ne_fC3).1 _
    · dsimp only [t2Face]
      rw [Map.sameFace_addLoop_old_iff hM4v.1 fout4]
      exact (hunt4 _ hfout3_ne_fC3).2.1 _
    · exact Map.addLoop_not_sameFace_new2_old hM4v.1 fout4 fout4
  · intro i j hij
    have hnot_old_dummy : ∀ x : Fin M4.F, ¬ M5.SameFace (M4.oldFlag x) fdummy5 := fun x h =>
      Map.addLoop_not_sameFace_new2_old hM4v.1 fout4 x h.symm
    have hband_ord_bg : ∀ (fi : Fin N_ord) (t : Fin N_bg),
        ¬ M5.SameFace (ordFace fi) (bgFace t) := fun fi t => by
      dsimp only [ordFace, bgFace, embAll, Function.Embedding.trans_apply]
      change ¬ M5.SameFace (M4.oldFlag _) (M4.oldFlag _)
      rw [Map.sameFace_addLoop_old_iff hM4v.1 fout4]
      intro h
      have ht := hord_track fi
      have h1' := ((hunt4 _ ht.2.2.2.1).2.2.1 (emb3 (bgΩ t))).mp h
      have h2' := ((hunt3 _ ht.2.2.1).2.2.1 (bgΩ t)).mp h1'
      exact (hunt2 _ ht.2.1).2.1 t h2'.symm
    have hband_ord_t1 : ∀ (fi : Fin N_ord) (r : Fin N_c),
        ¬ M5.SameFace (ordFace fi) (t1Face r) := fun fi r => by
      dsimp only [ordFace, t1Face, embAll, Function.Embedding.trans_apply]
      change ¬ M5.SameFace (M4.oldFlag _) (M4.oldFlag _)
      rw [Map.sameFace_addLoop_old_iff hM4v.1 fout4]
      exact fun h => (hunt4 _ (hord_track fi).2.2.2.1).1 r h.symm
    have hband_ord_t2 : ∀ (fi : Fin N_ord) (r : Fin N_c),
        ¬ M5.SameFace (ordFace fi) (t2Face r) := fun fi r => by
      dsimp only [ordFace, t2Face, embAll, Function.Embedding.trans_apply]
      change ¬ M5.SameFace (M4.oldFlag _) (M4.oldFlag _)
      rw [Map.sameFace_addLoop_old_iff hM4v.1 fout4]
      exact fun h => (hunt4 _ (hord_track fi).2.2.2.1).2.1 r h.symm
    have hband_bg_t1 : ∀ (t : Fin N_bg) (r : Fin N_c),
        ¬ M5.SameFace (bgFace t) (t1Face r) := fun t r => by
      dsimp only [bgFace, t1Face]
      rw [Map.sameFace_addLoop_old_iff hM4v.1 fout4]
      exact fun h => (hunt4 _ (hbg_ne_fC3 t)).1 r h.symm
    have hband_bg_t2 : ∀ (t : Fin N_bg) (r : Fin N_c),
        ¬ M5.SameFace (bgFace t) (t2Face r) := fun t r => by
      dsimp only [bgFace, t2Face]
      rw [Map.sameFace_addLoop_old_iff hM4v.1 fout4]
      exact fun h => (hunt4 _ (hbg_ne_fC3 t)).2.1 r h.symm
    have hband_t1_t2 : ∀ (r1 r2 : Fin N_c), ¬ M5.SameFace (t1Face r1) (t2Face r2) := fun r1 r2 => by
      dsimp only [t1Face, t2Face]
      rw [Map.sameFace_addLoop_old_iff hM4v.1 fout4]
      exact htri12_dist r1 r2
    dsimp only [cFace, N_ord, N_bg, N_c]
    by_cases hi1 : i.1 < ordIdxs.length
    · simp only [hi1, ↓reduceDIte]
      by_cases hj1 : j.1 < ordIdxs.length
      · simp only [hj1, ↓reduceDIte]
        dsimp only [ordFace, embAll, Function.Embedding.trans_apply]
        change ¬ M5.SameFace (M4.oldFlag _) (M4.oldFlag _)
        rw [Map.sameFace_addLoop_old_iff hM4v.1 fout4]
        intro h
        have ht := hord_track ⟨i.1, hi1⟩
        have h1' := ((hunt4 _ ht.2.2.2.1).2.2.1 _).mp h
        have h2' := ((hunt3 _ ht.2.2.1).2.2.1 _).mp h1'
        have h3' := ((hunt2 _ ht.2.1).2.2.1 _).mp h2'
        have h4' := ((hunt1 _ ht.1).2.2.1 _).mp h3'
        have hne_ord : ordIdxs[i.1]'hi1 ≠ ordIdxs[j.1]'hj1 := fun h =>
          hij (Fin.ext ((List.Nodup.getElem_inj_iff hord_nd).mp h))
        exact I.hRJ_rend.2.2.2.2.2.2.1 _ _ hne_ord (hord_face ⟨i.1, hi1⟩) (hord_face ⟨j.1, hj1⟩) h4'
      · simp only [hj1, ↓reduceDIte]
        split_ifs
        · exact hband_ord_bg ⟨i.1, hi1⟩ _
        · exact hband_ord_t1 ⟨i.1, hi1⟩ _
        · exact hband_ord_t2 ⟨i.1, hi1⟩ _
        · exact hnot_old_dummy _
    · simp only [hi1, ↓reduceDIte]
      by_cases hi2 : i.1 < ordIdxs.length + I.Ω.length
      · simp only [hi2, ↓reduceDIte]
        by_cases hj1 : j.1 < ordIdxs.length
        · simp only [hj1, ↓reduceDIte]; exact fun h => hband_ord_bg ⟨j.1, hj1⟩ _ h.symm
        · simp only [hj1, ↓reduceDIte]
          by_cases hj2 : j.1 < ordIdxs.length + I.Ω.length
          · simp only [hj2, ↓reduceDIte]
            dsimp only [bgFace]; rw [Map.sameFace_addLoop_old_iff hM4v.1 fout4]
            intro h
            have h1' := ((hunt4 _ (hbg_ne_fC3 _)).2.2.1 _).mp h
            have h2' := ((hunt3 _ (hbg_ne_fC2 _)).2.2.1 _).mp h1'
            exact hbgΩ_dist _ _ (fun h => hij (Fin.ext (by have := Fin.mk.inj h; omega))) h2'
          · simp only [hj2, ↓reduceDIte]
            split_ifs
            · exact hband_bg_t1 _ _
            · exact hband_bg_t2 _ _
            · exact hnot_old_dummy _
      · simp only [hi2, ↓reduceDIte]
        by_cases hi3 : i.1 < ordIdxs.length + I.Ω.length + I.C.length
        · simp only [hi3, ↓reduceDIte]
          by_cases hj1 : j.1 < ordIdxs.length
          · simp only [hj1, ↓reduceDIte]; exact fun h => hband_ord_t1 ⟨j.1, hj1⟩ _ h.symm
          · simp only [hj1, ↓reduceDIte]
            by_cases hj2 : j.1 < ordIdxs.length + I.Ω.length
            · simp only [hj2, ↓reduceDIte]; exact fun h => hband_bg_t1 _ _ h.symm
            · simp only [hj2, ↓reduceDIte]
              by_cases hj3 : j.1 < ordIdxs.length + I.Ω.length + I.C.length
              · simp only [hj3, ↓reduceDIte]
                dsimp only [t1Face]; rw [Map.sameFace_addLoop_old_iff hM4v.1 fout4]
                exact htri1_dist _ _ (fun h => hij (Fin.ext (by have := Fin.mk.inj h; omega)))
              · simp only [hj3, ↓reduceDIte]
                split_ifs
                · exact hband_t1_t2 _ _
                · exact hnot_old_dummy _
        · simp only [hi3, ↓reduceDIte]
          by_cases hi4 : i.1 < ordIdxs.length + I.Ω.length + I.C.length + I.C.length
          · simp only [hi4, ↓reduceDIte]
            by_cases hj1 : j.1 < ordIdxs.length
            · simp only [hj1, ↓reduceDIte]; exact fun h => hband_ord_t2 ⟨j.1, hj1⟩ _ h.symm
            · simp only [hj1, ↓reduceDIte]
              by_cases hj2 : j.1 < ordIdxs.length + I.Ω.length
              · simp only [hj2, ↓reduceDIte]; exact fun h => hband_bg_t2 _ _ h.symm
              · simp only [hj2, ↓reduceDIte]
                by_cases hj3 : j.1 < ordIdxs.length + I.Ω.length + I.C.length
                · simp only [hj3, ↓reduceDIte]; exact fun h => hband_t1_t2 _ _ h.symm
                · simp only [hj3, ↓reduceDIte]
                  by_cases hj4 : j.1 < ordIdxs.length + I.Ω.length + I.C.length + I.C.length
                  · simp only [hj4, ↓reduceDIte]
                    dsimp only [t2Face]; rw [Map.sameFace_addLoop_old_iff hM4v.1 fout4]
                    exact htri2_dist _ _ (fun h => hij (Fin.ext (by have := Fin.mk.inj h; omega)))
                  · simp only [hj4, ↓reduceDIte]; exact hnot_old_dummy _
          · simp only [hi4, ↓reduceDIte]
            split_ifs
            · exact Map.addLoop_not_sameFace_new2_old hM4v.1 fout4 _
            · exact Map.addLoop_not_sameFace_new2_old hM4v.1 fout4 _
            · exact Map.addLoop_not_sameFace_new2_old hM4v.1 fout4 _
            · exact Map.addLoop_not_sameFace_new2_old hM4v.1 fout4 _
            · exact absurd (Fin.ext (by omega)) hij

/-- Helper: assign every edge of `G_cap0` to a cell band whose vertex list contains both ends. -/
private theorem cap0_edge_owner (I : LiftInput) (dummyVerts : List ℕ) :
    let ordIdxs : List (Fin I.R_J.cells.length) :=
      (List.finRange I.R_J.cells.length).filter (fun i => decide (i.1 ≠ I.R_J.center))
    let N_ord := ordIdxs.length
    let N_bg := I.Ω.length
    let N_c := I.C.length
    let N_tot := N_ord + N_bg + N_c + N_c + 1
    let cVerts : Fin N_tot → List ℕ := fun idx =>
      if h1 : idx.1 < N_ord then I.R_J.cells[ordIdxs[idx.1]'h1].verts.map I.phi
      else if h2 : idx.1 < N_ord + N_bg then
        [I.Ω[idx.1 - N_ord]'(by omega),
         I.Ω[(idx.1 - N_ord + 1) % I.Ω.length]'(Nat.mod_lt _ (by have := I.four_le_Ω_and_C.1; omega))]
      else if h3 : idx.1 < N_ord + N_bg + N_c then
        let r := idx.1 - (N_ord + N_bg)
        [I.C'[r]'(by rw [I.C'_length]; omega), I.C[r]'(by omega),
         I.C[(r + 1) % I.C.length]'(Nat.mod_lt _ (by have := I.four_le_Ω_and_C.2; omega))]
      else if h4 : idx.1 < N_ord + N_bg + N_c + N_c then
        let r := idx.1 - (N_ord + N_bg + N_c)
        [I.C'[r]'(by rw [I.C'_length]; omega),
         I.C[(r + 1) % I.C.length]'(Nat.mod_lt _ (by have := I.four_le_Ω_and_C.2; omega)),
         I.C'[(r + 1) % I.C.length]'(by rw [I.C'_length]; exact Nat.mod_lt _ (by have := I.four_le_Ω_and_C.2; omega))]
      else dummyVerts
    ∀ e : Fin I.G_cap0.m, ∃ idx : Fin N_tot,
      (I.G_cap0.edge e).1 ∈ cVerts idx ∧ (I.G_cap0.edge e).2 ∈ cVerts idx := by
  classical
  intro ordIdxs N_ord N_bg N_c N_tot cVerts e
  have hΩ4 := I.four_le_Ω_and_C.1
  have hC4 := I.four_le_Ω_and_C.2
  have hord_mem : ∀ i : Fin I.R_J.cells.length, i ∈ ordIdxs ↔ i.1 ≠ I.R_J.center := fun i => by
    simp [ordIdxs]
  have findOrdCell : ∀ (eJ : Fin I.J.m), eJ.1 ∉ I.cH.edges →
      ∃ i : Fin N_ord,
        I.phi (I.J.edge eJ).1 ∈ I.R_J.cells[ordIdxs[i]].verts.map I.phi ∧
        I.phi (I.J.edge eJ).2 ∈ I.R_J.cells[ordIdxs[i]].verts.map I.phi := by
    intro eJ he
    obtain ⟨idxJ, hidxJ_e, _⟩ := I.hRJ_rend.2.2.2.2.2.2.2.2.1 eJ.1 eJ.2
    have hne_c : idxJ.1 ≠ I.R_J.center := fun h => by
      have hEq : idxJ = ⟨I.R_J.center, I.hRJ_cyl.1⟩ := Fin.ext h
      subst hEq; exact he hidxJ_e
    obtain ⟨pos, hpos, hget⟩ := List.mem_iff_getElem.mp ((hord_mem idxJ).mpr hne_c)
    obtain ⟨_, hu, hv⟩ := I.hRJ_rend.2.2.2.2.2.2.2.1 _ (List.getElem_mem idxJ.2) _ hidxJ_e
    refine ⟨⟨pos, hpos⟩, ?_, ?_⟩
    · simp only [List.mem_map, Fin.getElem_fin, hget]; exact ⟨_, hu, rfl⟩
    · simp only [List.mem_map, Fin.getElem_fin, hget]; exact ⟨_, hv, rfl⟩
  have hmem0 : I.G_cap0.edge e ∈ I.G_cap0.edges := List.getElem_mem e.2
  generalize I.G_cap0.edge e = ev at hmem0 ⊢
  have hmem : ev ∈ I.C_cap_graph.edges ++ (List.finRange I.kExt).flatMap (fun i =>
      (I.PJext i).graph.edges.map fun p =>
        (assembleEmb I.C_cap_graph I.portsExt I.PJext i p.1,
         assembleEmb I.C_cap_graph I.portsExt I.PJext i p.2)) := hmem0
  rw [List.mem_append] at hmem
  rcases hmem with hC | hP
  · simp only [C_cap_graph, List.mem_append] at hC
    rcases hC with ((((h | h) | h) | h) | h) | h
    · simp only [capKeepEdges, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at h
      obtain ⟨eJ, hk, heq⟩ := h
      obtain ⟨hnotC, hnoext⟩ := (I.keepCapEdge_eq_true_iff eJ).mp hk
      obtain ⟨h1, h2⟩ := I.phi_eq_of_keepMEdge ((I.keepMEdge_eq_true_iff eJ).mpr hnoext)
      obtain ⟨i, hi1, hi2⟩ := findOrdCell eJ hnotC
      rw [h1] at hi1; rw [h2] at hi2
      refine ⟨⟨i.1, by omega⟩, ?_, ?_⟩
      · simp only [cVerts, i.2, ↓reduceDIte]; rw [← heq]; exact hi1
      · simp only [cVerts, i.2, ↓reduceDIte]; rw [← heq]; exact hi2
    · simp only [ΩRimEdges, List.mem_map, List.mem_finRange, true_and] at h
      obtain ⟨t, heq⟩ := h
      refine ⟨⟨N_ord + t.1, by omega⟩, ?_, ?_⟩
      · rw [← heq]; dsimp only [cVerts]
        simp only [show ¬ N_ord + t.1 < N_ord by omega, show N_ord + t.1 < N_ord + N_bg by omega,
          ↓reduceDIte, Nat.add_sub_cancel_left, Fin.getElem_fin, List.mem_cons, true_or]
      · rw [← heq]; dsimp only [cVerts]
        simp only [show ¬ N_ord + t.1 < N_ord by omega, show N_ord + t.1 < N_ord + N_bg by omega,
          ↓reduceDIte, Nat.add_sub_cancel_left, List.mem_cons, List.not_mem_nil, or_false, or_true]
    · simp only [CRimEdges, List.mem_map, List.mem_finRange, true_and] at h
      obtain ⟨r, heq⟩ := h
      refine ⟨⟨N_ord + N_bg + r.1, by omega⟩, ?_, ?_⟩
      · rw [← heq]; dsimp only [cVerts]
        simp only [show ¬ N_ord + N_bg + r.1 < N_ord by omega,
          show ¬ N_ord + N_bg + r.1 < N_ord + N_bg by omega,
          show N_ord + N_bg + r.1 < N_ord + N_bg + N_c by omega,
          ↓reduceDIte, Nat.add_sub_cancel_left, Fin.getElem_fin, List.mem_cons, true_or, or_true]
      · rw [← heq]; dsimp only [cVerts]
        simp only [show ¬ N_ord + N_bg + r.1 < N_ord by omega,
          show ¬ N_ord + N_bg + r.1 < N_ord + N_bg by omega,
          show N_ord + N_bg + r.1 < N_ord + N_bg + N_c by omega,
          ↓reduceDIte, Nat.add_sub_cancel_left]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · simp only [C'RimEdges, List.mem_map, List.mem_finRange, true_and] at h
      obtain ⟨r, heq⟩ := h
      have hr0 := I.C'_get r
      have hr1 := I.C'_get ⟨(r.1 + 1) % I.C.length, Nat.mod_lt _ (by omega)⟩
      refine ⟨⟨N_ord + N_bg + N_c + r.1, by omega⟩, ?_, ?_⟩
      · rw [← heq]; dsimp only [cVerts]
        simp only [show ¬ N_ord + N_bg + N_c + r.1 < N_ord by omega,
          show ¬ N_ord + N_bg + N_c + r.1 < N_ord + N_bg by omega,
          show ¬ N_ord + N_bg + N_c + r.1 < N_ord + N_bg + N_c by omega,
          show N_ord + N_bg + N_c + r.1 < N_ord + N_bg + N_c + N_c by omega,
          ↓reduceDIte, Nat.add_sub_cancel_left, hr0, List.mem_cons, true_or]
      · rw [← heq]; dsimp only [cVerts]
        simp only [show ¬ N_ord + N_bg + N_c + r.1 < N_ord by omega,
          show ¬ N_ord + N_bg + N_c + r.1 < N_ord + N_bg by omega,
          show ¬ N_ord + N_bg + N_c + r.1 < N_ord + N_bg + N_c by omega,
          show N_ord + N_bg + N_c + r.1 < N_ord + N_bg + N_c + N_c by omega,
          ↓reduceDIte, Nat.add_sub_cancel_left, hr1]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · simp only [spoke1Edges, List.mem_map, List.mem_finRange, true_and] at h
      obtain ⟨r, heq⟩ := h
      have hr0 := I.C'_get r
      refine ⟨⟨N_ord + N_bg + r.1, by omega⟩, ?_, ?_⟩
      · rw [← heq]; dsimp only [cVerts]
        simp only [show ¬ N_ord + N_bg + r.1 < N_ord by omega,
          show ¬ N_ord + N_bg + r.1 < N_ord + N_bg by omega,
          show N_ord + N_bg + r.1 < N_ord + N_bg + N_c by omega,
          ↓reduceDIte, Nat.add_sub_cancel_left, hr0, List.mem_cons, true_or]
      · rw [← heq]; dsimp only [cVerts]
        simp only [show ¬ N_ord + N_bg + r.1 < N_ord by omega,
          show ¬ N_ord + N_bg + r.1 < N_ord + N_bg by omega,
          show N_ord + N_bg + r.1 < N_ord + N_bg + N_c by omega,
          ↓reduceDIte, Nat.add_sub_cancel_left, Fin.getElem_fin, List.mem_cons, true_or, or_true]
    · simp only [spoke2Edges, List.mem_map, List.mem_finRange, true_and] at h
      obtain ⟨r, heq⟩ := h
      have hr0 := I.C'_get r
      refine ⟨⟨N_ord + N_bg + r.1, by omega⟩, ?_, ?_⟩
      · rw [← heq]; dsimp only [cVerts]
        simp only [show ¬ N_ord + N_bg + r.1 < N_ord by omega,
          show ¬ N_ord + N_bg + r.1 < N_ord + N_bg by omega,
          show N_ord + N_bg + r.1 < N_ord + N_bg + N_c by omega,
          ↓reduceDIte, Nat.add_sub_cancel_left, hr0, List.mem_cons, true_or]
      · rw [← heq]; dsimp only [cVerts]
        simp only [show ¬ N_ord + N_bg + r.1 < N_ord by omega,
          show ¬ N_ord + N_bg + r.1 < N_ord + N_bg by omega,
          show N_ord + N_bg + r.1 < N_ord + N_bg + N_c by omega,
          ↓reduceDIte, Nat.add_sub_cancel_left]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hP
    obtain ⟨j, e', he', heq⟩ := hP
    obtain ⟨fidx, hfidx, rfl⟩ := List.mem_iff_getElem.mp he'
    let f : Fin (I.PJext j).graph.m := ⟨fidx, hfidx⟩
    let eJ := I.A_J.pieceEdge I.extList[j] f
    have hext : I.IsExteriorPiece I.extList[j] := (I.mem_extList_iff _).mp (List.getElem_mem j.2)
    have hfv := (I.PJext j).valid _ (List.getElem_mem f.2)
    have hpeq := I.A_J.pieceEdge_eq I.extList[j] f
    obtain ⟨i, hi1, hi2⟩ := findOrdCell eJ (hext.1 f)
    have hp1 : I.phi (I.A_J.emb I.extList[j] ((I.P_J I.extList[j]).graph.edge f).1) =
        assembleEmb I.C_cap_graph I.portsExt I.PJext j ((I.PJext j).graph.edges[fidx]'hfidx).1 :=
      I.phi_of_ext_emb j hfv.1
    have hp2 : I.phi (I.A_J.emb I.extList[j] ((I.P_J I.extList[j]).graph.edge f).2) =
        assembleEmb I.C_cap_graph I.portsExt I.PJext j ((I.PJext j).graph.edges[fidx]'hfidx).2 :=
      I.phi_of_ext_emb j hfv.2
    rw [hpeq] at hi1 hi2
    dsimp only at hi1 hi2
    rw [hp1] at hi1; rw [hp2] at hi2
    refine ⟨⟨i.1, by omega⟩, ?_, ?_⟩
    · simp only [cVerts, i.2, ↓reduceDIte]; rw [← heq]; exact hi1
    · simp only [cVerts, i.2, ↓reduceDIte]; rw [← heq]; exact hi2

/-- **Lemma 8.7:** The capped society `(G_cap0, Ω)` BEFORE exchanging exterior
pieces admits an vortex-free disk rendition. -/
theorem cap0_hasOrdinaryRendition (I : LiftInput) :
    (Society.mk I.G_cap0 I.Ω).HasOrdinaryRendition := by
  classical
  obtain ⟨hΩ4, hC4⟩ := I.four_le_Ω_and_C
  obtain ⟨hC_nd, _, _, _, hfC_app⟩ := I.hRJ_rend.2.2.2.2.1 _ I.cH_mem
  let ordIdxs : List (Fin I.R_J.cells.length) :=
    (List.finRange I.R_J.cells.length).filter (fun i => decide (i.1 ≠ I.R_J.center))
  have hord_nd : ordIdxs.Nodup := (List.nodup_finRange _).filter _
  have hord_mem : ∀ i : Fin I.R_J.cells.length, i ∈ ordIdxs ↔ i.1 ≠ I.R_J.center := fun i => by
    simp [ordIdxs]
  obtain ⟨M5, fout5, fdummy5, ordFace, bgFace, t1Face, t2Face, hM5v, hM5χ, hM5N,
    hfout5_app, hdummy_app, hord_app, hbg_app, ht1_app, ht2_app, hface_ne_out, hface_dist⟩ :=
    cap0_map_construct I
  let N_ord := ordIdxs.length
  let N_bg := I.Ω.length
  let N_c := I.C.length
  let N_tot := N_ord + N_bg + N_c + N_c + 1
  let ordVerts : Fin N_ord → List ℕ := fun i => I.R_J.cells[ordIdxs[i]].verts.map I.phi
  let dummyVerts : List ℕ :=
    (List.range I.G_cap0.n).filter fun v =>
      decide (¬ M5.IsNode v ∧ ∀ i : Fin N_ord, v ∉ ordVerts i)
  let cPorts : Fin N_tot → List ℕ := fun idx =>
    if h1 : idx.1 < N_ord then I.R_J.cells[ordIdxs[idx.1]'h1].ports.map I.phi
    else if h2 : idx.1 < N_ord + N_bg then
      [I.Ω[idx.1 - N_ord]'(by omega),
       I.Ω[(idx.1 - N_ord + 1) % I.Ω.length]'(Nat.mod_lt _ (by omega))]
    else if h3 : idx.1 < N_ord + N_bg + N_c then
      let r := idx.1 - (N_ord + N_bg)
      [I.C'[r]'(by rw [I.C'_length]; omega), I.C[r]'(by omega),
       I.C[(r + 1) % I.C.length]'(Nat.mod_lt _ (by omega))]
    else if h4 : idx.1 < N_ord + N_bg + N_c + N_c then
      let r := idx.1 - (N_ord + N_bg + N_c)
      [I.C'[r]'(by rw [I.C'_length]; omega),
       I.C[(r + 1) % I.C.length]'(Nat.mod_lt _ (by omega)),
       I.C'[(r + 1) % I.C.length]'(by rw [I.C'_length]; exact Nat.mod_lt _ (by omega))]
    else []
  let cVerts : Fin N_tot → List ℕ := fun idx =>
    if h1 : idx.1 < N_ord then I.R_J.cells[ordIdxs[idx.1]'h1].verts.map I.phi
    else if h2 : idx.1 < N_ord + N_bg then
      [I.Ω[idx.1 - N_ord]'(by omega),
       I.Ω[(idx.1 - N_ord + 1) % I.Ω.length]'(Nat.mod_lt _ (by omega))]
    else if h3 : idx.1 < N_ord + N_bg + N_c then
      let r := idx.1 - (N_ord + N_bg)
      [I.C'[r]'(by rw [I.C'_length]; omega), I.C[r]'(by omega),
       I.C[(r + 1) % I.C.length]'(Nat.mod_lt _ (by omega))]
    else if h4 : idx.1 < N_ord + N_bg + N_c + N_c then
      let r := idx.1 - (N_ord + N_bg + N_c)
      [I.C'[r]'(by rw [I.C'_length]; omega),
       I.C[(r + 1) % I.C.length]'(Nat.mod_lt _ (by omega)),
       I.C'[(r + 1) % I.C.length]'(by rw [I.C'_length]; exact Nat.mod_lt _ (by omega))]
    else dummyVerts
  let cFace : Fin N_tot → Fin M5.F := fun idx =>
    if h1 : idx.1 < N_ord then ordFace ⟨idx.1, h1⟩
    else if h2 : idx.1 < N_ord + N_bg then bgFace ⟨idx.1 - N_ord, by omega⟩
    else if h3 : idx.1 < N_ord + N_bg + N_c then t1Face ⟨idx.1 - (N_ord + N_bg), by omega⟩
    else if h4 : idx.1 < N_ord + N_bg + N_c + N_c then t2Face ⟨idx.1 - (N_ord + N_bg + N_c), by omega⟩
    else fdummy5
  have hedge_owner_ex := I.cap0_edge_owner dummyVerts
  let edgeOwner : Fin I.G_cap0.m → Fin N_tot := fun e => (hedge_owner_ex e).choose
  let cEdges : Fin N_tot → List ℕ := fun idx =>
    ((List.finRange I.G_cap0.m).filter (fun e => decide (edgeOwner e = idx))).map Fin.val
  let cells : List Cell := (List.finRange N_tot).map fun idx =>
    ⟨cPorts idx, cVerts idx, cEdges idx, (cFace idx).1⟩
  have hcells_len : cells.length = N_tot := by simp [cells]
  have hcells_get : ∀ idx : Fin N_tot,
      cells[idx.1]'(by rw [hcells_len]; exact idx.2) =
        ⟨cPorts idx, cVerts idx, cEdges idx, (cFace idx).1⟩ := fun idx => by simp [cells]
  let R_cap0 : Rendition := ⟨M5, fout5.1, cells, 0⟩
  have hΩ_node5 : ∀ v ∈ I.Ω, M5.IsNode v := fun v hv => by
    obtain ⟨r, _, pos, _, _, hlab⟩ := hfout5_app
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hv
    exact ⟨M5.faceStep^[pos ⟨t, ht⟩] r, hlab ⟨t, ht⟩⟩
  have hC_node5 : ∀ v ∈ I.C, M5.IsNode v := fun v hv => by
    rw [hM5N]; left
    obtain ⟨r, _, pos, _, _, hlab⟩ := hfC_app
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hv
    exact ⟨I.C[t], ⟨I.R_J.map.faceStep^[pos ⟨t, ht⟩] r, hlab ⟨t, ht⟩⟩,
      I.phi_of_mem_cH ((I.hRJ_rend.2.2.2.2.1 _ I.cH_mem).2.1 _ (List.getElem_mem ht))⟩
  have hC'_node5 : ∀ v ∈ I.C', M5.IsNode v := fun v hv => (hM5N v).mpr (Or.inr hv)
  have hA0 := assemble_assembly I.C_cap_graph_isValid I.portsExt I.PJext I.portsExt_subset_cap
  have hΩ_lt0 : ∀ v ∈ I.Ω, v < I.G_cap0.n := fun v hv => hA0.ctx_lt v (I.Ω_subset_cap_ctx (List.mem_toFinset.mpr hv))
  have hC_lt0 : ∀ v ∈ I.C, v < I.G_cap0.n := fun v hv => hA0.ctx_lt v (I.C_subset_cap_ctx (List.mem_toFinset.mpr hv))
  have hC'_lt0 : ∀ v ∈ I.C', v < I.G_cap0.n := fun v hv => hA0.ctx_lt v (Finset.mem_range.mpr (I.mem_C'_iff.mp hv).2)
  refine ⟨R_cap0, ⟨hM5v, hM5χ, ?_, ⟨fout5.2, hfout5_app⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro v hv
    rcases (hM5N v).mp hv with ⟨u, huN, rfl⟩ | hC'
    · exact I.phi_lt (I.hRJ_rend.2.2.1 u huN)
    · exact hC'_lt0 v hC'
  · intro c hc
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    have hk' : k < N_tot := by rw [← hcells_len]; exact hk
    rw [hcells_get ⟨k, hk'⟩]
    dsimp only [cPorts, cVerts, cFace]
    split_ifs with h1 h2 h3 h4
    · have hcmem : I.R_J.cells[ordIdxs[k]'h1] ∈ I.R_J.cells := List.getElem_mem _
      obtain ⟨hp_nd, hp_sub, hv_lt, _, _⟩ := I.hRJ_rend.2.2.2.2.1 _ hcmem
      refine ⟨hp_nd.map_on (fun a ha b hb h => I.phi_injOn (hv_lt a (hp_sub a ha)) (hv_lt b (hp_sub b hb)) h),
        fun v hv => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
          exact List.mem_map.mpr ⟨u, hp_sub u hu, rfl⟩,
        fun v hv => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
          exact I.phi_lt (hv_lt u hu),
        (ordFace ⟨k, h1⟩).2, hord_app ⟨k, h1⟩⟩
    · let t : Fin N_bg := ⟨k - N_ord, by omega⟩
      have hne : I.Ω[t.1]'t.2 ≠ I.Ω[(t.1 + 1) % I.Ω.length]'(Nat.mod_lt _ (by omega)) := fun h => by
        have hinj := (List.Nodup.getElem_inj_iff I.hSJ.2.1).mp h
        by_cases hlt : t.1 + 1 < I.Ω.length
        · rw [Nat.mod_eq_of_lt hlt] at hinj; omega
        · have heq : t.1 + 1 = I.Ω.length := by omega
          rw [heq, Nat.mod_self] at hinj; omega
      refine ⟨by simp [t, hne], fun _ h => h, fun v hv => ?_, (bgFace t).2, hbg_app t⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with hv | hv <;> rw [hv] <;> exact hΩ_lt0 _ (List.getElem_mem _)
    · let r : Fin N_c := ⟨k - (N_ord + N_bg), by omega⟩
      have hne12 : I.C'[r.1]'(by rw [I.C'_length]; exact r.2) ≠ I.C[r.1]'r.2 := fun h =>
        (List.nodup_append.mp I.CC'_nodup).2.2 _ (List.getElem_mem _) _ (List.getElem_mem _) h.symm
      have hne13 : I.C'[r.1]'(by rw [I.C'_length]; exact r.2) ≠
          I.C[(r.1 + 1) % I.C.length]'(Nat.mod_lt _ (by omega)) := fun h =>
        (List.nodup_append.mp I.CC'_nodup).2.2 _ (List.getElem_mem _) _ (List.getElem_mem _) h.symm
      have hne23 : I.C[r.1]'r.2 ≠ I.C[(r.1 + 1) % I.C.length]'(Nat.mod_lt _ (by omega)) := fun h => by
        have hinj := (List.Nodup.getElem_inj_iff hC_nd).mp h
        by_cases hlt : r.1 + 1 < I.C.length
        · rw [Nat.mod_eq_of_lt hlt] at hinj; omega
        · have heq : r.1 + 1 = I.C.length := by omega
          rw [heq, Nat.mod_self] at hinj; omega
      refine ⟨by simp [r, hne12, hne13, hne23], fun _ h => h, fun v hv => ?_, (t1Face r).2, ht1_app r⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with hv | hv | hv <;> rw [hv]
      · exact hC'_lt0 _ (List.getElem_mem _)
      · exact hC_lt0 _ (List.getElem_mem _)
      · exact hC_lt0 _ (List.getElem_mem _)
    · let r : Fin N_c := ⟨k - (N_ord + N_bg + N_c), by omega⟩
      have hne12 : I.C'[r.1]'(by rw [I.C'_length]; exact r.2) ≠
          I.C[(r.1 + 1) % I.C.length]'(Nat.mod_lt _ (by omega)) := fun h =>
        (List.nodup_append.mp I.CC'_nodup).2.2 _ (List.getElem_mem _) _ (List.getElem_mem _) h.symm
      have hne23 : I.C[(r.1 + 1) % I.C.length]'(Nat.mod_lt _ (by omega)) ≠
          I.C'[(r.1 + 1) % I.C.length]'(by rw [I.C'_length]; exact Nat.mod_lt _ (by omega)) := fun h =>
        (List.nodup_append.mp I.CC'_nodup).2.2 _ (List.getElem_mem _) _ (List.getElem_mem _) h
      have hne13 : I.C'[r.1]'(by rw [I.C'_length]; exact r.2) ≠
          I.C'[(r.1 + 1) % I.C.length]'(by rw [I.C'_length]; exact Nat.mod_lt _ (by omega)) := fun h => by
        have hinj := (List.Nodup.getElem_inj_iff I.C'_nodup).mp h
        by_cases hlt : r.1 + 1 < I.C.length
        · rw [Nat.mod_eq_of_lt hlt] at hinj; omega
        · have heq : r.1 + 1 = I.C.length := by omega
          rw [heq, Nat.mod_self] at hinj; omega
      refine ⟨by simp [r, hne12, hne13, hne23], fun _ h => h, fun v hv => ?_, (t2Face r).2, ht2_app r⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with hv | hv | hv <;> rw [hv]
      · exact hC'_lt0 _ (List.getElem_mem _)
      · exact hC_lt0 _ (List.getElem_mem _)
      · exact hC'_lt0 _ (List.getElem_mem _)
    · refine ⟨List.nodup_nil, (fun _ h => by cases h),
        (fun v hv => by simp only [dummyVerts, List.mem_filter, List.mem_range] at hv; exact hv.1),
        fdummy5.2, hdummy_app⟩
  · -- Every cell face differs from `fout5`.
    intro c hc hcf hof
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    have hk' : k < N_tot := by rw [← hcells_len]; exact hk
    have hget := hcells_get ⟨k, hk'⟩
    have hfeq : (⟨cells[k].face, hcf⟩ : Fin M5.F) = cFace ⟨k, hk'⟩ := Fin.ext (by simp [hget])
    have hoeq : (⟨R_cap0.outer, hof⟩ : Fin M5.F) = fout5 := Fin.ext rfl
    rw [hfeq, hoeq]; exact hface_ne_out ⟨k, hk'⟩
  · -- Distinct cells have distinct faces.
    intro i j hij hi hj
    have hi' : i.1 < N_tot := by rw [← hcells_len]; exact i.2
    have hj' : j.1 < N_tot := by rw [← hcells_len]; exact j.2
    have hfi : (⟨cells[i].face, hi⟩ : Fin M5.F) = cFace ⟨i.1, hi'⟩ := Fin.ext (by simp [hcells_get ⟨i.1, hi'⟩])
    have hfj : (⟨cells[j].face, hj⟩ : Fin M5.F) = cFace ⟨j.1, hj'⟩ := Fin.ext (by simp [hcells_get ⟨j.1, hj'⟩])
    rw [hfi, hfj]; exact hface_dist ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
  · -- Edge endpoints lie in cell verts.
    intro c hc j hj
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    have hk' : k < N_tot := by rw [← hcells_len]; exact hk
    rw [hcells_get ⟨k, hk'⟩] at hj ⊢
    simp only [cEdges, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hj
    obtain ⟨e, heq, rfl⟩ := hj
    refine ⟨e.2, ?_, ?_⟩
    · rw [← heq]; exact (hedge_owner_ex e).choose_spec.1
    · rw [← heq]; exact (hedge_owner_ex e).choose_spec.2
  · -- Every edge belongs to a unique cell.
    intro j hj
    let idx := edgeOwner ⟨j, hj⟩
    refine ⟨⟨idx.1, by rw [hcells_len]; exact idx.2⟩, ?_, ?_⟩
    · rw [Fin.getElem_fin, hcells_get idx]
      simp only [cEdges, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨⟨j, hj⟩, rfl, rfl⟩
    · intro i' hi'
      have hi'_lt : i'.1 < N_tot := by rw [← hcells_len]; exact i'.2
      rw [Fin.getElem_fin, hcells_get ⟨i'.1, hi'_lt⟩] at hi'
      simp only [cEdges, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi'
      obtain ⟨e, heq, hval⟩ := hi'
      have he_eq : e = ⟨j, hj⟩ := Fin.ext hval
      subst he_eq
      exact Fin.ext (congrArg (Fin.val : Fin N_tot → ℕ) heq.symm)
  · -- Every vertex `< G_cap0.n` is a node or lies in some cell.
    intro v hv
    by_cases hN : M5.IsNode v
    · exact Or.inl hN
    · by_cases hord : ∃ i : Fin N_ord, v ∈ ordVerts i
      · obtain ⟨i, hi⟩ := hord
        refine Or.inr ⟨cells[i.1]'(by rw [hcells_len]; omega), List.getElem_mem _, ?_⟩
        rw [hcells_get ⟨i.1, by omega⟩]
        simp only [cVerts, i.2, ↓reduceDIte]; exact hi
      · push Not at hord
        let lastIdx : Fin N_tot := ⟨N_ord + N_bg + N_c + N_c, by omega⟩
        refine Or.inr ⟨cells[lastIdx.1]'(by rw [hcells_len]; exact lastIdx.2), List.getElem_mem _, ?_⟩
        rw [hcells_get lastIdx]
        simp only [cVerts, lastIdx, show ¬ N_ord + N_bg + N_c + N_c < N_ord by omega,
          show ¬ N_ord + N_bg + N_c + N_c < N_ord + N_bg by omega,
          show ¬ N_ord + N_bg + N_c + N_c < N_ord + N_bg + N_c by omega,
          lt_irrefl, ↓reduceDIte, dummyVerts, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨hv, hN, hord⟩
  · -- Every node in a cell is a terminal of that cell.
    intro c hc v hv hvN
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    have hk' : k < N_tot := by rw [← hcells_len]; exact hk
    rw [hcells_get ⟨k, hk'⟩] at hv ⊢
    dsimp only [cPorts, cVerts] at hv ⊢
    split_ifs at hv ⊢ with h1 h2 h3 h4
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      have hu_lt : u < I.J.n := (I.hRJ_rend.2.2.2.2.1 _ (List.getElem_mem _)).2.2.1 u hu
      obtain ⟨u', hu'N, heq⟩ : ∃ u', I.R_J.map.IsNode u' ∧ I.phi u' = I.phi u := by
        rcases (hM5N (I.phi u)).mp hvN with h0 | hC'
        · exact h0
        · exact (I.phi_not_mem_C' hu_lt hC').elim
      have hu_eq : u' = u := I.phi_injOn (I.hRJ_rend.2.2.1 u' hu'N) hu_lt heq
      subst hu_eq
      exact List.mem_map.mpr ⟨u', I.hRJ_rend.2.2.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem _) u' hu hu'N, rfl⟩
    · exact hv
    · exact hv
    · exact hv
    · simp only [dummyVerts, List.mem_filter, decide_eq_true_eq] at hv
      exact (hv.2.1 hvN).elim
  · -- Any vertex in two distinct cells is a node of `M5`.
    intro i j hij v hvi hvj
    have hi' : i.1 < N_tot := by rw [← hcells_len]; exact i.2
    have hj' : j.1 < N_tot := by rw [← hcells_len]; exact j.2
    rw [Fin.getElem_fin, hcells_get ⟨i.1, hi'⟩] at hvi
    rw [Fin.getElem_fin, hcells_get ⟨j.1, hj'⟩] at hvj
    have hbg_node : ∀ t (ht : t < I.Ω.length),
        v ∈ [I.Ω[t]'ht, I.Ω[(t + 1) % I.Ω.length]'(Nat.mod_lt _ (by omega))] → M5.IsNode v := fun t ht hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with hv | hv <;> rw [hv] <;> exact hΩ_node5 _ (List.getElem_mem _)
    have ht1_node : ∀ r (hr : r < I.C.length),
        v ∈ [I.C'[r]'(by rw [I.C'_length]; exact hr), I.C[r]'hr,
             I.C[(r + 1) % I.C.length]'(Nat.mod_lt _ (by omega))] → M5.IsNode v := fun r hr hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with hv | hv | hv <;> rw [hv]
      · exact hC'_node5 _ (List.getElem_mem _)
      · exact hC_node5 _ (List.getElem_mem _)
      · exact hC_node5 _ (List.getElem_mem _)
    have ht2_node : ∀ r (hr : r < I.C.length),
        v ∈ [I.C'[r]'(by rw [I.C'_length]; exact hr),
             I.C[(r + 1) % I.C.length]'(Nat.mod_lt _ (by omega)),
             I.C'[(r + 1) % I.C.length]'(by rw [I.C'_length]; exact Nat.mod_lt _ (by omega))] → M5.IsNode v := fun r hr hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with hv | hv | hv <;> rw [hv]
      · exact hC'_node5 _ (List.getElem_mem _)
      · exact hC_node5 _ (List.getElem_mem _)
      · exact hC'_node5 _ (List.getElem_mem _)
    dsimp only [cVerts] at hvi hvj
    split_ifs at hvi with hi1 hi2 hi3 hi4
    · split_ifs at hvj with hj1 hj2 hj3 hj4
      · obtain ⟨u1, hu1, rfl⟩ := List.mem_map.mp hvi
        obtain ⟨u2, hu2, heq⟩ := List.mem_map.mp hvj
        have hu1_lt := (I.hRJ_rend.2.2.2.2.1 _ (List.getElem_mem _)).2.2.1 u1 hu1
        have hu2_lt := (I.hRJ_rend.2.2.2.2.1 _ (List.getElem_mem _)).2.2.1 u2 hu2
        have hu_eq : u2 = u1 := I.phi_injOn hu2_lt hu1_lt heq
        subst hu_eq
        have hne_ord : ordIdxs[i.1]'hi1 ≠ ordIdxs[j.1]'hj1 := fun h =>
          hij (Fin.ext ((List.Nodup.getElem_inj_iff hord_nd).mp h))
        have huN := I.hRJ_rend.2.2.2.2.2.2.2.2.2.2.2 _ _ hne_ord u2 hu1 hu2
        exact (hM5N _).mpr (Or.inl ⟨u2, huN, rfl⟩)
      · exact hbg_node _ (by omega) hvj
      · exact ht1_node _ (by omega) hvj
      · exact ht2_node _ (by omega) hvj
      · simp only [dummyVerts, List.mem_filter, decide_eq_true_eq] at hvj
        exact (hvj.2.2 ⟨i.1, hi1⟩ hvi).elim
    · exact hbg_node _ (by omega) hvi
    · exact ht1_node _ (by omega) hvi
    · exact ht2_node _ (by omega) hvi
    · split_ifs at hvj with hj1 hj2 hj3 hj4
      · simp only [dummyVerts, List.mem_filter, decide_eq_true_eq] at hvi
        exact (hvi.2.2 ⟨j.1, hj1⟩ hvj).elim
      · exact hbg_node _ (by omega) hvj
      · exact ht1_node _ (by omega) hvj
      · exact ht2_node _ (by omega) hvj
      · exact absurd (Fin.ext (by omega)) hij
  · intro c hc
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    have hk' : k < N_tot := by rw [← hcells_len]; exact hk
    rw [hcells_get ⟨k, hk'⟩]
    dsimp only [cPorts]
    split_ifs with h1 h2 h3 h4
    · simp only [List.length_map]
      exact I.hRJ_cyl.2 (ordIdxs[k]'h1) ((hord_mem _).mp (List.getElem_mem _))
    · simp
    · simp
    · simp
    · simp

/-- **Lemma 8.7:** After exchanging all exterior pieces for their originals, the
capped society `(G_cap, Ω)` has no proper cross. -/
theorem cap_not_hasProperCross (I : LiftInput) :
    ¬ (Society.mk I.G_cap I.Ω).HasProperCross := by
  have hnc0 : ¬ (Society.mk I.G_cap0 I.Ω).HasProperCross := by
    obtain ⟨R0, hR0, hord0⟩ := I.cap0_hasOrdinaryRendition
    exact hord0.not_hasProperCross hR0
  have hiff := exchange_hasProperCross_iff I.G_cap0_isValid I.G_cap_isValid
    (assemble_assembly I.C_cap_graph_isValid I.portsExt I.PJext I.portsExt_subset_cap)
    (assemble_assembly I.C_cap_graph_isValid I.portsExt I.PGext I.portsExt_subset_cap)
    (fun j => (I.hfolio I.extList[j]).symm) I.hSJ.2.1 I.Ω_subset_cap_ctx
  exact fun h => hnc0 (hiff.mpr h)

/-! ## Section 4: Four disjoint `C–Ω` paths in `G_cap`, and proper cross in `M_graph` -/

/-- Helper: transport a `Path` in `J` along `phi` into a valid `SimpleGraph.Walk` in any valid
graph `H` whose edge list contains `(phi u, phi v)` for every edge `(u, v)` of the path. -/
private theorem lift_path_via_phi (I : LiftInput) {H : Graph} {P : Path} {V E : Set ℕ}
    (hP : P.IsPathIn I.J V E) (hV : ∀ v ∈ V, v < I.J.n)
    (hE : ∀ e ∈ E, ∀ he : e < I.J.m,
      (I.phi (I.J.edge ⟨e, he⟩).1, I.phi (I.J.edge ⟨e, he⟩).2) ∈ H.edges) :
    ∃ w : H.adj.Walk (I.phi P.first) (I.phi P.last),
      w.IsPath ∧ w.support = P.verts.map I.phi := by
  have hlen : P.edges.length + 1 = P.verts.length := hP.2.2.1
  have hstep : ∀ k (hk : k < P.edges.length),
      H.adj.Adj (I.phi (P.verts[k]'(by omega))) (I.phi (P.verts[k + 1]'(by omega))) := by
    intro k hk
    obtain ⟨hm, heE, hjoins⟩ := hP.2.2.2.2 ⟨k, hk⟩
    have h0 : P.verts.getD k 0 = P.verts[k]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, show k < P.verts.length by omega]
    have h1 : P.verts.getD (k + 1) 0 = P.verts[k + 1]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, show k + 1 < P.verts.length by omega]
    rw [h0, h1] at hjoins
    have hne_orig : P.verts[k]'(by omega) ≠ P.verts[k + 1]'(by omega) := fun h => by
      have := (List.Nodup.getElem_inj_iff hP.2.1).mp h; omega
    have hne : I.phi (P.verts[k]'(by omega)) ≠ I.phi (P.verts[k + 1]'(by omega)) := fun h =>
      hne_orig (I.phi_injOn (hV _ (hP.2.2.2.1 _ (List.getElem_mem _)))
        (hV _ (hP.2.2.2.1 _ (List.getElem_mem _))) h)
    refine ⟨hne, (I.phi (I.J.edge ⟨P.edges[k]'hk, hm⟩).1, I.phi (I.J.edge ⟨P.edges[k]'hk, hm⟩).2),
      hE _ heE hm, ?_⟩
    rcases hjoins with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨congrArg I.phi ha, congrArg I.phi hb⟩
    · exact Or.inr ⟨congrArg I.phi ha, congrArg I.phi hb⟩
  have hwalk_from : ∀ k (hk : k < P.verts.length),
      ∃ w : H.adj.Walk (I.phi (P.verts[k]'hk)) (I.phi (P.verts[P.verts.length - 1]'(by omega))),
        w.support = (P.verts.drop k).map I.phi := by
    intro k hk
    have hd : ∀ d (hd : k + d = P.verts.length - 1),
        ∃ w : H.adj.Walk (I.phi (P.verts[k]'hk)) (I.phi (P.verts[P.verts.length - 1]'(by omega))),
          w.support = (P.verts.drop k).map I.phi := by
      intro d
      induction d generalizing k with
      | zero =>
        intro hd
        have hend : I.phi (P.verts[k]'hk) = I.phi (P.verts[P.verts.length - 1]'(by omega)) := by
          have hk_eq : k = P.verts.length - 1 := by omega
          simp [hk_eq]
        refine ⟨SimpleGraph.Walk.nil.copy rfl hend, ?_⟩
        rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil, List.drop_eq_getElem_cons hk]
        have hdrop : P.verts.drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdrop]; rfl
      | succ d ihd =>
        intro hd
        have hk1 : k + 1 < P.verts.length := by omega
        obtain ⟨w', hw'⟩ := ihd (k + 1) hk1 (by omega)
        refine ⟨SimpleGraph.Walk.cons (hstep k (by omega)) w', ?_⟩
        rw [SimpleGraph.Walk.support_cons, hw', List.drop_eq_getElem_cons hk, List.map_cons]
    exact hd (P.verts.length - 1 - k) (by omega)
  have h0_lt : 0 < P.verts.length := List.length_pos_of_ne_nil hP.1
  obtain ⟨w, hw⟩ := hwalk_from 0 h0_lt
  rw [List.drop_zero] at hw
  have hf_eq : P.verts[0]'h0_lt = P.first := by
    have h1 : ∀ (l : List ℕ) (hl : 0 < l.length), l[0]'hl = l.headD 0 := fun l hl => by
      cases l with | nil => simp at hl | cons _ _ => rfl
    exact h1 P.verts h0_lt
  have hl_eq : P.verts[P.verts.length - 1]'(by omega) = P.last := by
    unfold Path.last
    have hgd : ∀ (l : List ℕ) (hne : l ≠ []), l.getLastD 0 = l.getLast hne := by
      intro l; induction l with
      | nil => intro h; exact (h rfl).elim
      | cons a t ih => intro _; cases t with | nil => rfl | cons b t' => exact ih (List.cons_ne_nil b t')
    rw [hgd P.verts hP.1, List.getLast_eq_getElem]
  let w' := w.copy (congrArg I.phi hf_eq) (congrArg I.phi hl_eq)
  have hsupp : w'.support = P.verts.map I.phi := by rw [SimpleGraph.Walk.support_copy]; exact hw
  refine ⟨w', SimpleGraph.Walk.IsPath.mk' ?_, hsupp⟩
  rw [hsupp]
  exact hP.2.1.map_on (fun a ha b hb h => I.phi_injOn (hV a (hP.2.2.2.1 a ha)) (hV b (hP.2.2.2.1 b hb)) h)

/-- **Lemma 8.7:** Four pairwise vertex-disjoint paths link `C` to `Ω` in `G_cap`. -/
theorem cap_has_four_disjoint_paths (I : LiftInput) :
    I.G_cap.HasDisjointPaths I.C.toFinset I.Ω.toFinset 4 := by
  have hdp0 : I.G_cap0.HasDisjointPaths I.C.toFinset I.Ω.toFinset 4 := by
    obtain ⟨segs, hsegs, hdisj⟩ :=
      cross_gives_four_disjoint_segments I.hSJ I.hnonrural I.hRJ_rend I.hRJ_cyl
    have hlift : ∀ t : Fin 4,
        ∃ p : I.G_cap0.XYPath I.C.toFinset I.Ω.toFinset, p.walk.support = (segs t).verts.map I.phi := by
      intro t
      obtain ⟨hP, hfC, hlΩ⟩ := hsegs t
      obtain ⟨w, hwp, hws⟩ := I.lift_path_via_phi hP (fun v hv => hv.1)
        (fun e he hm => I.phi_edge_in_G_cap0 ⟨e, hm⟩ he.2)
      have hpf : I.phi (segs t).first = (segs t).first :=
        I.phi_of_mem_cH ((I.hRJ_rend.2.2.2.2.1 _ I.cH_mem).2.1 _ hfC)
      have hpl : I.phi (segs t).last = (segs t).last := I.phi_of_mem_Ω hlΩ
      let w' := w.copy hpf hpl
      exact ⟨⟨(segs t).first, (segs t).last, List.mem_toFinset.mpr hfC, List.mem_toFinset.mpr hlΩ,
        w', SimpleGraph.Walk.IsPath.mk' (by rw [SimpleGraph.Walk.support_copy]; exact hwp.support_nodup)⟩,
        by rw [SimpleGraph.Walk.support_copy]; exact hws⟩
    refine ⟨fun t => (hlift t).choose, fun t₁ t₂ hne v hv1 hv2 => ?_⟩
    rw [(hlift t₁).choose_spec, List.mem_map] at hv1
    rw [(hlift t₂).choose_spec, List.mem_map] at hv2
    obtain ⟨u₁, hu₁, rfl⟩ := hv1
    obtain ⟨u₂, hu₂, heq⟩ := hv2
    have hu_eq : u₂ = u₁ := I.phi_injOn ((hsegs t₂).1.2.2.2.1 u₂ hu₂).1 ((hsegs t₁).1.2.2.2.1 u₁ hu₁).1 heq
    subst hu_eq
    exact hdisj t₁ t₂ hne u₂ hu₁ hu₂
  exact (exchange_hasDisjointPaths_iff I.G_cap0_isValid I.G_cap_isValid
    (assemble_assembly I.C_cap_graph_isValid I.portsExt I.PJext I.portsExt_subset_cap)
    (assemble_assembly I.C_cap_graph_isValid I.portsExt I.PGext I.portsExt_subset_cap)
    (fun j => (I.hfolio I.extList[j]).symm) I.C_subset_cap_ctx I.Ω_subset_cap_ctx 4).mp hdp0

/-- **Lemma 8.7:** The mixed society `(M_graph, Ω)` has a proper cross (transferred from
the nonrural society `(J, Ω)` through the exterior piece exchanges). -/
theorem M_graph_hasProperCross (I : LiftInput) :
    (Society.mk I.M_graph I.Ω).HasProperCross := by
  have hcrJ : (Society.mk I.J I.Ω).HasProperCross := by
    by_contra hnc; exact I.hnonrural ((lemma_8_3_iff I.hSJ).mpr hnc)
  have hcrMJ : (Society.mk I.M_J_graph I.Ω).HasProperCross := by
    obtain ⟨P₁, P₂, hP₁, hP₂, hdisj, hne1, hne2, hf1, hl1, hf2, hl2, hcross⟩ := hcrJ
    obtain ⟨w₁, hw₁p, hw₁s⟩ := I.lift_path_via_phi hP₁.1 (fun _ hv => hv)
      (fun e _ hm => I.phi_edge_in_M_J ⟨e, hm⟩)
    obtain ⟨w₂, hw₂p, hw₂s⟩ := I.lift_path_via_phi hP₂.1 (fun _ hv => hv)
      (fun e _ hm => I.phi_edge_in_M_J ⟨e, hm⟩)
    let w₁' := w₁.copy (I.phi_of_mem_Ω hf1) (I.phi_of_mem_Ω hl1)
    let w₂' := w₂.copy (I.phi_of_mem_Ω hf2) (I.phi_of_mem_Ω hl2)
    have hs1 : w₁'.support = P₁.verts.map I.phi := by rw [SimpleGraph.Walk.support_copy]; exact hw₁s
    have hs2 : w₂'.support = P₂.verts.map I.phi := by rw [SimpleGraph.Walk.support_copy]; exact hw₂s
    have hSMJ : (Society.mk I.M_J_graph I.Ω).IsValid :=
      ⟨I.M_J_graph_isValid, I.hSJ.2.1, fun v hv =>
        (assemble_assembly I.C_M_graph_isValid I.portsExt I.PJext I.portsExt_subset_M).ctx_lt v
          (I.Ω_subset_cap_ctx (List.mem_toFinset.mpr hv))⟩
    obtain ⟨Q₁, hQ₁, hQ₁v, hQ₁f, hQ₁l⟩ := walk_to_societyPath I.M_J_graph_isValid w₁'
      (SimpleGraph.Walk.IsPath.mk' (by rw [hs1, ← hw₁s]; exact hw₁p.support_nodup)) (hSMJ.2.2 _ hf1)
    obtain ⟨Q₂, hQ₂, hQ₂v, hQ₂f, hQ₂l⟩ := walk_to_societyPath I.M_J_graph_isValid w₂'
      (SimpleGraph.Walk.IsPath.mk' (by rw [hs2, ← hw₂s]; exact hw₂p.support_nodup)) (hSMJ.2.2 _ hf2)
    rw [Society.hasProperCross_iff_hasCross hSMJ]
    refine ⟨Q₁, Q₂, hQ₁, hQ₂, fun v hv1 hv2 => ?_, hQ₁f ▸ hQ₁l ▸ hne1, hQ₂f ▸ hQ₂l ▸ hne2,
      hQ₁f ▸ hf1, hQ₁l ▸ hl1, hQ₂f ▸ hf2, hQ₂l ▸ hl2, hQ₁f ▸ hQ₁l ▸ hQ₂f ▸ hQ₂l ▸ hcross⟩
    rw [hQ₁v, hs1, List.mem_map] at hv1
    rw [hQ₂v, hs2, List.mem_map] at hv2
    obtain ⟨u₁, hu₁, rfl⟩ := hv1
    obtain ⟨u₂, hu₂, heq⟩ := hv2
    have hu_eq : u₂ = u₁ := I.phi_injOn (hP₂.1.2.2.2.1 u₂ hu₂) (hP₁.1.2.2.2.1 u₁ hu₁) heq
    subst hu_eq
    exact hdisj u₂ hu₁ hu₂
  exact (exchange_hasProperCross_iff I.M_J_graph_isValid I.M_graph_isValid
    (assemble_assembly I.C_M_graph_isValid I.portsExt I.PJext I.portsExt_subset_M)
    (assemble_assembly I.C_M_graph_isValid I.portsExt I.PGext I.portsExt_subset_M)
    (fun j => (I.hfolio I.extList[j]).symm) I.hSJ.2.1 I.Ω_subset_cap_ctx).mp hcrMJ

end LiftInput

end

end MinorDecomp

