module

public import MinorDecomp.Society.LiftAlgoCycle
import MinorDecomp.Society.Lift
import MinorDecomp.Society.Cap
import MinorDecomp.Society.CapMap
import MinorDecomp.Society.FrameMap
import MinorDecomp.Plane.NonAlternating
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 4 pure model and end-to-end correctness of `R_G_algo` (Lemma 8.7 Word-RAM algorithm)

This file defines the exact computable Phase 4 output `R_G_algo` produced by the linear-time
word-RAM algorithm for **Lemma 8.7 (Lifting through terminal partitions)** (Section 8), and proves
its full correctness:

1. **Computable Phase 4 model (`cdT1Aux`, `keptOutFlags`, `M_out_G`, `ordCells_G`, `c_new_G`,
   `R_G_algo`):** matches the word-RAM code in `LiftAlgoEmit.lean` word for word.
2. **Outer peeling and `R_G_algo` validity:** `M_out_G` is isomorphic to the peeled sphere map of
   `NodeMap.peel_to_side_of_cycle` relabeled by `D.toG`; every `≥ 1`-terminal `SideOut` cell of
   `R_cap` avoids marks, remaining pieces, `C'`, and dummy vertices; constructing the mixed
   rendition `R_new` of `(I.M_graph, I.Ω)` yields `4 ≤ D_algo.length` (via `I.M_graph_hasProperCross`),
   `R_G_algo.IsRendition ⟨D.G, D.Ω⟩`, and `R_G_algo.IsCylindrical`.
3. **Inner annulus `M_ann`, `AnnulusSplit I M`, and depth bound:** peeling `M_cap_I` to `Side_in`
   of `C_D` and then peeling off `I.C'` along a simple cycle `C_cyc` on `I.C` produces `M_ann` and
   `P_ann` instantiating `AnnulusSplit I M`, whence `lifted_vortex_depth_le_of_annulus` gives
   `R_G_algo.DepthAtMost ⟨D.G, D.Ω⟩ (D.d + 2 * (D.s / 2) + 6)`.
-/

namespace MinorDecomp

/-! ## Section 1: Pure Phase 4 definitions and encoding length bound -/

@[expose] public section

namespace LiftInputData

/-- Outer-side predicate computed by Phase 4's BFS 4 from `R_cap.outer` without crossing `C_D`. -/
def sideOutProp (R_cap : Rendition) (C_D : List (Fin R_cap.map.F)) (z : Fin R_cap.map.F) : Prop :=
  ∃ h : R_cap.outer < R_cap.map.F, R_cap.map.toMap.SameFaceSide C_D ⟨R_cap.outer, h⟩ z

/-- Modified `τ₁` involution on `R_cap.map` for `M_out`: agrees with `M.t1` everywhere except on
`{C_D[i], M.t0 C_D[i]}`, where `M.t0 C_D[i]` pairs with `C_D[(i + 1) % L]`. -/
def cdT1Aux (M : Map) (C_D : List (Fin M.F)) (z : Fin M.F) : Fin M.F :=
  if hL : 0 < C_D.length then
    match C_D.findIdx? (fun c => decide (M.t0 c = z)) with
    | some i => C_D[(i + 1) % C_D.length]'(Nat.mod_lt _ hL)
    | none =>
      match C_D.findIdx? (fun c => decide (c = z)) with
      | some j => M.t0 (C_D[(j + C_D.length - 1) % C_D.length]'(Nat.mod_lt _ hL))
      | none => M.t1 z
  else M.t1 z

/-- Dense list of kept outer-side flags (all flags `z` with `isSideOut z || isSideOut (M.t2 z)`),
in ascending flag order `0, …, F - 1`. -/
def keptOutFlags (M : Map) (isSideOut : Fin M.F → Bool) : List (Fin M.F) :=
  (List.finRange M.F).filter fun z => isSideOut z || isSideOut (M.t2 z)

/-- Dense new flag index of `z` in `keptOutFlags`. -/
def newFlagOf (M : Map) (isSideOut : Fin M.F → Bool) (z : Fin M.F) : ℕ :=
  (keptOutFlags M isSideOut).idxOf z

/-- Outer peeled sphere `NodeMap` relabeled into `D.G` by `D.toG`. -/
def M_out_G (D : LiftInputData) (R_cap : Rendition) (C_D : List (Fin R_cap.map.F))
    (isSideOut : Fin R_cap.map.F → Bool) : NodeMap where
  F := (keptOutFlags R_cap.map.toMap isSideOut).length
  t0 x :=
    let ks := keptOutFlags R_cap.map.toMap isSideOut
    let idx := ks.idxOf (R_cap.map.t0 (ks[x]))
    if h : idx < ks.length then ⟨idx, h⟩ else x
  t1 x :=
    let ks := keptOutFlags R_cap.map.toMap isSideOut
    let idx := ks.idxOf (cdT1Aux R_cap.map.toMap C_D (ks[x]))
    if h : idx < ks.length then ⟨idx, h⟩ else x
  t2 x :=
    let ks := keptOutFlags R_cap.map.toMap isSideOut
    let idx := ks.idxOf (R_cap.map.t2 (ks[x]))
    if h : idx < ks.length then ⟨idx, h⟩ else x
  lab x :=
    let ks := keptOutFlags R_cap.map.toMap isSideOut
    some (D.toG (flagLab R_cap (ks[x])))

/-- Non-vortex cells of `R_G_algo`: every `≥ 1`-terminal `SideOut` cell of `R_cap`, with vertices
and terminals mapped by `D.toG` and `capKind ∈ {0, 2}` edges mapped to their `G`-edge indices via
`capOrig`. -/
def ordCells_G (D : LiftInputData) (R_cap : Rendition) (isSideOut : Fin R_cap.map.F → Bool) :
    List Cell :=
  R_cap.cells.filterMap fun c =>
    if h : c.face < R_cap.map.F then
      if isSideOut ⟨c.face, h⟩ && decide (0 < c.ports.length) then
        some
          { ports := c.ports.map D.toG
            verts := c.verts.map D.toG
            edges := (c.edges.filter fun e =>
              decide (D.capKind.getD e 0 = 0 ∨ D.capKind.getD e 0 = 2)).map fun e =>
              D.capOrig.getD e 0
            face := newFlagOf R_cap.map.toMap isSideOut ⟨c.face, h⟩ }
      else none
    else none

/-- Vertex-seen table `inOutVert` of Phase 4: true iff `v` is a node of `M_out_G` or appears in
some emitted non-vortex cell `ordCells_G`. -/
def inOutVert (D : LiftInputData) (R_cap : Rendition) (isSideOut : Fin R_cap.map.F → Bool)
    (v : ℕ) : Bool :=
  decide ((∃ z ∈ keptOutFlags R_cap.map.toMap isSideOut, D.toG (flagLab R_cap z) = v) ∨
    (∃ c ∈ ordCells_G D R_cap isSideOut, v ∈ c.verts))

/-- Edge-seen table `inOutEdge` of Phase 4: true iff `e` was emitted in some non-vortex cell
`ordCells_G`. -/
def inOutEdge (D : LiftInputData) (R_cap : Rendition) (isSideOut : Fin R_cap.map.F → Bool)
    (e : ℕ) : Bool :=
  decide (∃ c ∈ ordCells_G D R_cap isSideOut, e ∈ c.edges)

/-- The new lifted vortex cell `c_new_G` emitted at the end of Phase 4. -/
def c_new_G (D : LiftInputData) (R_cap : Rendition) (C_D : List (Fin R_cap.map.F))
    (D_algo : List ℕ) (isSideOut : Fin R_cap.map.F → Bool) : Cell where
  ports := D_algo.map D.toG
  verts := D_algo.map D.toG ++ (List.range D.G.n).filter (fun v => ! inOutVert D R_cap isSideOut v)
  edges := (List.range D.G.m).filter (fun e => ! inOutEdge D R_cap isSideOut e)
  face := match C_D with | c0 :: _ => newFlagOf R_cap.map.toMap isSideOut c0 | [] => 0

/-- Complete lifted cylindrical rendition `R_G_algo` emitted by Phase 4 of Lemma 8.7's word-RAM
algorithm. -/
def R_G_algo (D : LiftInputData) (R_cap : Rendition) (C_D : List (Fin R_cap.map.F))
    (D_algo : List ℕ) (isSideOut : Fin R_cap.map.F → Bool) : Rendition where
  map := M_out_G D R_cap C_D isSideOut
  outer := if h : R_cap.outer < R_cap.map.F then newFlagOf R_cap.map.toMap isSideOut ⟨R_cap.outer, h⟩ else 0
  cells := ordCells_G D R_cap isSideOut ++ [c_new_G D R_cap C_D D_algo isSideOut]
  center := (ordCells_G D R_cap isSideOut).length

end LiftInputData

end

/-! ## Section 2: `Phase4Ctx`, `D.toG` vs `toG I`, edge transport, and `M_out_G` peeling -/

private structure Phase4Ctx where
  D : LiftInputData
  hD : D.IsValid
  B_cap : Finset ℕ
  R_cap : Rendition
  hBG : DiskBagGuarantees D.S_cap_algo B_cap
  hR_rend : R_cap.IsRendition D.S_cap_algo
  hDCS : DiskCellStructure D.S_cap_algo B_cap R_cap
  hDM : IsDiskMap D.S_cap_algo B_cap R_cap
  f_in : Fin R_cap.map.F
  C_D : List (Fin R_cap.map.F)
  D_algo : List ℕ
  hACV : D.AlgoCycleValid R_cap f_in C_D D_algo
  isSideOut : Fin R_cap.map.F → Bool
  hisSideOut : ∀ z, isSideOut z = true ↔ LiftInputData.sideOutProp R_cap C_D z

namespace Phase4Ctx

private abbrev I (ctx : Phase4Ctx) : LiftInput := ctx.D.toLiftInput ctx.hD
private abbrev A (ctx : Phase4Ctx) : NodeMap := ctx.R_cap.map
private theorem hAv (ctx : Phase4Ctx) : ctx.A.IsValid := ctx.hR_rend.1
private theorem hAχ (ctx : Phase4Ctx) : ctx.A.eulerChar = 2 := ctx.hR_rend.2.1
private theorem hΩ4 (ctx : Phase4Ctx) : 4 ≤ ctx.D.Ω.length := (ctx.D.four_le_Ω_and_C ctx.hD).1
private theorem hC4 (ctx : Phase4Ctx) : 4 ≤ ctx.D.mC := (ctx.D.four_le_Ω_and_C ctx.hD).2

private noncomputable def f_out (ctx : Phase4Ctx) : Fin ctx.A.F :=
  ⟨ctx.R_cap.outer, ctx.hDM.2.1.choose⟩

private theorem hlab_eq (ctx : Phase4Ctx) (z : Fin ctx.A.F) :
    ctx.A.lab z = some (LiftInputData.flagLab ctx.R_cap z) := by
  have hsome := ctx.hDM.1 z
  cases hl : ctx.A.lab z with
  | none => simp [hl] at hsome
  | some v => simp [LiftInputData.flagLab, hl]

private theorem hsideOut_iff (ctx : Phase4Ctx) (z : Fin ctx.A.F) :
    ctx.isSideOut z = true ↔ ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out z := by
  rw [ctx.hisSideOut z]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨ctx.f_out.2, h⟩

private theorem hCD_out' (ctx : Phase4Ctx) :
    ∀ c ∈ ctx.C_D, ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out (ctx.A.t2 c) := by
  obtain ⟨_, h⟩ := ctx.hACV.hCD_out
  exact h

private theorem hCD_sep' (ctx : Phase4Ctx) :
    ¬ ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_in ctx.f_out := by
  obtain ⟨_, h⟩ := ctx.hACV.hCD_sep
  exact h

private theorem hCD_two_sides (ctx : Phase4Ctx) (z : Fin ctx.A.F) :
    ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_in z ∨ ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out z := by
  have hc0 : ctx.C_D[0]'(by have := ctx.hACV.hCD_len; wr_omega) ∈ ctx.C_D := List.getElem_mem _
  rcases (ctx.A.toMap.cycle_two_sides ctx.hAv.1 ctx.hAχ ctx.hACV.hCD_cyc).2.2 _ hc0 z with h1 | h2
  · left; exact Relation.EqvGen.trans _ _ _ (ctx.hACV.hCD_in _ hc0) h1.symm
  · right; exact Relation.EqvGen.trans _ _ _ (ctx.hCD_out' _ hc0) h2.symm

/-! ### 2a. Bag transport, `MixedCylinder I`, `D.toG` vs `toG I`, and edge correspondence -/

private noncomputable def B_I (ctx : Phase4Ctx) : Finset ℕ :=
  ctx.B_cap.image (ctx.D.psiFromAlgo ctx.hD)

private theorem hinv_B (ctx : Phase4Ctx) :
    ∀ v ∈ ctx.B_cap, ctx.D.psiToAlgo ctx.hD (ctx.D.psiFromAlgo ctx.hD v) = v :=
  (ctx.D.disk_bag_transport ctx.hD ctx.hBG).1

private theorem hinv_BI (ctx : Phase4Ctx) :
    ∀ v ∈ ctx.B_I, ctx.D.psiToAlgo ctx.hD v ∈ ctx.B_cap ∧
      ctx.D.psiFromAlgo ctx.hD (ctx.D.psiToAlgo ctx.hD v) = v :=
  (ctx.D.disk_bag_transport ctx.hD ctx.hBG).2.1

private theorem hBI_link (ctx : Phase4Ctx) :
    IsLinkedBag ctx.I.G_cap ctx.I.Ω.toFinset ctx.B_I 4 :=
  (ctx.D.disk_bag_transport ctx.hD ctx.hBG).2.2.1

private theorem hBI_4 (ctx : Phase4Ctx) :
    ∀ U : Finset ℕ, U.Nonempty → U ⊆ ctx.B_I → Disjoint U ctx.I.Ω.toFinset →
      4 ≤ (torsoNbrs ctx.I.G_cap ctx.B_I U).card :=
  (ctx.D.disk_bag_transport ctx.hD ctx.hBG).2.2.2.1

private theorem htorso_iff (ctx : Phase4Ctx) :
    ∀ u ∈ ctx.B_I, ∀ v ∈ ctx.B_I,
      (setTorso ctx.D.G_cap_algo ctx.B_cap).Adj (ctx.D.psiToAlgo ctx.hD u) (ctx.D.psiToAlgo ctx.hD v) ↔
        (setTorso ctx.I.G_cap ctx.B_I).Adj u v :=
  (ctx.D.disk_bag_transport ctx.hD ctx.hBG).2.2.2.2.2.2

private noncomputable def M_cyl (ctx : Phase4Ctx) : MixedCylinder ctx.I :=
  (build_mixed_cylinder_of_bag ctx.I ctx.B_I ctx.hBI_link ctx.hBI_4).choose

private theorem hM_cyl_B (ctx : Phase4Ctx) : ctx.M_cyl.B_cap = ctx.B_I :=
  (build_mixed_cylinder_of_bag ctx.I ctx.B_I ctx.hBI_link ctx.hBI_4).choose_spec.1

private theorem hM_cyl_cells (ctx : Phase4Ctx) :
    ∀ i : Fin ctx.M_cyl.R_M.cells.length, i.1 ≠ ctx.M_cyl.R_M.center →
      (∀ w ∈ ctx.M_cyl.R_M.cells[i].verts, w ∉ ctx.M_cyl.V_ext →
        ¬ isDummyM ctx.I w →
        omittedCompNbrs ctx.I.G_cap ctx.B_I w = ctx.M_cyl.R_M.cells[i].ports.toFinset) ∧
      (∀ j ∈ ctx.M_cyl.R_M.cells[i].edges, ∃ h : j < ctx.I.M_graph.m,
        ((ctx.I.M_graph.edge ⟨j, h⟩).1 ∉ ctx.M_cyl.V_ext ∧
          omittedCompNbrs ctx.I.G_cap ctx.B_I (ctx.I.M_graph.edge ⟨j, h⟩).1 = ctx.M_cyl.R_M.cells[i].ports.toFinset) ∨
        ((ctx.I.M_graph.edge ⟨j, h⟩).2 ∉ ctx.M_cyl.V_ext ∧
          omittedCompNbrs ctx.I.G_cap ctx.B_I (ctx.I.M_graph.edge ⟨j, h⟩).2 = ctx.M_cyl.R_M.cells[i].ports.toFinset) ∨
        ctx.M_cyl.R_M.cells[i].ports.toFinset = {(ctx.I.M_graph.edge ⟨j, h⟩).1, (ctx.I.M_graph.edge ⟨j, h⟩).2}) :=
  (build_mixed_cylinder_of_bag ctx.I ctx.B_I ctx.hBI_link ctx.hBI_4).choose_spec.2

/-- Any vertex incident to an edge of `G_cap_algo` is not an old private vertex of an exterior
`P_J` piece (such vertices are isolated in `G_cap_algo`). -/
private theorem not_extJ_priv_of_adj (ctx : Phase4Ctx) {v w : ℕ}
    (hadj : ctx.D.G_cap_algo.adj.Adj v w) :
    ¬ (v < ctx.D.J.n ∧ ∃ j : Fin ctx.I.kExt, ∃ x < (ctx.I.PJext j).graph.n,
      ctx.I.A_J.emb ctx.I.extList[j] x = v ∧ v ∉ ctx.I.R) := by
  rintro ⟨hvJ, j, x, hx, hxv, hnotR⟩
  have hact := ctx.D.G_cap_algo_adj_active ctx.hD hadj
  have hadjI := ctx.D.G_cap_algo_adj_psiFromAlgo ctx.hD hadj
  have hv_lt_base : v < ctx.D.baseG := by unfold LiftInputData.baseG; wr_omega
  rw [ctx.D.psiFromAlgo_of_lt_baseG ctx.hD hv_lt_base] at hadjI
  obtain ⟨_, e0, he0_mem, he0_end⟩ := hadj
  obtain ⟨⟨e', t⟩, ht, hfst⟩ := List.mem_map.mp he0_mem
  have hfst' : e' = e0 := hfst
  subst hfst'
  have hArr := ctx.hD.2.2.2.2.2.2.2.2.2.2
  have hnot_eq : ∀ u, u ∈ ctx.D.R → u ≠ v := fun u huR h => hnotR (h ▸ huR)
  have hown_v : ctx.D.ownerVJ.getD v 0 = (ctx.I.extList[j]).1 + 1 :=
    ((hArr.2.2.2.2.2.1 v hvJ).2 ctx.I.extList[j]).mpr ⟨hnotR, x, hx, hxv⟩
  have hext_flag : ctx.D.extFlag (ctx.I.extList[j]).1 = true :=
    (ctx.D.extFlag_eq_true_iff ctx.hD ctx.I.extList[j]).mpr ((ctx.I.mem_extList_iff _).mp (List.getElem_mem j.2))
  unfold LiftInputData.capEdgesTagged at ht
  rcases List.mem_append.mp ht with h12 | haux
  · rcases List.mem_append.mp h12 with h1 | h2
    · unfold LiftInputData.capKeepJTagged at h1
      obtain ⟨eJ, heJ_mem, heJ_eq⟩ := List.mem_filterMap.mp h1
      rw [List.mem_range] at heJ_mem
      dsimp only at heJ_eq
      by_cases hcond : eJ ∉ ctx.D.cH.edges ∧ (ctx.D.ownerEJ.getD eJ 0 = 0 ∨ ctx.D.extFlag (ctx.D.ownerEJ.getD eJ 0 - 1) = false)
      · have hdec := decide_eq_true hcond
        simp only [hdec, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heJ_eq
        have heq_e : ctx.D.J.edges.getD eJ (0, 0) = e' := heJ_eq.1
        rw [List.getD_eq_getElem _ _ heJ_mem] at heq_e
        have hv_end : (ctx.D.J.edge ⟨eJ, heJ_mem⟩).1 = v ∨ (ctx.D.J.edge ⟨eJ, heJ_mem⟩).2 = v := by
          change (ctx.D.J.edges[eJ]'heJ_mem).1 = v ∨ (ctx.D.J.edges[eJ]'heJ_mem).2 = v
          rw [heq_e]; rcases he0_end with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hcond.2 with h0 | hrem_f
        · obtain ⟨b, hb⟩ := ((hArr.2.2.2.2.2.2.2.2.2.1 ⟨eJ, heJ_mem⟩).1).mp h0
          have hbase_e : ctx.D.J.edge ⟨eJ, heJ_mem⟩ = ctx.D.base.edge b := by
            rw [← hb]; exact ctx.D.A_J.baseEdge_eq b
          have hR_b := ctx.D.A_J.base_edges_in_R _ (List.getElem_mem b.2)
          rw [hbase_e] at hv_end
          rcases hv_end with h1 | h2
          · exact hnotR (h1 ▸ hR_b.1)
          · exact hnotR (h2 ▸ hR_b.2)
        · have hown_pos : 0 < ctx.D.ownerEJ.getD eJ 0 := by
            by_contra h0; have : ctx.D.ownerEJ.getD eJ 0 = 0 := by wr_omega
            have h0' := this
            obtain ⟨b, hb⟩ := ((hArr.2.2.2.2.2.2.2.2.2.1 ⟨eJ, heJ_mem⟩).1).mp h0'
            have hbase_e : ctx.D.J.edge ⟨eJ, heJ_mem⟩ = ctx.D.base.edge b := by rw [← hb]; exact ctx.D.A_J.baseEdge_eq b
            have hR_b := ctx.D.A_J.base_edges_in_R _ (List.getElem_mem b.2)
            rw [hbase_e] at hv_end
            rcases hv_end with h1 | h2
            · exact hnotR (h1 ▸ hR_b.1)
            · exact hnotR (h2 ▸ hR_b.2)
          rcases ctx.D.A_J.edge_cover ⟨eJ, heJ_mem⟩ with ⟨b, hb⟩ | ⟨i, f, hf⟩
          · have hbase_e : ctx.D.J.edge ⟨eJ, heJ_mem⟩ = ctx.D.base.edge b := by rw [← hb]; exact ctx.D.A_J.baseEdge_eq b
            have hR_b := ctx.D.A_J.base_edges_in_R _ (List.getElem_mem b.2)
            rw [hbase_e] at hv_end
            rcases hv_end with h1 | h2
            · exact hnotR (h1 ▸ hR_b.1)
            · exact hnotR (h2 ▸ hR_b.2)
          · have hown_e : ctx.D.ownerEJ.getD eJ 0 = i.1 + 1 := ((hArr.2.2.2.2.2.2.2.2.2.1 ⟨eJ, heJ_mem⟩).2 i).mpr ⟨f, hf⟩
            have hp_e : ctx.D.J.edge ⟨eJ, heJ_mem⟩ =
                (ctx.D.A_J.emb i ((ctx.D.P_J i).graph.edge f).1, ctx.D.A_J.emb i ((ctx.D.P_J i).graph.edge f).2) := by
              rw [← hf]; exact ctx.D.A_J.pieceEdge_eq i f
            have hfv := (ctx.D.P_J i).valid _ (List.getElem_mem f.2)
            rw [hp_e] at hv_end
            have hi_eq : i = ctx.I.extList[j] := by
              by_contra hne
              rcases hv_end with h1 | h2
              · exact hnotR (h1 ▸ ctx.D.A_J.private_disjoint i ctx.I.extList[j] hne _ hfv.1 x hx (h1.trans hxv.symm))
              · exact hnotR (h2 ▸ ctx.D.A_J.private_disjoint i ctx.I.extList[j] hne _ hfv.2 x hx (h2.trans hxv.symm))
            rw [hown_e, Nat.add_sub_cancel, hi_eq, hext_flag] at hrem_f; cases hrem_f
      · have hdec := decide_eq_false hcond
        simp only [hdec, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at heJ_eq
    · unfold LiftInputData.capExtGTagged at h2
      obtain ⟨eG, heG_mem, heG_eq⟩ := List.mem_filterMap.mp h2
      rw [List.mem_range] at heG_mem
      dsimp only at heG_eq
      by_cases hcond : 0 < ctx.D.ownerEG.getD eG 0 ∧ ctx.D.extFlag (ctx.D.ownerEG.getD eG 0 - 1) = true
      · have hdec := decide_eq_true hcond
        simp only [hdec, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heG_eq
        have hfst_g := heG_eq.1
        rw [List.getD_eq_getElem _ _ heG_mem] at hfst_g
        have he'G := ctx.hD.1.1 _ (List.getElem_mem heG_mem); dsimp only at he'G
        have hfrom_v : ∀ u < ctx.D.G.n, ctx.D.fromG u = v → False := fun u hu hfu => by
          unfold LiftInputData.fromG at hfu
          split_ifs at hfu with h0
          · exact hnotR (hfu ▸ ((hArr.2.2.2.1 u hu).1).mp h0)
          · unfold LiftInputData.baseG at hfu; wr_omega
        rw [← hfst_g] at he0_end
        rcases he0_end with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hfrom_v _ he'G.1 h1
        · exact hfrom_v _ he'G.2 h2
      · have hdec := decide_eq_false hcond
        simp only [hdec, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at heG_eq
  · obtain ⟨e'', he'', heq⟩ := List.mem_map.mp haux
    have hfst'' : e'' = e' := congrArg Prod.fst heq
    rw [← hfst''] at he0_end
    unfold LiftInputData.capAuxEdges at he''
    have hmC := ctx.hC4; have hΩ4 := ctx.hΩ4
    have hC_in_R : ∀ c ∈ ctx.D.C, c ∈ ctx.D.R ∨ ¬ (c < ctx.D.J.n ∧ ∃ j : Fin ctx.I.kExt, ∃ x < (ctx.I.PJext j).graph.n,
        ctx.I.A_J.emb ctx.I.extList[j] x = c ∧ c ∉ ctx.I.R) := by
      intro c hc
      right; rintro ⟨_, j', x', hx', hx'c, hnr'⟩
      have hext_j' := (ctx.I.mem_extList_iff _).mp (List.getElem_mem j'.2)
      have hcH_mem : c ∈ ctx.I.cH.verts := (ctx.I.hRJ_rend.2.2.2.2.1 _ ctx.I.cH_mem).2.1 c (by
        change c ∈ ctx.I.C; rw [← ctx.D.C_eq ctx.hD]; exact hc)
      have hp := (hext_j'.2 x' hx' (hx'c.symm ▸ hcH_mem)).1
      exact hnr' (hx'c ▸ ctx.I.A_J.ports_subset _ hp)
    rcases List.mem_append.mp he'' with h1234 | hsp2
    · rcases List.mem_append.mp h1234 with h123 | hsp1
      · rcases List.mem_append.mp h123 with h12 | hrim
        · rcases List.mem_append.mp h12 with hΩe | hCe
          · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hΩe
            rw [List.mem_range] at hr; rw [← hre] at he0_end
            rcases he0_end with ⟨h1, _⟩ | ⟨_, h2⟩
            · dsimp only at h1; rw [List.getD_eq_getElem _ _ hr] at h1
              exact hnotR (h1 ▸ ctx.hD.2.2.1 (List.mem_toFinset.mpr (List.getElem_mem hr)))
            · dsimp only at h2
              have hmr := Nat.mod_lt (r + 1) (by wr_omega : 0 < ctx.D.Ω.length)
              rw [List.getD_eq_getElem _ _ hmr] at h2
              exact hnotR (h2 ▸ ctx.hD.2.2.1 (List.mem_toFinset.mpr (List.getElem_mem hmr)))
          · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hCe
            rw [List.mem_range] at hr; rw [← hre] at he0_end
            rcases he0_end with ⟨h1, _⟩ | ⟨_, h2⟩
            · dsimp only at h1; rw [List.getD_eq_getElem _ _ hr] at h1
              rcases hC_in_R _ (List.getElem_mem hr) with hR | hno
              · exact hnotR (h1 ▸ hR)
              · exact hno (h1 ▸ ⟨hvJ, j, x, hx, hxv, hnotR⟩)
            · dsimp only at h2
              have hmr : (r + 1) % ctx.D.mC < ctx.D.C.length := Nat.mod_lt _ (by wr_omega)
              rw [List.getD_eq_getElem _ _ hmr] at h2
              rcases hC_in_R _ (List.getElem_mem hmr) with hR | hno
              · exact hnotR (h2 ▸ hR)
              · exact hno (h2 ▸ ⟨hvJ, j, x, hx, hxv, hnotR⟩)
        · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hrim
          rw [List.mem_range] at hr; rw [← hre] at he0_end
          rcases he0_end with ⟨h1, _⟩ | ⟨_, h2⟩ <;> dsimp only at * <;> wr_omega
      · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hsp1
        rw [List.mem_range] at hr; rw [← hre] at he0_end
        rcases he0_end with ⟨h1, _⟩ | ⟨_, h2⟩
        · dsimp only at h1; wr_omega
        · dsimp only at h2; rw [List.getD_eq_getElem _ _ hr] at h2
          rcases hC_in_R _ (List.getElem_mem hr) with hR | hno
          · exact hnotR (h2 ▸ hR)
          · exact hno (h2 ▸ ⟨hvJ, j, x, hx, hxv, hnotR⟩)
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hsp2
      rw [List.mem_range] at hr; rw [← hre] at he0_end
      rcases he0_end with ⟨h1, _⟩ | ⟨_, h2⟩
      · dsimp only at h1; wr_omega
      · dsimp only at h2
        have hmr : (r + 1) % ctx.D.mC < ctx.D.C.length := Nat.mod_lt _ (by wr_omega)
        rw [List.getD_eq_getElem _ _ hmr] at h2
        rcases hC_in_R _ (List.getElem_mem hmr) with hR | hno
        · exact hnotR (h2 ▸ hR)
        · exact hno (h2 ▸ ⟨hvJ, j, x, hx, hxv, hnotR⟩)

/-- Every vertex in `B_cap` is not an old private vertex of an exterior `P_J` piece. -/
private theorem not_extJ_priv_of_mem_B (ctx : Phase4Ctx) {v : ℕ} (hvB : v ∈ ctx.B_cap) :
    ¬ (v < ctx.D.J.n ∧ ∃ j : Fin ctx.I.kExt, ∃ x < (ctx.I.PJext j).graph.n,
      ctx.I.A_J.emb ctx.I.extList[j] x = v ∧ v ∉ ctx.I.R) := by
  rintro hpriv
  have hv_ltJ : v < ctx.D.J.n := hpriv.1
  have hv_lt : v < ctx.D.baseG := by unfold LiftInputData.baseG; wr_omega
  have hv_BI : v ∈ ctx.B_I := by
    rw [← ctx.D.psiFromAlgo_of_lt_baseG ctx.hD hv_lt]; exact Finset.mem_image_of_mem _ hvB
  have hv_nC' : v ∉ ctx.I.C' := fun h => by
    have := (ctx.I.mem_C'_iff.mp h).1; change ctx.D.J.n ≤ v at this; wr_omega
  have hv_Vext : v ∈ ctx.M_cyl.B_cap \ ctx.I.C'.toFinset := by
    rw [ctx.hM_cyl_B]; exact Finset.mem_sdiff.mpr ⟨hv_BI, by simp [hv_nC']⟩
  exact (ctx.M_cyl.hV_ext_non_dummy v hv_Vext).2 hpriv

/-- Exact characterization of good (non-remaining, non-`C'`, non-extJ-private) active vertices of
`G_cap_algo`: they are either in `R` (where `psiFromAlgo` and `D.toG` are the identity) or shifted
exterior `P_G` private vertices `baseG + A_G.emb extList[j] x` (where `D.toG v = toG I (psiFromAlgo v)`). -/
private theorem good_vert_spec (ctx : Phase4Ctx) {v : ℕ}
    (hv_act : ctx.D.IsActiveAlgoVert ctx.hD v)
    (hv_nrem : ctx.D.isRemVAlgo v = false)
    (hv_nC' : ¬ (ctx.D.J.n ≤ v ∧ v < ctx.D.baseG))
    (hv_nextJ : ¬ (v < ctx.D.J.n ∧ ∃ j : Fin ctx.I.kExt, ∃ x < (ctx.I.PJext j).graph.n,
      ctx.I.A_J.emb ctx.I.extList[j] x = v ∧ v ∉ ctx.I.R)) :
    let u := ctx.D.psiFromAlgo ctx.hD v
    u < ctx.I.M_graph.n ∧
    (u ∈ ctx.I.R ∨ (ctx.I.C_M_graph.n ≤ u ∧ u < ctx.I.M_graph.n)) ∧
    ctx.D.toG v = toG ctx.I u ∧
    ctx.D.toG v < ctx.D.G.n ∧
    ¬ isDummyM ctx.I u ∧
    (∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i → u ∉ remVerts ctx.I i) ∧
    (v ∈ ctx.D.R ∨ (ctx.D.baseG ≤ v ∧ ∃ j : Fin ctx.I.kExt, ∃ x < (ctx.I.PGext j).graph.n,
      ctx.D.baseG + ctx.D.A_G.emb ctx.I.extList[j] x = v ∧ ctx.D.A_G.emb ctx.I.extList[j] x ∉ ctx.D.R)) := by
  classical
  have hArr := ctx.hD.2.2.2.2.2.2.2.2.2.2
  have hv_rem_iff := ctx.D.isRemVAlgo_eq_true_iff ctx.hD v
  rcases hv_act with hv_lt_base | ⟨hge, hlt, j, x, hx, hxv, hnotR⟩
  · have hvJ : v < ctx.D.J.n := by
      by_contra hgeJ; exact hv_nC' ⟨by wr_omega, hv_lt_base⟩
    have hvR : v ∈ ctx.D.R := by
      by_contra hnotR
      rcases ctx.D.A_J.vert_cover v hvJ with hR | ⟨i, x, hx, hxv⟩
      · exact hnotR hR
      · by_cases hext : ctx.I.IsExteriorPiece i
        · obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp ((ctx.I.mem_extList_iff i).mpr hext)
          exact hv_nextJ ⟨hvJ, ⟨j, hj⟩, x, by change x < (ctx.D.P_J ctx.I.extList[j]).graph.n; rw [hji]; exact hx,
            by change ctx.D.A_J.emb ctx.I.extList[j] x = v; rw [hji]; exact hxv, hnotR⟩
        · have hrem_t : ctx.D.isRemVAlgo v = true := hv_rem_iff.mpr ⟨i, hext, x, hx, hxv⟩
          rw [hv_nrem] at hrem_t; cases hrem_t
    have hu_eq : ctx.D.psiFromAlgo ctx.hD v = v := ctx.D.psiFromAlgo_of_lt_baseG ctx.hD hv_lt_base
    have hv_lt_M : v < ctx.I.M_graph.n := by
      rw [← ctx.I.G_cap_n_eq_M_graph_n]
      have h1 := ctx.D.psiFromAlgo_lt_G_cap ctx.hD (Or.inl hv_lt_base)
      rwa [hu_eq] at h1
    have htoG_v : ctx.D.toG v = v := by unfold LiftInputData.toG; simp [hvJ]
    have hlift_v : toG ctx.I v = v := toG_of_mem_R ctx.I hvR
    have hnd : ¬ isDummyM ctx.I v := by
      rintro (hC' | ⟨_, _, _, _, _, hnr⟩)
      · have := (ctx.I.mem_C'_iff.mp hC').1; change ctx.D.J.n ≤ v at this; wr_omega
      · exact hnr hvR
    have hnrem_I : ∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i → v ∉ remVerts ctx.I i := fun i hrem hrv => by
      have hrem_t : ctx.D.isRemVAlgo v = true := hv_rem_iff.mpr ⟨i, hrem, hrv⟩
      rw [hv_nrem] at hrem_t; cases hrem_t
    refine ⟨hu_eq.symm ▸ hv_lt_M, Or.inl (hu_eq.symm ▸ hvR), by rw [hu_eq, htoG_v, hlift_v],
      by rw [htoG_v]; exact ctx.D.A_G.R_lt v hvR, hu_eq.symm ▸ hnd,
      fun i hrem => hu_eq.symm ▸ hnrem_I i hrem, Or.inl hvR⟩
  · -- Shifted exterior `P_G` private vertex `v = baseG + A_G.emb extList[j] x`!
    wr_set w := ctx.D.A_G.emb ctx.I.extList[j] x
    have hv_eq : ctx.D.baseG + w = v := by wr_omega
    have hw_notR : w ∉ ctx.D.R := by rwa [show w = v - ctx.D.baseG from hxv]
    have hw_lt : w < ctx.D.G.n := ctx.D.A_G.emb_lt _ x hx
    have hnotP : ¬ ∃ p ∈ ctx.I.portsExt j, (ctx.I.PGext j).portVert p = x := by
      rintro ⟨p, hp, rfl⟩
      have hR : ctx.D.A_G.emb ctx.I.extList[j] ((ctx.I.PGext j).portVert p) ∈ ctx.D.R := by
        change ctx.D.A_G.emb ctx.I.extList[j] ((ctx.D.P_G ctx.I.extList[j]).portVert p) ∈ ctx.D.R
        rw [ctx.D.A_G.emb_port _ p hp]; exact ctx.D.A_G.ports_subset _ hp
      exact hw_notR hR
    have hfromG_w : ctx.D.fromG w = v := by
      unfold LiftInputData.fromG
      have hne0 : ctx.D.ownerVG.getD w 0 ≠ 0 := fun h0 => hw_notR (((hArr.2.2.2.1 w hw_lt).1).mp h0)
      simp only [hne0, ↓reduceIte]; exact hv_eq
    have hu_eq : ctx.D.psiFromAlgo ctx.hD v = assembleEmb ctx.I.C_cap_graph ctx.I.portsExt ctx.I.PGext j x := by
      rw [← hfromG_w]; exact ctx.D.psiFromAlgo_fromG_ext ctx.hD j hx
    have hu_eq_M : assembleEmb ctx.I.C_cap_graph ctx.I.portsExt ctx.I.PGext j x =
        assembleEmb ctx.I.C_M_graph ctx.I.portsExt ctx.I.PGext j x := by
      rw [assembleEmb_priv j hnotP, assembleEmb_priv j hnotP]
      unfold assembleOffset; rfl
    have hu_ge : ctx.I.C_M_graph.n ≤ ctx.D.psiFromAlgo ctx.hD v := by
      rw [hu_eq, hu_eq_M, assembleEmb_priv j hnotP]; unfold assembleOffset; wr_omega
    have hu_lt : ctx.D.psiFromAlgo ctx.hD v < ctx.I.M_graph.n := by
      rw [hu_eq, hu_eq_M]; exact assembleEmb_lt ctx.I.portsExt_subset_M j hx
    have htoG_v : ctx.D.toG v = w := by
      unfold LiftInputData.toG
      have hgeJ : ¬ (v < ctx.D.J.n) := by unfold LiftInputData.baseG at hge; wr_omega
      simp only [hgeJ, ↓reduceIte]; exact hxv.symm
    have hlift_u : toG ctx.I (ctx.D.psiFromAlgo ctx.hD v) = w := by
      rw [hu_eq, hu_eq_M]; exact toG_assembleEmb ctx.I j hx
    have hnd : ¬ isDummyM ctx.I (ctx.D.psiFromAlgo ctx.hD v) := by
      have hIJ : ctx.I.J.n = ctx.D.J.n := rfl
      have hIC : ctx.I.C.length = ctx.D.mC := by
        change ctx.I.C.length = ctx.D.C.length; rw [ctx.D.C_eq ctx.hD]
      have hCM : ctx.I.C_M_graph.n = ctx.D.J.n + ctx.D.mC := by
        change ctx.I.J.n + ctx.I.C.length = ctx.D.J.n + ctx.D.mC; wr_omega
      rintro (hC' | ⟨hltJ, _⟩)
      · have := (ctx.I.mem_C'_iff.mp hC').2; wr_omega
      · wr_omega
    have hnrem_I : ∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i → ctx.D.psiFromAlgo ctx.hD v ∉ remVerts ctx.I i := by
      intro i _ ⟨y, hy, hyu⟩
      have hylt : ctx.I.A_J.emb i y < ctx.D.J.n := ctx.D.A_J.emb_lt i y hy
      have hCM : ctx.I.C_M_graph.n = ctx.D.J.n + ctx.D.mC := by
        change ctx.I.J.n + ctx.I.C.length = ctx.D.J.n + ctx.D.mC
        have hIC : ctx.I.C.length = ctx.D.C.length := by rw [ctx.D.C_eq ctx.hD]
        change ctx.D.J.n + ctx.I.C.length = ctx.D.J.n + ctx.D.C.length; wr_omega
      wr_omega
    refine ⟨hu_lt, Or.inr ⟨hu_ge, hu_lt⟩, by rw [htoG_v, hlift_u], by rw [htoG_v]; exact hw_lt,
      hnd, hnrem_I, Or.inr ⟨hge, j, x, hx, hv_eq, hw_notR⟩⟩

/-- Every `capKind ∈ {0, 2}` edge `e` of `G_cap_algo` corresponds to a unique `G`-edge
`eG := capOrig[e] < D.G.m` whose endpoints are `D.toG` of `G_cap_algo.edge e`, and also to a
non-remaining edge of `I.M_graph` with `toGEdgeIdx I eM = eG`! -/
private theorem capEdge_kind02_spec (ctx : Phase4Ctx) {e : ℕ} (he : e < ctx.D.G_cap_algo.m)
    (hk : ctx.D.capKind.getD e 0 = 0 ∨ ctx.D.capKind.getD e 0 = 2) :
    let eG := ctx.D.capOrig.getD e 0
    let uv := ctx.D.G_cap_algo.edge ⟨e, he⟩
    ∃ heG : eG < ctx.D.G.m,
      ctx.D.G.edge ⟨eG, heG⟩ = (ctx.D.toG uv.1, ctx.D.toG uv.2) ∧
      (∃ eM : Fin ctx.I.M_graph.m,
        (∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i → ¬ isRemEdgeM ctx.I i eM.1) ∧
        toGEdgeIdx ctx.I eM.1 = eG ∧
        ctx.I.M_graph.edge eM = (ctx.D.psiFromAlgo ctx.hD uv.1, ctx.D.psiFromAlgo ctx.hD uv.2)) := by
  classical
  have hArr := ctx.hD.2.2.2.2.2.2.2.2.2.2
  have hlen_t : ctx.D.capEdgesTagged.length = ctx.D.G_cap_algo.m := by
    change ctx.D.capEdgesTagged.length = (ctx.D.capEdgesTagged.map Prod.fst).length
    rw [List.length_map]
  have he_t : e < ctx.D.capEdgesTagged.length := hlen_t.symm ▸ he
  wr_set tag := ctx.D.capEdgesTagged[e]'he_t
  have hkind_eq : ctx.D.capKind.getD e 0 = tag.2.1 := by
    unfold LiftInputData.capKind
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact he_t), List.getElem_map]
  have horig_eq : ctx.D.capOrig.getD e 0 = tag.2.2 := by
    unfold LiftInputData.capOrig
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact he_t), List.getElem_map]
  have hedge_eq : ctx.D.G_cap_algo.edge ⟨e, he⟩ = tag.1 := by
    change (ctx.D.capEdgesTagged.map Prod.fst)[e]'(by rw [List.length_map]; exact he_t) = tag.1
    exact List.getElem_map Prod.fst
  have htag_mem : tag ∈ ctx.D.capEdgesTagged := List.getElem_mem he_t
  unfold LiftInputData.capEdgesTagged at htag_mem
  -- Helper: once we know `eG < D.G.m` is not a remaining `P_G` edge and matches `G.edge` and `toG / psiFromAlgo`,
  -- `toGEdgeIdx_surj` + `toGEdgeIdx_spec` immediately produces `eM`!
  have hbuild_eM : ∀ (eG : ℕ) (heG : eG < ctx.D.G.m),
      ctx.D.capOrig.getD e 0 = eG →
      ctx.D.G.edge ⟨eG, heG⟩ = (ctx.D.toG (ctx.D.G_cap_algo.edge ⟨e, he⟩).1,
        ctx.D.toG (ctx.D.G_cap_algo.edge ⟨e, he⟩).2) →
      (∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i → ∀ f : Fin (ctx.I.P_G i).graph.m,
        ctx.I.A_G.pieceEdge i f ≠ ⟨eG, heG⟩) →
      (nonRemNonDummy ctx.I (ctx.D.psiFromAlgo ctx.hD (ctx.D.G_cap_algo.edge ⟨e, he⟩).1) ∧
       toG ctx.I (ctx.D.psiFromAlgo ctx.hD (ctx.D.G_cap_algo.edge ⟨e, he⟩).1) =
         ctx.D.toG (ctx.D.G_cap_algo.edge ⟨e, he⟩).1) →
      (nonRemNonDummy ctx.I (ctx.D.psiFromAlgo ctx.hD (ctx.D.G_cap_algo.edge ⟨e, he⟩).2) ∧
       toG ctx.I (ctx.D.psiFromAlgo ctx.hD (ctx.D.G_cap_algo.edge ⟨e, he⟩).2) =
         ctx.D.toG (ctx.D.G_cap_algo.edge ⟨e, he⟩).2) →
      ∃ heG' : ctx.D.capOrig.getD e 0 < ctx.D.G.m,
        ctx.D.G.edge ⟨ctx.D.capOrig.getD e 0, heG'⟩ =
          (ctx.D.toG (ctx.D.G_cap_algo.edge ⟨e, he⟩).1, ctx.D.toG (ctx.D.G_cap_algo.edge ⟨e, he⟩).2) ∧
        (∃ eM : Fin ctx.I.M_graph.m,
          (∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i → ¬ isRemEdgeM ctx.I i eM.1) ∧
          toGEdgeIdx ctx.I eM.1 = ctx.D.capOrig.getD e 0 ∧
          ctx.I.M_graph.edge eM =
            (ctx.D.psiFromAlgo ctx.hD (ctx.D.G_cap_algo.edge ⟨e, he⟩).1,
             ctx.D.psiFromAlgo ctx.hD (ctx.D.G_cap_algo.edge ⟨e, he⟩).2)) := by
    intro eG heG horig_eG hGed hnot_rem ⟨h1_nrd, h1_toG⟩ ⟨h2_nrd, h2_toG⟩
    subst horig_eG
    obtain ⟨eM, heM_nrem, heM_idx⟩ := toGEdgeIdx_surj ctx.I ⟨ctx.D.capOrig.getD e 0, heG⟩ hnot_rem
    obtain ⟨hlt', hM1_nrd, hM2_nrd, hM_ed, _⟩ := toGEdgeIdx_spec ctx.I heM_nrem
    have hfin : (⟨toGEdgeIdx ctx.I eM.1, hlt'⟩ : Fin ctx.I.G.m) = ⟨ctx.D.capOrig.getD e 0, heG⟩ := Fin.ext heM_idx
    rw [hfin] at hM_ed
    have hp_eq : (toG ctx.I (ctx.I.M_graph.edge eM).1, toG ctx.I (ctx.I.M_graph.edge eM).2) =
        (toG ctx.I (ctx.D.psiFromAlgo ctx.hD (ctx.D.G_cap_algo.edge ⟨e, he⟩).1),
         toG ctx.I (ctx.D.psiFromAlgo ctx.hD (ctx.D.G_cap_algo.edge ⟨e, he⟩).2)) := by
      rw [← hM_ed]; change ctx.D.G.edge ⟨ctx.D.capOrig.getD e 0, heG⟩ = _; rw [hGed, h1_toG, h2_toG]
    have htoG_inj : ∀ {x y : ℕ}, nonRemNonDummy ctx.I x → nonRemNonDummy ctx.I y →
        toG ctx.I x = toG ctx.I y → x = y := by
      intro x y hx hy hxy
      rcases hx with hxR | ⟨hx1, hx2⟩ <;> rcases hy with hyR | ⟨hy1, hy2⟩
      · rw [toG_of_mem_R ctx.I hxR, toG_of_mem_R ctx.I hyR] at hxy; exact hxy
      · exfalso
        let hA := assemble_assembly ctx.I.C_M_graph_isValid ctx.I.portsExt ctx.I.PGext ctx.I.portsExt_subset_M
        rcases hA.vert_cover y hy2 with hctx | ⟨j, z, hz, rfl⟩
        · change y ∈ Finset.range ctx.I.C_M_graph.n at hctx; rw [Finset.mem_range] at hctx; wr_omega
        · dsimp only [hA, assemble_assembly] at hxy hy1 ⊢
          rw [toG_of_mem_R ctx.I hxR, toG_assembleEmb ctx.I j hz] at hxy
          obtain ⟨p, hp, rfl⟩ := (ctx.I.A_G.emb_mem_R _ z hz).mp (hxy ▸ hxR)
          have hp' : p ∈ ctx.I.portsExt j := hp
          change ctx.I.C_M_graph.n ≤ assembleEmb ctx.I.C_M_graph ctx.I.portsExt ctx.I.PGext j ((ctx.I.PGext j).portVert p) at hy1
          rw [assembleEmb_port j hp'] at hy1
          have := ctx.I.A_J.R_lt p (ctx.I.A_G.ports_subset _ hp)
          change ctx.I.J.n + ctx.I.C.length ≤ p at hy1; wr_omega
      · exfalso
        let hA := assemble_assembly ctx.I.C_M_graph_isValid ctx.I.portsExt ctx.I.PGext ctx.I.portsExt_subset_M
        rcases hA.vert_cover x hx2 with hctx | ⟨j, z, hz, rfl⟩
        · change x ∈ Finset.range ctx.I.C_M_graph.n at hctx; rw [Finset.mem_range] at hctx; wr_omega
        · dsimp only [hA, assemble_assembly] at hxy hx1 ⊢
          rw [toG_of_mem_R ctx.I hyR, toG_assembleEmb ctx.I j hz] at hxy
          obtain ⟨p, hp, rfl⟩ := (ctx.I.A_G.emb_mem_R _ z hz).mp (hxy.symm ▸ hyR)
          have hp' : p ∈ ctx.I.portsExt j := hp
          change ctx.I.C_M_graph.n ≤ assembleEmb ctx.I.C_M_graph ctx.I.portsExt ctx.I.PGext j ((ctx.I.PGext j).portVert p) at hx1
          rw [assembleEmb_port j hp'] at hx1
          have := ctx.I.A_J.R_lt p (ctx.I.A_G.ports_subset _ hp)
          change ctx.I.J.n + ctx.I.C.length ≤ p at hx1; wr_omega
      · let hA := assemble_assembly ctx.I.C_M_graph_isValid ctx.I.portsExt ctx.I.PGext ctx.I.portsExt_subset_M
        rcases hA.vert_cover x hx2 with hctx | ⟨j1, z1, hz1, rfl⟩
        · change x ∈ Finset.range ctx.I.C_M_graph.n at hctx; rw [Finset.mem_range] at hctx; wr_omega
        · rcases hA.vert_cover y hy2 with hctx | ⟨j2, z2, hz2, rfl⟩
          · change y ∈ Finset.range ctx.I.C_M_graph.n at hctx; rw [Finset.mem_range] at hctx; wr_omega
          · dsimp only [hA, assemble_assembly] at hxy hx1 hy1 ⊢
            rw [toG_assembleEmb ctx.I j1 hz1, toG_assembleEmb ctx.I j2 hz2] at hxy
            have hnotR1 : ctx.I.A_G.emb ctx.I.extList[j1] z1 ∉ ctx.I.R := fun hR => by
              obtain ⟨p, hp, rfl⟩ := (ctx.I.A_G.emb_mem_R _ z1 hz1).mp hR
              have hp' : p ∈ ctx.I.portsExt j1 := hp
              change ctx.I.C_M_graph.n ≤ assembleEmb ctx.I.C_M_graph ctx.I.portsExt ctx.I.PGext j1 ((ctx.I.PGext j1).portVert p) at hx1
              rw [assembleEmb_port j1 hp'] at hx1
              have := ctx.I.A_J.R_lt p (ctx.I.A_G.ports_subset _ hp)
              change ctx.I.J.n + ctx.I.C.length ≤ p at hx1; wr_omega
            have hj12 : j1 = j2 := by
              by_contra hne
              exact hnotR1 (ctx.I.A_G.private_disjoint _ _ (fun h => hne (ctx.I.extList_inj h)) z1 hz1 z2 hz2 hxy)
            subst hj12
            rw [ctx.I.A_G.emb_inj _ hz1 hz2 hxy]
    exact ⟨heG, hGed, eM, heM_nrem, heM_idx, Prod.ext
      (htoG_inj hM1_nrd h1_nrd (congrArg Prod.fst hp_eq))
      (htoG_inj hM2_nrd h2_nrd (congrArg Prod.snd hp_eq))⟩
  rcases List.mem_append.mp htag_mem with h12 | haux
  · rcases List.mem_append.mp h12 with h1 | h2
    · -- Base edge (`kind = 0`) from `capKeepJTagged`:
      unfold LiftInputData.capKeepJTagged at h1
      obtain ⟨eJ, heJ_mem, heJ_eq⟩ := List.mem_filterMap.mp h1
      rw [List.mem_range] at heJ_mem; dsimp only at heJ_eq
      by_cases hcond : eJ ∉ ctx.D.cH.edges ∧ (ctx.D.ownerEJ.getD eJ 0 = 0 ∨ ctx.D.extFlag (ctx.D.ownerEJ.getD eJ 0 - 1) = false)
      · have hdec := decide_eq_true hcond
        simp only [hdec, ↓reduceIte, Option.some.injEq] at heJ_eq
        have hkind_t : tag.2.1 = if ctx.D.ownerEJ.getD eJ 0 = 0 then 0 else 1 := (congrArg (fun x => x.2.1) heJ_eq).symm
        have how0 : ctx.D.ownerEJ.getD eJ 0 = 0 := by
          rw [hkind_eq, hkind_t] at hk; split_ifs at hk with h0
          · exact h0
          · rcases hk with h | h <;> cases h
        have horig_t : tag.2.2 = ctx.D.baseJtoG.getD eJ 0 := by
          have := (congrArg (fun x => x.2.2) heJ_eq).symm
          simp only [how0, ↓reduceIte] at this; exact this
        have huv_t : tag.1 = ctx.D.J.edges.getD eJ (0, 0) := (congrArg Prod.fst heJ_eq).symm
        obtain ⟨b, hb⟩ := ((hArr.2.2.2.2.2.2.2.2.2.1 ⟨eJ, heJ_mem⟩).1).mp how0
        have hb_val : (ctx.D.A_J.baseEdge b).1 = eJ := congrArg Fin.val hb
        have heG_eq : ctx.D.capOrig.getD e 0 = (ctx.D.A_G.baseEdge b).1 := by
          rw [horig_eq, horig_t, ← hb_val]; exact hArr.2.2.2.2.2.2.2.2.2.2.2 b
        have huv_eq : ctx.D.G_cap_algo.edge ⟨e, he⟩ = ctx.D.base.edge b := by
          rw [hedge_eq, huv_t, List.getD_eq_getElem _ _ heJ_mem]
          change ctx.D.J.edge ⟨eJ, heJ_mem⟩ = ctx.D.base.edge b
          rw [← hb]; exact ctx.D.A_J.baseEdge_eq b
        have hR_b := ctx.D.A_J.base_edges_in_R _ (List.getElem_mem b.2)
        have hlt1 : (ctx.D.base.edge b).1 < ctx.D.J.n := ctx.D.A_J.R_lt _ hR_b.1
        have hlt2 : (ctx.D.base.edge b).2 < ctx.D.J.n := ctx.D.A_J.R_lt _ hR_b.2
        have htoG1 : ctx.D.toG (ctx.D.base.edge b).1 = (ctx.D.base.edge b).1 := by unfold LiftInputData.toG; simp [hlt1]
        have htoG2 : ctx.D.toG (ctx.D.base.edge b).2 = (ctx.D.base.edge b).2 := by unfold LiftInputData.toG; simp [hlt2]
        refine hbuild_eM (ctx.D.A_G.baseEdge b).1 (ctx.D.A_G.baseEdge b).2 heG_eq ?_ ?_ ?_ ?_
        · rw [ctx.D.A_G.baseEdge_eq, huv_eq, htoG1, htoG2]
        · intro i _ f hf; exact ctx.D.A_G.base_piece_disjoint b i f hf.symm
        · rw [huv_eq, ctx.D.psiFromAlgo_of_lt_baseG ctx.hD (by unfold LiftInputData.baseG; wr_omega)]
          exact ⟨Or.inl hR_b.1, (toG_of_mem_R ctx.I hR_b.1).trans htoG1.symm⟩
        · rw [huv_eq, ctx.D.psiFromAlgo_of_lt_baseG ctx.hD (by unfold LiftInputData.baseG; wr_omega)]
          exact ⟨Or.inl hR_b.2, (toG_of_mem_R ctx.I hR_b.2).trans htoG2.symm⟩
      · have hdec := decide_eq_false hcond
        simp only [hdec, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at heJ_eq
    · -- Exterior `P_G` edge (`kind = 2`) from `capExtGTagged`:
      unfold LiftInputData.capExtGTagged at h2
      obtain ⟨eG, heG_mem, heG_eq⟩ := List.mem_filterMap.mp h2
      rw [List.mem_range] at heG_mem; dsimp only at heG_eq
      by_cases hcond : 0 < ctx.D.ownerEG.getD eG 0 ∧ ctx.D.extFlag (ctx.D.ownerEG.getD eG 0 - 1) = true
      · have hdec := decide_eq_true hcond
        simp only [hdec, ↓reduceIte, Option.some.injEq] at heG_eq
        have horig_t : tag.2.2 = eG := (congrArg (fun x => x.2.2) heG_eq).symm
        have huv_t : tag.1 = (ctx.D.fromG (ctx.D.G.edges.getD eG (0, 0)).1,
            ctx.D.fromG (ctx.D.G.edges.getD eG (0, 0)).2) := (congrArg Prod.fst heG_eq).symm
        have heG_eq' : ctx.D.capOrig.getD e 0 = eG := horig_eq.trans horig_t
        have htoG_fromG : ∀ w < ctx.D.G.n, ctx.D.toG (ctx.D.fromG w) = w := fun w hw => by
          unfold LiftInputData.fromG LiftInputData.toG
          by_cases h0 : ctx.D.ownerVG.getD w 0 = 0
          · have hltJ : w < ctx.D.J.n := ctx.D.A_J.R_lt w (((hArr.2.2.2.1 w hw).1).mp h0)
            simp only [h0, hltJ, ↓reduceIte]
          · have hng : ¬ (ctx.D.baseG + w < ctx.D.J.n) := by unfold LiftInputData.baseG; wr_omega
            simp only [h0, hng, ↓reduceIte, Nat.add_sub_cancel_left]
        have he'G := ctx.hD.1.1 _ (List.getElem_mem heG_mem); dsimp only at he'G
        rcases ctx.D.A_G.edge_cover ⟨eG, heG_mem⟩ with ⟨b, hb⟩ | ⟨i, f, hf⟩
        · exfalso
          have h0 : ctx.D.ownerEG.getD eG 0 = 0 := ((hArr.2.2.2.2.2.2.2.1 ⟨eG, heG_mem⟩).1).mpr ⟨b, hb⟩
          have := hcond.1; rw [h0] at this; wr_omega
        · have how_i : ctx.D.ownerEG.getD eG 0 = i.1 + 1 := ((hArr.2.2.2.2.2.2.2.1 ⟨eG, heG_mem⟩).2 i).mpr ⟨f, hf⟩
          have hext_i : ctx.I.IsExteriorPiece i :=
            (ctx.D.extFlag_eq_true_iff ctx.hD i).mp (by have := hcond.2; rwa [how_i, Nat.add_sub_cancel] at this)
          obtain ⟨jIdx, hjIdx, hji⟩ := List.mem_iff_getElem.mp ((ctx.I.mem_extList_iff i).mpr hext_i)
          let j : Fin ctx.I.kExt := ⟨jIdx, hjIdx⟩
          let f' : Fin (ctx.I.PGext j).graph.m := ⟨f.1, by change f.1 < (ctx.D.P_G ctx.I.extList[jIdx]).graph.m; rw [hji]; exact f.2⟩
          have hpiece_eq : ctx.I.A_G.pieceEdge ctx.I.extList[j] f' = ⟨eG, heG_mem⟩ := by
            have hc : ∀ (i1 i2 : Fin ctx.D.k) (f1 : Fin (ctx.D.P_G i1).graph.m) (f2 : Fin (ctx.D.P_G i2).graph.m),
                i1 = i2 → f1.1 = f2.1 → ctx.D.A_G.pieceEdge i1 f1 = ctx.D.A_G.pieceEdge i2 f2 := by
              rintro i1 _ f1 f2 rfl hf12; congr 1; exact Fin.ext hf12
            exact (hc _ _ f' f hji rfl).trans hf
          have hG_pe : ctx.D.G.edges[eG]'heG_mem =
              (ctx.D.A_G.emb ctx.I.extList[j] ((ctx.I.PGext j).graph.edge f').1,
               ctx.D.A_G.emb ctx.I.extList[j] ((ctx.I.PGext j).graph.edge f').2) := by
            change ctx.I.G.edge ⟨eG, heG_mem⟩ = _; rw [← hpiece_eq]; exact ctx.I.A_G.pieceEdge_eq _ _
          have hf'v := (ctx.I.PGext j).valid _ (List.getElem_mem f'.2)
          have hpt_ok : ∀ (x : ℕ) (hx : x < (ctx.I.PGext j).graph.n),
              nonRemNonDummy ctx.I (ctx.D.psiFromAlgo ctx.hD (ctx.D.fromG (ctx.D.A_G.emb ctx.I.extList[j] x))) ∧
              toG ctx.I (ctx.D.psiFromAlgo ctx.hD (ctx.D.fromG (ctx.D.A_G.emb ctx.I.extList[j] x))) =
                ctx.D.toG (ctx.D.fromG (ctx.D.A_G.emb ctx.I.extList[j] x)) := by
            intro x hx
            rw [ctx.D.psiFromAlgo_fromG_ext ctx.hD j hx, htoG_fromG _ (ctx.D.A_G.emb_lt _ x hx)]
            have hasm_eq : assembleEmb ctx.I.C_cap_graph ctx.I.portsExt ctx.I.PGext j x =
                assembleEmb ctx.I.C_M_graph ctx.I.portsExt ctx.I.PGext j x := by
              by_cases hp : ∃ p ∈ ctx.I.portsExt j, (ctx.I.PGext j).portVert p = x
              · obtain ⟨p, hp_m, rfl⟩ := hp; rw [assembleEmb_port j hp_m, assembleEmb_port j hp_m]
              · rw [assembleEmb_priv j hp, assembleEmb_priv j hp]; unfold assembleOffset; rfl
            rw [hasm_eq, toG_assembleEmb ctx.I j hx]
            refine ⟨?_, rfl⟩
            by_cases hp : ∃ p ∈ ctx.I.portsExt j, (ctx.I.PGext j).portVert p = x
            · obtain ⟨p, hp_m, rfl⟩ := hp; rw [assembleEmb_port j hp_m]
              exact Or.inl (ctx.I.A_G.ports_subset _ hp_m)
            · right; refine ⟨by rw [assembleEmb_priv j hp]; unfold assembleOffset; wr_omega,
                assembleEmb_lt ctx.I.portsExt_subset_M j hx⟩
          refine hbuild_eM eG heG_mem heG_eq' ?_ ?_ ?_ ?_
          · rw [hedge_eq, huv_t, List.getD_eq_getElem _ _ heG_mem, htoG_fromG _ he'G.1, htoG_fromG _ he'G.2]; rfl
          · intro i' hrem f0 hf0
            have hne : i' ≠ i := fun h => hrem (h ▸ hext_i)
            exact ctx.I.A_G.piece_edge_disjoint i' i hne f0 f (hf0.trans hf.symm)
          · rw [hedge_eq, huv_t, List.getD_eq_getElem _ _ heG_mem, hG_pe]; exact hpt_ok _ hf'v.1
          · rw [hedge_eq, huv_t, List.getD_eq_getElem _ _ heG_mem, hG_pe]; exact hpt_ok _ hf'v.2
      · have hdec := decide_eq_false hcond
        simp only [hdec, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at heG_eq
  · -- Auxiliary edge (`kind = 3`): contradicts `hk`!
    obtain ⟨_, _, heq⟩ := List.mem_map.mp haux
    have hkind_t : tag.2.1 = 3 := (congrArg (fun x => x.2.1) heq).symm
    rw [hkind_eq, hkind_t] at hk; rcases hk with h | h <;> wr_omega

/-- Distinct `capKind ∈ {0, 2}` edges of `G_cap_algo` have distinct `capOrig` indices! -/
private theorem capEdge_orig_inj (ctx : Phase4Ctx) {e₁ e₂ : ℕ}
    (h1 : e₁ < ctx.D.G_cap_algo.m) (h2 : e₂ < ctx.D.G_cap_algo.m)
    (hk1 : ctx.D.capKind.getD e₁ 0 = 0 ∨ ctx.D.capKind.getD e₁ 0 = 2)
    (hk2 : ctx.D.capKind.getD e₂ 0 = 0 ∨ ctx.D.capKind.getD e₂ 0 = 2)
    (heq : ctx.D.capOrig.getD e₁ 0 = ctx.D.capOrig.getD e₂ 0) : e₁ = e₂ := by
  classical
  have hArr := ctx.hD.2.2.2.2.2.2.2.2.2.2
  have hlen_t : ctx.D.capEdgesTagged.length = ctx.D.G_cap_algo.m := by
    change ctx.D.capEdgesTagged.length = (ctx.D.capEdgesTagged.map Prod.fst).length
    rw [List.length_map]
  -- Every `(kind = 0)` edge lies in `capKeepJTagged` (with a base edge `eG = A_G.baseEdge b`),
  -- and every `(kind = 2)` edge lies in `capExtGTagged` (with an exterior `P_G` edge `eG = A_G.pieceEdge i f`).
  -- Both sublists have strictly increasing original indices (coming from `List.range` via `filterMap`),
  -- and base edges are disjoint from piece edges!
  -- Clean direct proof using indices in `capKeepJTagged` and `capExtGTagged`:
  have hloc : ∀ (e : ℕ) (he : e < ctx.D.capEdgesTagged.length),
      (ctx.D.capEdgesTagged[e]'he).2.1 = 0 ∨ (ctx.D.capEdgesTagged[e]'he).2.1 = 2 →
      ((∃ hk : e < ctx.D.capKeepJTagged.length, (ctx.D.capEdgesTagged[e]'he).2.1 = 0 ∧
        ∃ b : Fin ctx.D.base.m, (ctx.D.capEdgesTagged[e]'he).2.2 = (ctx.D.A_G.baseEdge b).1 ∧
          (ctx.D.capKeepJTagged[e]'hk).2.2 = (ctx.D.A_G.baseEdge b).1) ∨
       (∃ hge : ctx.D.capKeepJTagged.length ≤ e,
        ∃ hlt : e - ctx.D.capKeepJTagged.length < ctx.D.capExtGTagged.length,
        (ctx.D.capEdgesTagged[e]'he).2.1 = 2 ∧
        ∃ i : Fin ctx.D.k, ∃ f : Fin (ctx.D.P_G i).graph.m,
          (ctx.D.capEdgesTagged[e]'he).2.2 = (ctx.D.A_G.pieceEdge i f).1)) := by
    intro e he hk
    have hlt_app : e < (ctx.D.capKeepJTagged ++ ctx.D.capExtGTagged ++ ctx.D.capAuxEdges.map fun x => (x, 3, 0)).length := he
    by_cases h1 : e < ctx.D.capKeepJTagged.length
    · left
      have hget : ctx.D.capEdgesTagged[e]'he = ctx.D.capKeepJTagged[e]'h1 := by
        change (ctx.D.capKeepJTagged ++ ctx.D.capExtGTagged ++ ctx.D.capAuxEdges.map fun x => (x, 3, 0))[e]'hlt_app = _
        rw [List.getElem_append_left (by rw [List.length_append]; wr_omega), List.getElem_append_left h1]
      have hmem : ctx.D.capKeepJTagged[e]'h1 ∈ ctx.D.capKeepJTagged := List.getElem_mem h1
      obtain ⟨eJ, heJ_mem, heJ_eq⟩ := List.mem_filterMap.mp hmem
      rw [List.mem_range] at heJ_mem; dsimp only at heJ_eq
      by_cases hcond : eJ ∉ ctx.D.cH.edges ∧ (ctx.D.ownerEJ.getD eJ 0 = 0 ∨ ctx.D.extFlag (ctx.D.ownerEJ.getD eJ 0 - 1) = false)
      · have hdec := decide_eq_true hcond
        simp only [hdec, ↓reduceIte, Option.some.injEq] at heJ_eq
        have hk_e : (ctx.D.capKeepJTagged[e]'h1).2.1 = if ctx.D.ownerEJ.getD eJ 0 = 0 then 0 else 1 :=
          (congrArg (fun x => x.2.1) heJ_eq).symm
        have how0 : ctx.D.ownerEJ.getD eJ 0 = 0 := by
          rw [hget, hk_e] at hk; split_ifs at hk with h0
          · exact h0
          · rcases hk with h | h <;> cases h
        obtain ⟨b, hb⟩ := ((hArr.2.2.2.2.2.2.2.2.2.1 ⟨eJ, heJ_mem⟩).1).mp how0
        have horig : (ctx.D.capKeepJTagged[e]'h1).2.2 = (ctx.D.A_G.baseEdge b).1 := by
          have := (congrArg (fun x => x.2.2) heJ_eq).symm
          simp only [how0, ↓reduceIte] at this
          have hb_val : (ctx.D.A_J.baseEdge b).1 = eJ := congrArg Fin.val hb
          rw [this, ← hb_val]; exact hArr.2.2.2.2.2.2.2.2.2.2.2 b
        exact ⟨h1, by rw [hget, hk_e, how0]; rfl, b, by rw [hget]; exact horig, horig⟩
      · have hdec := decide_eq_false hcond
        simp only [hdec, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at heJ_eq
    · by_cases h2 : e < ctx.D.capKeepJTagged.length + ctx.D.capExtGTagged.length
      · right
        have hlt : e - ctx.D.capKeepJTagged.length < ctx.D.capExtGTagged.length := by wr_omega
        have hget : ctx.D.capEdgesTagged[e]'he = ctx.D.capExtGTagged[e - ctx.D.capKeepJTagged.length]'hlt := by
          change (ctx.D.capKeepJTagged ++ ctx.D.capExtGTagged ++ ctx.D.capAuxEdges.map fun x => (x, 3, 0))[e]'hlt_app = _
          rw [List.getElem_append_left (by rw [List.length_append]; wr_omega), List.getElem_append_right (by wr_omega)]
        have hmem : ctx.D.capExtGTagged[e - ctx.D.capKeepJTagged.length]'hlt ∈ ctx.D.capExtGTagged := List.getElem_mem hlt
        obtain ⟨eG, heG_mem, heG_eq⟩ := List.mem_filterMap.mp hmem
        rw [List.mem_range] at heG_mem; dsimp only at heG_eq
        by_cases hcond : 0 < ctx.D.ownerEG.getD eG 0 ∧ ctx.D.extFlag (ctx.D.ownerEG.getD eG 0 - 1) = true
        · have hdec := decide_eq_true hcond
          simp only [hdec, ↓reduceIte, Option.some.injEq] at heG_eq
          have hk_e : (ctx.D.capExtGTagged[e - ctx.D.capKeepJTagged.length]'hlt).2.1 = 2 :=
            (congrArg (fun x => x.2.1) heG_eq).symm
          have horig : (ctx.D.capExtGTagged[e - ctx.D.capKeepJTagged.length]'hlt).2.2 = eG :=
            (congrArg (fun x => x.2.2) heG_eq).symm
          rcases ctx.D.A_G.edge_cover ⟨eG, heG_mem⟩ with ⟨b, hb⟩ | ⟨i, f, hf⟩
          · have h0 : ctx.D.ownerEG.getD eG 0 = 0 := ((hArr.2.2.2.2.2.2.2.1 ⟨eG, heG_mem⟩).1).mpr ⟨b, hb⟩
            have := hcond.1; rw [h0] at this; wr_omega
          · exact ⟨by wr_omega, hlt, by rw [hget]; exact hk_e, i, f, by rw [hget, horig, hf]⟩
        · have hdec := decide_eq_false hcond
          simp only [hdec, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at heG_eq
      · exfalso
        have hlt_aux : e - (ctx.D.capKeepJTagged.length + ctx.D.capExtGTagged.length) <
            (ctx.D.capAuxEdges.map fun x => (x, 3, 0)).length := by
          rw [List.length_append, List.length_append] at hlt_app; wr_omega
        have hget : ctx.D.capEdgesTagged[e]'he =
            (ctx.D.capAuxEdges.map fun x => (x, 3, 0))[e - (ctx.D.capKeepJTagged.length + ctx.D.capExtGTagged.length)]'hlt_aux := by
          change (ctx.D.capKeepJTagged ++ ctx.D.capExtGTagged ++ ctx.D.capAuxEdges.map fun x => (x, 3, 0))[e]'hlt_app = _
          rw [List.getElem_append_right (by rw [List.length_append]; wr_omega)]
          simp only [List.length_append]
        rw [hget, List.getElem_map] at hk
        rcases hk with h | h <;> cases h
  -- Helper: in `(List.range n).filterMap f`, distinct indices come from distinct inputs `< n`.
  have hfilterMap_getElem_inj : ∀ {α : Type} (n : ℕ) (f : ℕ → Option α),
      ∀ (i j : ℕ) (hi : i < ((List.range n).filterMap f).length) (hj : j < ((List.range n).filterMap f).length),
      ∃ a < n, ∃ b < n,
        f a = some (((List.range n).filterMap f)[i]'hi) ∧
        f b = some (((List.range n).filterMap f)[j]'hj) ∧
        (i ≠ j → a ≠ b) := by
    intro α n f
    suffices h : ∀ (L : List ℕ), L.Nodup →
        ∀ (i j : ℕ) (hi : i < (L.filterMap f).length) (hj : j < (L.filterMap f).length),
        ∃ a ∈ L, ∃ b ∈ L,
          f a = some ((L.filterMap f)[i]'hi) ∧ f b = some ((L.filterMap f)[j]'hj) ∧ (i ≠ j → a ≠ b) by
      intro i j hi hj
      obtain ⟨a, ha, b, hb, hfa, hfb, hne⟩ := h (List.range n) List.nodup_range i j hi hj
      exact ⟨a, List.mem_range.mp ha, b, List.mem_range.mp hb, hfa, hfb, hne⟩
    intro L hnd
    induction L with
    | nil => intro i _ hi; simp at hi
    | cons x xs ih =>
      obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      intro i j hi hj
      cases hfx : f x with
      | none =>
        simp only [List.filterMap_cons, hfx] at hi hj ⊢
        obtain ⟨a, ha, b, hb, hfa, hfb, hne⟩ := ih hxs_nd i j hi hj
        exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, hfa, hfb, hne⟩
      | some v =>
        simp only [List.filterMap_cons, hfx] at hi hj ⊢
        cases i with
        | zero =>
          cases j with
          | zero => exact ⟨x, List.mem_cons_self .., x, List.mem_cons_self .., hfx, hfx, fun h => (h rfl).elim⟩
          | succ j' =>
            have hj' : j' < (xs.filterMap f).length := by simp at hj; wr_omega
            obtain ⟨b, hb, _, _, hfb, _, _⟩ := ih hxs_nd j' j' hj' hj'
            exact ⟨x, List.mem_cons_self .., b, List.mem_cons_of_mem _ hb, hfx, hfb, fun _ h => hx_not (h ▸ hb)⟩
        | succ i' =>
          cases j with
          | zero =>
            have hi' : i' < (xs.filterMap f).length := by simp at hi; wr_omega
            obtain ⟨a, ha, _, _, hfa, _, _⟩ := ih hxs_nd i' i' hi' hi'
            exact ⟨a, List.mem_cons_of_mem _ ha, x, List.mem_cons_self .., hfa, hfx, fun _ h => hx_not (h.symm ▸ ha)⟩
          | succ j' =>
            have hi' : i' < (xs.filterMap f).length := by simp at hi; wr_omega
            have hj' : j' < (xs.filterMap f).length := by simp at hj; wr_omega
            obtain ⟨a, ha, b, hb, hfa, hfb, hne⟩ := ih hxs_nd i' j' hi' hj'
            exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, hfa, hfb, fun h => hne (fun he => h (congrArg Nat.succ he))⟩
  have he1_t : e₁ < ctx.D.capEdgesTagged.length := hlen_t.symm ▸ h1
  have he2_t : e₂ < ctx.D.capEdgesTagged.length := hlen_t.symm ▸ h2
  have hk1' : (ctx.D.capEdgesTagged[e₁]'he1_t).2.1 = 0 ∨ (ctx.D.capEdgesTagged[e₁]'he1_t).2.1 = 2 := by
    unfold LiftInputData.capKind at hk1
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact he1_t), List.getElem_map] at hk1
    exact hk1
  have hk2' : (ctx.D.capEdgesTagged[e₂]'he2_t).2.1 = 0 ∨ (ctx.D.capEdgesTagged[e₂]'he2_t).2.1 = 2 := by
    unfold LiftInputData.capKind at hk2
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact he2_t), List.getElem_map] at hk2
    exact hk2
  have horig_eq' : (ctx.D.capEdgesTagged[e₁]'he1_t).2.2 = (ctx.D.capEdgesTagged[e₂]'he2_t).2.2 := by
    unfold LiftInputData.capOrig at heq
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact he1_t), List.getElem_map,
      List.getD_eq_getElem _ _ (by rw [List.length_map]; exact he2_t), List.getElem_map] at heq
    exact heq
  rcases hloc e₁ he1_t hk1' with ⟨hk1_lt, hk1_0, b₁, hb₁, _⟩ | ⟨hge1, hlt1, _, i₁, f₁, hf₁⟩ <;>
  rcases hloc e₂ he2_t hk2' with ⟨hk2_lt, hk2_0, b₂, hb₂, _⟩ | ⟨hge2, hlt2, _, i₂, f₂, hf₂⟩
  · by_contra hne
    obtain ⟨a, ha, b, hb, hfa, hfb, hab⟩ := hfilterMap_getElem_inj ctx.D.J.m
      (fun eJ => let ow := ctx.D.ownerEJ.getD eJ 0;
        if decide (eJ ∉ ctx.D.cH.edges ∧ (ow = 0 ∨ ctx.D.extFlag (ow - 1) = false)) then
          some (ctx.D.J.edges.getD eJ (0, 0), if ow = 0 then 0 else 1, if ow = 0 then ctx.D.baseJtoG.getD eJ 0 else eJ)
        else none) e₁ e₂ hk1_lt hk2_lt
    have hab_ne := hab hne
    have hget_orig : ∀ (e' : ℕ) (he' : e' < ctx.D.capKeepJTagged.length) (x : ℕ) (hx : x < ctx.D.J.m) (b0 : Fin ctx.D.base.m),
        (fun eJ => let ow := ctx.D.ownerEJ.getD eJ 0;
          if decide (eJ ∉ ctx.D.cH.edges ∧ (ow = 0 ∨ ctx.D.extFlag (ow - 1) = false)) then
            some (ctx.D.J.edges.getD eJ (0, 0), if ow = 0 then 0 else 1, if ow = 0 then ctx.D.baseJtoG.getD eJ 0 else eJ)
          else none) x = some (ctx.D.capKeepJTagged[e']'he') →
        (ctx.D.capKeepJTagged[e']'he').2.1 = 0 →
        (ctx.D.capKeepJTagged[e']'he').2.2 = (ctx.D.A_G.baseEdge b0).1 →
        x = (ctx.D.A_J.baseEdge b0).1 := by
      intro e' he' x hx b0 hfx hk0 hor
      dsimp only at hfx
      by_cases hcond : x ∉ ctx.D.cH.edges ∧ (ctx.D.ownerEJ.getD x 0 = 0 ∨ ctx.D.extFlag (ctx.D.ownerEJ.getD x 0 - 1) = false)
      · have hdec := decide_eq_true hcond
        simp only [hdec, ↓reduceIte, Option.some.injEq] at hfx
        have hk_x : (ctx.D.capKeepJTagged[e']'he').2.1 = if ctx.D.ownerEJ.getD x 0 = 0 then 0 else 1 :=
          (congrArg (fun z => z.2.1) hfx).symm
        have how0 : ctx.D.ownerEJ.getD x 0 = 0 := by
          rw [hk_x] at hk0; split_ifs at hk0 with h0; exact h0
        obtain ⟨bx, hbx⟩ := ((hArr.2.2.2.2.2.2.2.2.2.1 ⟨x, hx⟩).1).mp how0
        have hbx_val : (ctx.D.A_J.baseEdge bx).1 = x := congrArg Fin.val hbx
        have hbase_eq : (ctx.D.A_G.baseEdge bx).1 = (ctx.D.A_G.baseEdge b0).1 := by
          have := (congrArg (fun z => z.2.2) hfx).symm
          simp only [how0, ↓reduceIte] at this
          rw [← hArr.2.2.2.2.2.2.2.2.2.2.2 bx, hbx_val, ← this, hor]
        have hbx_b0 : bx = b0 := ctx.D.A_G.baseEdge_inj (Fin.ext hbase_eq)
        rw [← hbx_val, hbx_b0]
      · have hdec := decide_eq_false hcond
        simp only [hdec, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hfx
    have hget1 : ctx.D.capKeepJTagged[e₁]'hk1_lt = ctx.D.capEdgesTagged[e₁]'he1_t := by
      have hlt_a : e₁ < (ctx.D.capKeepJTagged ++ ctx.D.capExtGTagged ++ ctx.D.capAuxEdges.map fun x => (x, 3, 0)).length := he1_t
      symm; change (ctx.D.capKeepJTagged ++ ctx.D.capExtGTagged ++ ctx.D.capAuxEdges.map fun x => (x, 3, 0))[e₁]'hlt_a = _
      rw [List.getElem_append_left (by rw [List.length_append]; wr_omega), List.getElem_append_left hk1_lt]
    have hget2 : ctx.D.capKeepJTagged[e₂]'hk2_lt = ctx.D.capEdgesTagged[e₂]'he2_t := by
      have hlt_a : e₂ < (ctx.D.capKeepJTagged ++ ctx.D.capExtGTagged ++ ctx.D.capAuxEdges.map fun x => (x, 3, 0)).length := he2_t
      symm; change (ctx.D.capKeepJTagged ++ ctx.D.capExtGTagged ++ ctx.D.capAuxEdges.map fun x => (x, 3, 0))[e₂]'hlt_a = _
      rw [List.getElem_append_left (by rw [List.length_append]; wr_omega), List.getElem_append_left hk2_lt]
    have hb_eq : b₁ = b₂ := ctx.D.A_G.baseEdge_inj (Fin.ext (hb₁.symm.trans (horig_eq'.trans hb₂)))
    have ha_eq := hget_orig e₁ hk1_lt a ha b₁ hfa (by rw [hget1]; exact hk1_0) (by rw [hget1]; exact hb₁)
    have hb_eq' := hget_orig e₂ hk2_lt b hb b₂ hfb (by rw [hget2]; exact hk2_0) (by rw [hget2]; exact hb₂)
    exact hab_ne (ha_eq.trans (hb_eq ▸ hb_eq'.symm))
  · exfalso
    exact ctx.D.A_G.base_piece_disjoint b₁ i₂ f₂ (Fin.ext (hb₁.symm.trans (horig_eq'.trans hf₂)))
  · exfalso
    exact ctx.D.A_G.base_piece_disjoint b₂ i₁ f₁ (Fin.ext (hb₂.symm.trans (horig_eq'.symm.trans hf₁)))
  · by_contra hne
    have hne_sub : e₁ - ctx.D.capKeepJTagged.length ≠ e₂ - ctx.D.capKeepJTagged.length := by wr_omega
    obtain ⟨a, ha, b, hb, hfa, hfb, hab⟩ :=
      hfilterMap_getElem_inj ctx.D.G.m
        (fun eG => let ow := ctx.D.ownerEG.getD eG 0;
          if decide (0 < ow ∧ ctx.D.extFlag (ow - 1) = true) then
            let e := ctx.D.G.edges.getD eG (0, 0); some ((ctx.D.fromG e.1, ctx.D.fromG e.2), 2, eG)
          else none)
        (e₁ - ctx.D.capKeepJTagged.length) (e₂ - ctx.D.capKeepJTagged.length) hlt1 hlt2
    have hget_orig : ∀ (e' : ℕ) (he' : e' < ctx.D.capExtGTagged.length) (x : ℕ),
        (fun eG => let ow := ctx.D.ownerEG.getD eG 0;
          if decide (0 < ow ∧ ctx.D.extFlag (ow - 1) = true) then
            let e := ctx.D.G.edges.getD eG (0, 0); some ((ctx.D.fromG e.1, ctx.D.fromG e.2), 2, eG)
          else none) x = some (ctx.D.capExtGTagged[e']'he') →
        x = (ctx.D.capExtGTagged[e']'he').2.2 := by
      intro e' he' x hfx; dsimp only at hfx
      by_cases hcond : 0 < ctx.D.ownerEG.getD x 0 ∧ ctx.D.extFlag (ctx.D.ownerEG.getD x 0 - 1) = true
      · have hdec := decide_eq_true hcond
        simp only [hdec, ↓reduceIte, Option.some.injEq] at hfx
        exact congrArg (fun z => z.2.2) hfx
      · have hdec := decide_eq_false hcond
        simp only [hdec, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hfx
    have hget1 : ctx.D.capExtGTagged[e₁ - ctx.D.capKeepJTagged.length]'hlt1 = ctx.D.capEdgesTagged[e₁]'he1_t := by
      have hlt_a : e₁ < (ctx.D.capKeepJTagged ++ ctx.D.capExtGTagged ++ ctx.D.capAuxEdges.map fun x => (x, 3, 0)).length := he1_t
      symm; change (ctx.D.capKeepJTagged ++ ctx.D.capExtGTagged ++ ctx.D.capAuxEdges.map fun x => (x, 3, 0))[e₁]'hlt_a = _
      rw [List.getElem_append_left (by rw [List.length_append]; wr_omega), List.getElem_append_right hge1]
    have hget2 : ctx.D.capExtGTagged[e₂ - ctx.D.capKeepJTagged.length]'hlt2 = ctx.D.capEdgesTagged[e₂]'he2_t := by
      have hlt_a : e₂ < (ctx.D.capKeepJTagged ++ ctx.D.capExtGTagged ++ ctx.D.capAuxEdges.map fun x => (x, 3, 0)).length := he2_t
      symm; change (ctx.D.capKeepJTagged ++ ctx.D.capExtGTagged ++ ctx.D.capAuxEdges.map fun x => (x, 3, 0))[e₂]'hlt_a = _
      rw [List.getElem_append_left (by rw [List.length_append]; wr_omega), List.getElem_append_right hge2]
    exact hab hne_sub ((hget_orig _ hlt1 a hfa).trans (by rw [hget1, horig_eq', ← hget2]; exact (hget_orig _ hlt2 b hfb).symm))

/-! ### 2b. `cdT1Aux` characterization and `M_out_G` isomorphism with `NodeMap.peel_to_side_of_cycle` -/

private theorem hC_out_cycle (ctx : Phase4Ctx) :
    let C_out := ctx.C_D.map ctx.A.t2
    ctx.A.toMap.IsCycle C_out ∧
    (∀ z, ctx.A.toMap.OnCycle C_out z ↔ ctx.A.toMap.OnCycle ctx.C_D z) ∧
    (∀ a b, ctx.A.toMap.SameFaceSide C_out a b ↔ ctx.A.toMap.SameFaceSide ctx.C_D a b) ∧
    (∀ c ∈ C_out, ctx.A.toMap.SameFaceSide C_out ctx.f_out c) := by
  intro C_out
  have hC := ctx.hACV.hCD_cyc
  have hlen : C_out.length = ctx.C_D.length := by simp [C_out]
  have hon : ∀ z, ctx.A.toMap.OnCycle C_out z ↔ ctx.A.toMap.OnCycle ctx.C_D z := fun z => by
    constructor
    · rintro ⟨c, hc, hse⟩
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      exact ⟨c', hc', (ctx.A.sameEdge_t2 c').trans hse⟩
    · rintro ⟨c', hc', hse⟩
      exact ⟨ctx.A.t2 c', List.mem_map.mpr ⟨c', hc', rfl⟩, (ctx.A.sameEdge_t2 c').symm.trans hse⟩
  have hside : ∀ a b, ctx.A.toMap.SameFaceSide C_out a b ↔ ctx.A.toMap.SameFaceSide ctx.C_D a b := fun a b =>
    ⟨fun h => h.mono fun _ _ hs => hs.imp id fun ⟨h1, h2⟩ => ⟨h1, fun h3 => h2 ((hon _).mpr h3)⟩,
     fun h => h.mono fun _ _ hs => hs.imp id fun ⟨h1, h2⟩ => ⟨h1, fun h3 => h2 ((hon _).mp h3)⟩⟩
  refine ⟨⟨by rw [hlen]; exact hC.1, ?_, ?_, ?_⟩, hon, hside, ?_⟩
  · intro i j hij hsv
    simp only [C_out, Fin.getElem_fin, List.getElem_map] at hsv
    have hne : (⟨i.1, hlen ▸ i.2⟩ : Fin ctx.C_D.length) ≠ ⟨j.1, hlen ▸ j.2⟩ :=
      fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
    exact hC.2.1 _ _ hne ((ctx.A.sameVertex_t2 _).trans (hsv.trans (ctx.A.sameVertex_t2 _).symm))
  · intro i j hij hse
    simp only [C_out, Fin.getElem_fin, List.getElem_map] at hse
    have hne : (⟨i.1, hlen ▸ i.2⟩ : Fin ctx.C_D.length) ≠ ⟨j.1, hlen ▸ j.2⟩ :=
      fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
    exact hC.2.2.1 _ _ hne ((ctx.A.sameEdge_t2 _).trans (hse.trans (ctx.A.sameEdge_t2 _).symm))
  · intro i
    have hi' : i.1 < ctx.C_D.length := hlen ▸ i.2
    have hnxt_eq : (i.1 + 1) % C_out.length = (i.1 + 1) % ctx.C_D.length := congrArg ((i.1 + 1) % ·) hlen
    have hstep := hC.2.2.2 ⟨i.1, hi'⟩
    simp only [C_out, Fin.getElem_fin, List.getElem_map]
    rw [ctx.hAv.1.t0_t2]
    have h1 : ctx.A.SameVertex (ctx.A.t2 (ctx.A.t0 (ctx.C_D[i.1]'hi'))) (ctx.A.t0 (ctx.C_D[i.1]'hi')) :=
      (ctx.A.sameVertex_t2 _).symm
    have h2 : ctx.A.SameVertex (ctx.A.t0 (ctx.C_D[i.1]'hi'))
        (ctx.C_D[(i.1 + 1) % C_out.length]'(hlen ▸ Nat.mod_lt _ (by rw [hlen]; exact hC.1))) := by
      simpa [Fin.getElem_fin, hnxt_eq] using hstep
    exact h1.trans (h2.trans (ctx.A.sameVertex_t2 _))
  · intro c hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    exact (hside _ _).mpr (ctx.hCD_out' c' hc')

/-- Exact evaluation of `cdT1Aux` on `M.t0 C_D[i]`, on `C_D[j]`, and off `{C_D[i], M.t0 C_D[i]}`. -/
private theorem cdT1Aux_spec (ctx : Phase4Ctx) :
    let L := ctx.C_D.length
    have hL : 0 < L := ctx.hACV.hCD_cyc.1
    (∀ i : Fin L, LiftInputData.cdT1Aux ctx.A.toMap ctx.C_D (ctx.A.t0 ctx.C_D[i]) =
      ctx.C_D[(i.1 + 1) % L]'(Nat.mod_lt _ hL)) ∧
    (∀ j : Fin L, LiftInputData.cdT1Aux ctx.A.toMap ctx.C_D ctx.C_D[j] =
      ctx.A.t0 (ctx.C_D[(j.1 + L - 1) % L]'(Nat.mod_lt _ hL))) ∧
    (∀ z : Fin ctx.A.F, (∀ c ∈ ctx.C_D, z ≠ c ∧ z ≠ ctx.A.t0 c) →
      LiftInputData.cdT1Aux ctx.A.toMap ctx.C_D z = ctx.A.t1 z) := by
  intro L hL
  have hC := ctx.hACV.hCD_cyc
  have hfind_uniq : ∀ (p : Fin ctx.A.F → Bool) (i : Fin L),
      p ctx.C_D[i] = true → (∀ k : Fin L, p ctx.C_D[k] = true → k = i) →
      ctx.C_D.findIdx? p = some i.1 := by
    intro p i hpi huniq
    cases hf : ctx.C_D.findIdx? p with
    | none =>
      have := List.findIdx?_eq_none_iff.mp hf ctx.C_D[i] (List.getElem_mem i.2)
      rw [hpi] at this; cases this
    | some k =>
      obtain ⟨hk_lt, hpk, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
      have heq : (⟨k, hk_lt⟩ : Fin L) = i := huniq ⟨k, hk_lt⟩ hpk
      exact congrArg some (congrArg Fin.val heq)
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hf : ctx.C_D.findIdx? (fun c => decide (ctx.A.t0 c = ctx.A.t0 ctx.C_D[i])) = some i.1 := by
      apply hfind_uniq _ i (by simp)
      intro k hk
      simp only [decide_eq_true_eq] at hk
      by_contra hne
      exact hC.2.2.1 k i hne (by rw [ctx.hAv.1.t0_injective hk]; exact ctx.A.sameEdge_refl _)
    unfold LiftInputData.cdT1Aux
    rw [hf]; dsimp only
    exact dite_eq_left hL
  · intro j
    have hf1 : ctx.C_D.findIdx? (fun c => decide (ctx.A.t0 c = ctx.C_D[j])) = none := by
      rw [List.findIdx?_eq_none_iff]
      intro c hc
      simp only [decide_eq_false_iff_not]
      intro heq
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hc
      by_cases hrj : (⟨r, hr⟩ : Fin L) = j
      · cases hrj; exact ctx.hAv.1.t0_ne _ heq
      · exact hC.2.2.1 ⟨r, hr⟩ j hrj ((ctx.A.sameEdge_t0 _).trans (heq ▸ ctx.A.sameEdge_refl _))
    have hf2 : ctx.C_D.findIdx? (fun c => decide (c = ctx.C_D[j])) = some j.1 := by
      apply hfind_uniq _ j (by simp)
      intro k hk
      simp only [decide_eq_true_eq] at hk
      by_contra hne
      exact hC.2.2.1 k j hne (hk ▸ ctx.A.sameEdge_refl _)
    unfold LiftInputData.cdT1Aux
    rw [hf1, hf2]; dsimp only
    exact dite_eq_left hL
  · intro z hz
    have hf1 : ctx.C_D.findIdx? (fun c => decide (ctx.A.t0 c = z)) = none := by
      rw [List.findIdx?_eq_none_iff]
      intro c hc; simp only [decide_eq_false_iff_not]; exact (hz c hc).2.symm
    have hf2 : ctx.C_D.findIdx? (fun c => decide (c = z)) = none := by
      rw [List.findIdx?_eq_none_iff]
      intro c hc; simp only [decide_eq_false_iff_not]; exact (hz c hc).1.symm
    unfold LiftInputData.cdT1Aux
    rw [hf1, hf2]; split_ifs <;> rfl

/-- Core outer-peeling theorem: `M_out_G` is isomorphic (via `keptOutFlags`) to the peeled map
`M_out` from `NodeMap.peel_to_side_of_cycle` relabeled by `D.toG`! -/
private theorem peel_M_out_spec (ctx : Phase4Ctx) :
    let keepOut : Fin ctx.A.F → Prop := fun z =>
      ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out z ∨
      ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out (ctx.A.t2 z)
    let ks := LiftInputData.keptOutFlags ctx.A.toMap ctx.isSideOut
    let M_G := LiftInputData.M_out_G ctx.D ctx.R_cap ctx.C_D ctx.isSideOut
    ∃ (M_out : NodeMap) (e_o : {z : Fin ctx.A.F // keepOut z} ≃ Fin M_out.F) (f_D_o : Fin M_out.F)
      (iso : Map.Iso M_G.toMap M_out.toMap),
      M_out.IsValid ∧ M_out.eulerChar = 2 ∧
      M_G.eulerChar = 2 ∧
      (∀ z : Fin ctx.A.F, z ∈ ks ↔ keepOut z) ∧
      (∀ x : Fin M_G.F, (e_o.symm (iso.equiv x)).1 = ks[x]) ∧
      (∀ z : Fin ctx.A.F, ∀ hz : keepOut z, ∃ h : ks.idxOf z < M_G.F,
        iso.equiv ⟨ks.idxOf z, h⟩ = e_o ⟨z, hz⟩) ∧
      (∀ z : {z : Fin ctx.A.F // keepOut z}, M_out.lab (e_o z) = ctx.A.lab z.1) ∧
      (∀ x : Fin M_G.F, M_G.lab x = (M_out.lab (iso.equiv x)).map ctx.D.toG) ∧
      M_out.faceLength f_D_o = ctx.C_D.length ∧
      (∀ i : Fin ctx.C_D.length,
        (e_o.symm (M_out.faceStep^[i.1] f_D_o)).1 = ctx.C_D[i] ∧
        M_out.lab (M_out.faceStep^[i.1] f_D_o) = ctx.A.lab ctx.C_D[i]) ∧
      (∀ f : Fin ctx.A.F, ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out f →
        ∃ hf : keepOut f,
          ¬ M_out.SameFace f_D_o (e_o ⟨f, hf⟩) ∧
          (∀ n : ℕ, (e_o.symm (M_out.faceStep^[n] (e_o ⟨f, hf⟩))).1 = ctx.A.faceStep^[n] f) ∧
          M_out.faceLength (e_o ⟨f, hf⟩) = ctx.A.faceLength f ∧
          (∀ w : {z : Fin ctx.A.F // keepOut z}, M_out.SameFace (e_o ⟨f, hf⟩) (e_o w) ↔ ctx.A.SameFace f w.1) ∧
          (∀ ω : List ℕ, ctx.A.AppearsAround f ω → M_out.AppearsAround (e_o ⟨f, hf⟩) ω)) := by
  intro keepOut ks M_G
  obtain ⟨hCout_cyc, _, hCout_side, hCout_fside⟩ := ctx.hC_out_cycle
  let C_out := ctx.C_D.map ctx.A.t2
  obtain ⟨M_out, e_o0, f_D_o, hMov, hMoχ, hlab_o0, ht0_o0, ht2_o0, hsv_o0, hse_o0, hfl_fD, hiter_fD0, hface_o0⟩ :=
    ctx.A.peel_to_side_of_cycle ctx.hAv ctx.hAχ hCout_cyc hCout_fside
  have hkeep_iff : ∀ z : Fin ctx.A.F,
      (ctx.A.toMap.SameFaceSide C_out ctx.f_out z ∨ ctx.A.toMap.SameFaceSide C_out ctx.f_out (ctx.A.t2 z)) ↔
      keepOut z := fun z =>
    or_congr (hCout_side _ _) (hCout_side _ _)
  let e_cast : {z : Fin ctx.A.F // keepOut z} ≃ {z : Fin ctx.A.F //
      ctx.A.toMap.SameFaceSide C_out ctx.f_out z ∨ ctx.A.toMap.SameFaceSide C_out ctx.f_out (ctx.A.t2 z)} :=
    Equiv.subtypeEquivRight (fun z => (hkeep_iff z).symm)
  let e_o : {z : Fin ctx.A.F // keepOut z} ≃ Fin M_out.F := e_cast.trans e_o0
  have he_o_symm : ∀ y : Fin M_out.F, (e_o.symm y).1 = (e_o0.symm y).1 := fun _ => rfl
  -- Check `ks` membership and nodup:
  have hks_mem : ∀ z : Fin ctx.A.F, z ∈ ks ↔ keepOut z := fun z => by
    simp only [ks, LiftInputData.keptOutFlags, List.mem_filter, List.mem_finRange, true_and,
      Bool.or_eq_true]
    exact or_congr (ctx.hsideOut_iff z) (ctx.hsideOut_iff (ctx.A.t2 z))
  have hks_nd : ks.Nodup := (List.nodup_finRange ctx.A.F).filter _
  -- Bijection `e_ks : Fin M_G.F ≃ {z : Fin ctx.A.F // keepOut z}`:
  let e_ks : Fin M_G.F ≃ {z : Fin ctx.A.F // keepOut z} :=
    { toFun := fun x => ⟨ks[x], (hks_mem _).mp (List.getElem_mem x.2)⟩
      invFun := fun z => ⟨ks.idxOf z.1, List.idxOf_lt_length_of_mem ((hks_mem z.1).mpr z.2)⟩
      left_inv := fun x => Fin.ext (List.Nodup.idxOf_getElem hks_nd x.1 x.2)
      right_inv := fun z => Subtype.ext (List.getElem_idxOf _) }
  let eqv : Fin M_G.F ≃ Fin M_out.F := e_ks.trans e_o
  -- Prove `M_out.t1` matches `cdT1Aux`:
  have hcd_spec := ctx.cdT1Aux_spec
  have hL : 0 < ctx.C_D.length := ctx.hACV.hCD_cyc.1
  have ht1_o : ∀ z : {z : Fin ctx.A.F // keepOut z},
      (e_o.symm (M_out.t1 (e_o z))).1 = LiftInputData.cdT1Aux ctx.A.toMap ctx.C_D z.1 := by
    intro z
    by_cases hs : ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out z.1
    · -- `z` is strictly on `Side_out`: `M_out.t1 (e_o z) = e_o (ctx.A.t1 z)` and `z ∉ {C_D[i], t0 C_D[i]}`!
      have hnot_CD : ∀ c ∈ ctx.C_D, z.1 ≠ c ∧ z.1 ≠ ctx.A.t0 c := fun c hc => by
        refine ⟨fun heq => ctx.hCD_sep' (.trans _ z.1 _ (heq ▸ ctx.hACV.hCD_in c hc) hs.symm),
          fun heq => ctx.hCD_sep' (.trans _ z.1 _ (.trans _ c _ (ctx.hACV.hCD_in c hc)
            (heq ▸ .rel _ _ (Or.inl (Or.inl rfl)))) hs.symm)⟩
      rw [hcd_spec.2.2 z.1 hnot_CD]
      have ht0_s : ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out (ctx.A.t0 z.1) :=
        .trans _ z.1 _ hs (.rel _ _ (Or.inl (Or.inl rfl)))
      obtain ⟨hf0, _, hiter0, _, _, _⟩ := hface_o0 (ctx.A.t0 z.1) ((hCout_side _ _).mpr ht0_s)
      have ht0_e : M_out.t0 (e_o0 (e_cast z)) = e_o0 ⟨ctx.A.t0 z.1, hf0⟩ := by
        apply e_o0.symm.injective; apply Subtype.ext; rw [Equiv.symm_apply_apply]
        exact ht0_o0 (e_cast z)
      have hfs1 := hiter0 1
      simp only [Function.iterate_one] at hfs1
      change (e_o0.symm (M_out.t1 (e_o0 (e_cast z)))).1 = ctx.A.t1 z.1
      have hmt1 : M_out.t1 (e_o0 (e_cast z)) = M_out.faceStep (e_o0 ⟨ctx.A.t0 z.1, hf0⟩) := by
        change _ = M_out.t1 (M_out.t0 (e_o0 ⟨ctx.A.t0 z.1, hf0⟩))
        rw [← ht0_e, hMov.1.t0_t0]
      rw [hmt1, hfs1]
      change ctx.A.t1 (ctx.A.t0 (ctx.A.t0 z.1)) = ctx.A.t1 z.1
      rw [ctx.hAv.1.t0_t0]
    · -- `¬ Side_out z`, so `Side_out (t2 z)`, forcing `OnCycle C_D z`, so `z = C_D[i]` or `z = t0 C_D[i]`!
      have ht2_s : ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out (ctx.A.t2 z.1) :=
        z.2.resolve_left hs
      have hon : ctx.A.toMap.OnCycle ctx.C_D z.1 := by
        by_contra hnot
        have hnot2 : ¬ ctx.A.toMap.OnCycle ctx.C_D (ctx.A.t2 z.1) := fun ⟨c, hc, hse⟩ =>
          hnot ⟨c, hc, hse.trans (ctx.A.sameEdge_t2 z.1).symm⟩
        exact hs (.trans _ (ctx.A.t2 z.1) _ ht2_s (.rel _ _ (Or.inr ⟨(ctx.hAv.1.t2_t2 z.1).symm, hnot2⟩)))
      obtain ⟨c, hc, hse⟩ := hon
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      have hget_fD : ∀ r : Fin ctx.C_D.length, (e_o.symm (M_out.faceStep^[r.1] f_D_o)).1 = ctx.C_D[r] := fun r => by
        rw [he_o_symm]
        have h1 := (hiter_fD0 ⟨r.1, by simp [r.2]⟩).1
        simpa [C_out, ctx.hAv.1.t2_t2] using h1
      rcases (ctx.A.sameEdge_iff ctx.hAv.1).mp hse with h1 | h2 | h3 | h4
      · -- `z.1 = C_D[i]`:
        let ip : Fin ctx.C_D.length := ⟨(i + ctx.C_D.length - 1) % ctx.C_D.length, Nat.mod_lt _ hL⟩
        have hip_nxt : (ip.1 + 1) % ctx.C_D.length = i := by
          dsimp only [ip]
          rw [Nat.mod_add_mod, show i + ctx.C_D.length - 1 + 1 = i + ctx.C_D.length by wr_omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        have hstep_ip : M_out.faceStep (M_out.faceStep^[ip.1] f_D_o) = M_out.faceStep^[i] f_D_o := by
          have hmod := M_out.toMap.faceStep_iterate_mod_faceLength f_D_o (ip.1 + 1)
          rw [hfl_fD, List.length_map, hip_nxt] at hmod
          rw [← Function.iterate_succ_apply' M_out.faceStep]; exact hmod.symm
        have heq_z : e_o z = M_out.faceStep^[i] f_D_o := by
          apply e_o.symm.injective; apply Subtype.ext; rw [Equiv.symm_apply_apply, hget_fD ⟨i, hi⟩]; exact h1
        have ht1_eq : M_out.t1 (e_o z) = M_out.t0 (M_out.faceStep^[ip.1] f_D_o) := by
          rw [heq_z, ← hstep_ip]; change M_out.t1 (M_out.t1 (M_out.t0 _)) = _; rw [hMov.1.t1_t1]
        rw [ht1_eq, h1]
        have hcd : LiftInputData.cdT1Aux ctx.A.toMap ctx.C_D (ctx.C_D[i]'hi) = ctx.A.t0 ctx.C_D[ip] :=
          hcd_spec.2.1 ⟨i, hi⟩
        rw [hcd]
        have ht0_ip : (e_o.symm (M_out.t0 (M_out.faceStep^[ip.1] f_D_o))).1 = ctx.A.t0 ctx.C_D[ip] := by
          have h0 := ht0_o0 (e_o0.symm (M_out.faceStep^[ip.1] f_D_o))
          simp only [Equiv.apply_symm_apply] at h0
          rw [he_o_symm, h0]; exact congrArg ctx.A.t0 (hget_fD ip)
        exact ht0_ip
      · -- `z.1 = t0 C_D[i]`:
        let inxt : Fin ctx.C_D.length := ⟨(i + 1) % ctx.C_D.length, Nat.mod_lt _ hL⟩
        have hstep_i : M_out.faceStep (M_out.faceStep^[i] f_D_o) = M_out.faceStep^[inxt.1] f_D_o := by
          have hmod := M_out.toMap.faceStep_iterate_mod_faceLength f_D_o (i + 1)
          rw [hfl_fD, List.length_map] at hmod
          rw [← Function.iterate_succ_apply' M_out.faceStep]; exact hmod.symm
        have heq_z : e_o z = M_out.t0 (M_out.faceStep^[i] f_D_o) := by
          apply e_o.symm.injective; apply Subtype.ext; rw [Equiv.symm_apply_apply]
          have h0 := ht0_o0 (e_o0.symm (M_out.faceStep^[i] f_D_o))
          simp only [Equiv.apply_symm_apply] at h0
          rw [he_o_symm, h0, h2]; exact congrArg ctx.A.t0 (hget_fD ⟨i, hi⟩).symm
        rw [heq_z]
        change (e_o.symm (M_out.faceStep (M_out.faceStep^[i] f_D_o))).1 = _
        rw [hstep_i, hget_fD inxt, h2]
        exact (hcd_spec.1 ⟨i, hi⟩).symm
      · exfalso; exact hs (h3 ▸ ctx.hCD_out' _ (List.getElem_mem hi))
      · exfalso
        exact hs (.trans _ (ctx.A.t2 (ctx.C_D[i]'hi)) _ (ctx.hCD_out' _ (List.getElem_mem hi))
          (h4 ▸ .rel _ _ (Or.inl (Or.inl rfl))))
  -- Build `Map.Iso M_G.toMap M_out.toMap`:
  have hkeep_t0 : ∀ z, keepOut z → keepOut (ctx.A.t0 z) := fun z hz => by
    rcases hz with h1 | h2
    · left; exact .trans _ z _ h1 (.rel _ _ (Or.inl (Or.inl rfl)))
    · right
      have hcomm : ctx.A.t2 (ctx.A.t0 z) = ctx.A.t0 (ctx.A.t2 z) := (ctx.hAv.1.t0_t2 z).symm
      rw [hcomm]; exact .trans _ (ctx.A.t2 z) _ h2 (.rel _ _ (Or.inl (Or.inl rfl)))
  have hkeep_t2 : ∀ z, keepOut z → keepOut (ctx.A.t2 z) := fun z hz => by
    rcases hz with h1 | h2
    · right; rwa [ctx.hAv.1.t2_t2]
    · left; exact h2
  have hkeep_cdT1 : ∀ z, keepOut z → keepOut (LiftInputData.cdT1Aux ctx.A.toMap ctx.C_D z) := fun z hz => by
    rw [← ht1_o ⟨z, hz⟩]; exact (e_o.symm _).2
  let iso : Map.Iso M_G.toMap M_out.toMap :=
    { equiv := eqv
      map_t0 := fun x => by
        let zx := e_ks x
        have hlt : ks.idxOf (ctx.A.t0 zx.1) < ks.length := List.idxOf_lt_length_of_mem ((hks_mem _).mpr (hkeep_t0 zx.1 zx.2))
        have ht0_MG : M_G.t0 x = ⟨ks.idxOf (ctx.A.t0 zx.1), hlt⟩ := by
          dsimp only [M_G, LiftInputData.M_out_G, zx, e_ks, Equiv.coe_fn_mk]
          exact dite_eq_left hlt
        rw [ht0_MG]
        apply e_o.symm.injective; apply Subtype.ext
        change (e_o.symm (e_o (e_ks ⟨ks.idxOf (ctx.A.t0 zx.1), hlt⟩))).1 = (e_o.symm (M_out.t0 (e_o zx))).1
        rw [Equiv.symm_apply_apply]
        have h0 : (e_o.symm (M_out.t0 (e_o zx))).1 = ctx.A.t0 zx.1 := by
          rw [he_o_symm]; exact ht0_o0 (e_cast zx)
        rw [h0]
        exact List.getElem_idxOf hlt
      map_t1 := fun x => by
        let zx := e_ks x
        have hlt : ks.idxOf (LiftInputData.cdT1Aux ctx.A.toMap ctx.C_D zx.1) < ks.length :=
          List.idxOf_lt_length_of_mem ((hks_mem _).mpr (hkeep_cdT1 zx.1 zx.2))
        have ht1_MG : M_G.t1 x = ⟨ks.idxOf (LiftInputData.cdT1Aux ctx.A.toMap ctx.C_D zx.1), hlt⟩ := by
          dsimp only [M_G, LiftInputData.M_out_G, zx, e_ks, Equiv.coe_fn_mk]
          exact dite_eq_left hlt
        rw [ht1_MG]
        apply e_o.symm.injective; apply Subtype.ext
        change (e_o.symm (e_o (e_ks ⟨ks.idxOf _, hlt⟩))).1 = (e_o.symm (M_out.t1 (e_o zx))).1
        rw [Equiv.symm_apply_apply, ht1_o zx]
        exact List.getElem_idxOf hlt
      map_t2 := fun x => by
        let zx := e_ks x
        have hlt : ks.idxOf (ctx.A.t2 zx.1) < ks.length := List.idxOf_lt_length_of_mem ((hks_mem _).mpr (hkeep_t2 zx.1 zx.2))
        have ht2_MG : M_G.t2 x = ⟨ks.idxOf (ctx.A.t2 zx.1), hlt⟩ := by
          dsimp only [M_G, LiftInputData.M_out_G, zx, e_ks, Equiv.coe_fn_mk]
          exact dite_eq_left hlt
        rw [ht2_MG]
        apply e_o.symm.injective; apply Subtype.ext
        change (e_o.symm (e_o (e_ks ⟨ks.idxOf _, hlt⟩))).1 = (e_o.symm (M_out.t2 (e_o zx))).1
        rw [Equiv.symm_apply_apply]
        have h0 : (e_o.symm (M_out.t2 (e_o zx))).1 = ctx.A.t2 zx.1 := by
          rw [he_o_symm]; exact ht2_o0 (e_cast zx)
        rw [h0]
        exact List.getElem_idxOf hlt }
  have hMG_χ : M_G.eulerChar = 2 := by
    have := iso.eulerChar_eq; exact this.trans hMoχ
  refine ⟨M_out, e_o, f_D_o, iso, hMov, hMoχ, hMG_χ, hks_mem,
    fun x => by simp [iso, eqv, e_ks],
    fun z hz => ⟨List.idxOf_lt_length_of_mem ((hks_mem z).mpr hz), by
      change e_o (e_ks ⟨ks.idxOf z, _⟩) = e_o ⟨z, hz⟩
      congr 1; exact Subtype.ext (List.getElem_idxOf _)⟩,
    fun z => hlab_o0 (e_cast z),
    fun x => by
      change some (ctx.D.toG (LiftInputData.flagLab ctx.R_cap ks[x])) =
        (M_out.lab (e_o0 (e_cast (e_ks x)))).map ctx.D.toG
      rw [hlab_o0 (e_cast (e_ks x))]
      change some (ctx.D.toG (LiftInputData.flagLab ctx.R_cap ks[x])) = (ctx.A.lab ks[x]).map ctx.D.toG
      rw [ctx.hlab_eq]; rfl,
    by rw [hfl_fD]; exact List.length_map _,
    fun i => by
      have h1 := hiter_fD0 ⟨i.1, by simp [i.2]⟩
      refine ⟨by rw [he_o_symm]; simpa [C_out, ctx.hAv.1.t2_t2] using h1.1, ?_⟩
      simpa [C_out, (ctx.hAv.2.1 _).2] using h1.2,
    fun f hf => by
      obtain ⟨hf0, hne, hiter, hfl, hsf, happ⟩ := hface_o0 f ((hCout_side _ _).mpr hf)
      exact ⟨(hkeep_iff f).mp hf0, hne, fun n => by rw [he_o_symm]; exact hiter n, hfl, fun w => hsf (e_cast w), happ⟩⟩

/-! ## Section 3: Non-vortex cell cleanliness, `R_new`, `4 ≤ D_algo.length`, and
`R_G_algo.IsRendition` -/

/-- Every `≥ 1`-terminal `SideOut` cell `c` of `R_cap` satisfies `cellMeetsRemAlgo c = false`, has
all terminals unmarked, has `c.ports.length ≤ 3`, and every vertex of `c` is active, non-remaining,
non-`C'`, and non-extJ-private. -/
private theorem sideOut_cell_clean (ctx : Phase4Ctx) {c : Cell} (hc : c ∈ ctx.R_cap.cells)
    (hcf : c.face < ctx.A.F) (hs : ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out ⟨c.face, hcf⟩)
    (hpos : 0 < c.ports.length) :
    ctx.D.cellMeetsRemAlgo c = false ∧
    c.ports.length ≤ 3 ∧
    (∀ p ∈ c.ports, ctx.D.isMarkAlgo ctx.R_cap p = false ∧
      ¬ (ctx.D.J.n ≤ p ∧ p < ctx.D.baseG) ∧ p ∈ ctx.B_cap) ∧
    (∀ v ∈ c.verts, ctx.D.IsActiveAlgoVert ctx.hD v ∧ ctx.D.isRemVAlgo v = false ∧
      ¬ (ctx.D.J.n ≤ v ∧ v < ctx.D.baseG) ∧
      ¬ (v < ctx.D.J.n ∧ ∃ j : Fin ctx.I.kExt, ∃ x < (ctx.I.PJext j).graph.n,
        ctx.I.A_J.emb ctx.I.extList[j] x = v ∧ v ∉ ctx.I.R)) ∧
    (∀ e ∈ c.edges, ctx.D.capKind.getD e 0 ≠ 1) := by
  classical
  have hc_props := ctx.hR_rend.2.2.2.2.1 c hc
  have hc_neq_out : ¬ ctx.A.SameFace ctx.f_out ⟨c.face, hcf⟩ := fun h =>
    ctx.hR_rend.2.2.2.2.2.1 c hc hcf ctx.f_out.2 h.symm
  -- Every terminal `p ∈ c.ports` appears on `c.face` (which is `≠ f_out` and on `Side_out`), so `p`
  -- is unmarked and `∉ C'`!
  have hport_clean : ∀ p ∈ c.ports, ctx.D.isMarkAlgo ctx.R_cap p = false ∧
      ¬ (ctx.D.J.n ≤ p ∧ p < ctx.D.baseG) ∧ p ∈ ctx.B_cap := by
    intro p hp
    obtain ⟨_, happ⟩ := hc_props.2.2.2
    obtain ⟨r, hsf_r, pos, _, _, hlab_r⟩ := happ
    obtain ⟨ip, hip, rfl⟩ := List.mem_iff_getElem.mp hp
    let w := ctx.A.faceStep^[pos ⟨ip, hip⟩] r
    have hsf_cw : ctx.A.SameFace ⟨c.face, hcf⟩ w := hsf_r.trans (ctx.A.sameFace_faceStep_iterate r _)
    have hw_lab : ctx.A.lab w = some (c.ports[ip]'hip) := hlab_r ⟨ip, hip⟩
    have hw_no_out : ∀ h : ctx.R_cap.outer < ctx.A.F, ¬ ctx.A.SameFace ⟨ctx.R_cap.outer, h⟩ w := fun _ h =>
      hc_neq_out (h.trans hsf_cw.symm)
    have hw_side_out : ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out w := by
      dsimp only [Map.SameFaceSide] at hs ⊢
      exact Relation.EqvGen.trans _ ⟨c.face, hcf⟩ _ hs
        (@Relation.EqvGen.mono _ _ (ctx.A.toMap.faceStepOff (ctx.A.toMap.OnCycle ctx.C_D))
          (fun _ _ h => Or.inl h) _ _ (Map.sameFace_iff_eqvGen.mp hsf_cw))
    refine ⟨?_, ?_, (ctx.hDCS.1 _).mp ⟨w, hw_lab⟩⟩
    · by_contra hm
      have hmt : ctx.D.isMarkAlgo ctx.R_cap (c.ports[ip]'hip) = true := Bool.eq_true_of_not_eq_false hm
      have hw_in := ctx.hACV.hmark_in _ hmt w hw_lab hw_no_out
      exact ctx.hCD_sep' (.trans _ w _ hw_in hw_side_out.symm)
    · intro hC'
      have hfl : LiftInputData.flagLab ctx.R_cap w = c.ports[ip]'hip :=
        Option.some.inj ((ctx.hlab_eq w).symm.trans hw_lab)
      have hw_in := ctx.hACV.hC'_in w (hfl ▸ hC')
      exact ctx.hCD_sep' (.trans _ w _ hw_in hw_side_out.symm)
  have hcmr : ctx.D.cellMeetsRemAlgo c = false := by
    by_contra hne
    have hmt : ctx.D.cellMeetsRemAlgo c = true := Bool.eq_true_of_not_eq_false hne
    have hp0 : c.ports[0]'hpos ∈ c.ports := List.getElem_mem hpos
    have hmark0 : ctx.D.isMarkAlgo ctx.R_cap (c.ports[0]'hpos) = true := by
      simp only [LiftInputData.isMarkAlgo, decide_eq_true_eq]
      exact Or.inr (Or.inr ⟨c, hc, hmt, hp0⟩)
    rw [(hport_clean _ hp0).1] at hmark0; cases hmark0
  have hle3 : c.ports.length ≤ 3 := by
    rcases ctx.hDCS.2.1 c hc with ⟨N, ⟨w, hw_lt, hw_notB, hw_nbrs⟩, hc_grp⟩ | ⟨e, ⟨j, hj1, hj2, hje⟩, hc_adj⟩
    · have h3 : (omittedCompNbrs ctx.D.G_cap_algo ctx.B_cap w).card ≤ 3 := by
        have hlt4 : (omittedCompNbrs ctx.D.G_cap_algo ctx.B_cap w).card < 4 :=
          ctx.hBG.1.2.2.1 w hw_lt hw_notB
        wr_omega
      rw [← List.toFinset_card_of_nodup hc_props.1, hc_grp.1, ← hw_nbrs]; exact h3
    · -- `c.ports` has at most 2 elements (the endpoints of `e = s(a, b)`):
      have hsub : c.ports.toFinset ⊆ {(ctx.D.G_cap_algo.edge j).1, (ctx.D.G_cap_algo.edge j).2} := by
        intro x hx; rw [List.mem_toFinset] at hx
        have := (hc_adj.1 x).mp hx; rw [← hje, Sym2.mem_iff] at this
        change x ∈ ({(ctx.D.G_cap_algo.edge j).1, (ctx.D.G_cap_algo.edge j).2} : Finset ℕ)
        rw [Finset.mem_insert, Finset.mem_singleton]
        exact this
      rw [← List.toFinset_card_of_nodup hc_props.1]
      exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_le_two (by wr_omega))
  have hno_k1 : ∀ e ∈ c.edges, ctx.D.capKind.getD e 0 ≠ 1 := fun e he hk1 => by
    have hmt : ctx.D.cellMeetsRemAlgo c = true := by
      simp only [LiftInputData.cellMeetsRemAlgo, decide_eq_true_eq]; exact Or.inl ⟨e, he, hk1⟩
    rw [hcmr] at hmt; cases hmt
  have hverts_clean : ∀ v ∈ c.verts, ctx.D.IsActiveAlgoVert ctx.hD v ∧ ctx.D.isRemVAlgo v = false ∧
      ¬ (ctx.D.J.n ≤ v ∧ v < ctx.D.baseG) ∧
      ¬ (v < ctx.D.J.n ∧ ∃ j : Fin ctx.I.kExt, ∃ x < (ctx.I.PJext j).graph.n,
        ctx.I.A_J.emb ctx.I.extList[j] x = v ∧ v ∉ ctx.I.R) := by
    intro v hv
    by_cases hvp : v ∈ c.ports
    · obtain ⟨hnm, hnC', hvB⟩ := hport_clean v hvp
      have hnrem : ctx.D.isRemVAlgo v = false := by
        by_contra hr; have hrt := Bool.eq_true_of_not_eq_false hr
        have hmt : ctx.D.isMarkAlgo ctx.R_cap v = true := by
          simp only [LiftInputData.isMarkAlgo, decide_eq_true_eq]; exact Or.inr (Or.inl hrt)
        rw [hnm] at hmt; cases hmt
      exact ⟨ctx.D.mem_B_cap_active ctx.hD ctx.hBG hvB, hnrem, hnC', ctx.not_extJ_priv_of_mem_B hvB⟩
    · -- `v ∈ c.verts \ c.ports`: so `c` must be `IsCompGroupCell` with `N = c.ports.toFinset` nonempty!
      have hv_notB : v ∉ ctx.B_cap := fun hvB =>
        hvp (ctx.hR_rend.2.2.2.2.2.2.2.2.2.2.1 c hc v hv ((ctx.hDCS.1 v).mpr hvB))
      have hnrem : ctx.D.isRemVAlgo v = false := by
        by_contra hr; have hrt := Bool.eq_true_of_not_eq_false hr
        have hmt : ctx.D.cellMeetsRemAlgo c = true := by
          simp only [LiftInputData.cellMeetsRemAlgo, decide_eq_true_eq]; exact Or.inr ⟨v, hv, hrt, hvp⟩
        rw [hcmr] at hmt; cases hmt
      have hnC' : ¬ (ctx.D.J.n ≤ v ∧ v < ctx.D.baseG) := fun hC' => by
        have hvC' : v ∈ ctx.D.C' := by
          simp only [LiftInputData.C', List.mem_map, List.mem_range]
          exact ⟨v - ctx.D.J.n, by unfold LiftInputData.baseG at hC'; wr_omega, by wr_omega⟩
        exact hv_notB ((ctx.D.disk_bag_transport ctx.hD ctx.hBG).2.2.2.2.2.1 v hvC')
      -- Since `N = c.ports.toFinset` is nonempty and `v ∈ omittedComp` with nbrs `N`, `v` has an incident edge in `G_cap_algo`!
      have hadj_v : ∃ w, ctx.D.G_cap_algo.adj.Adj v w := by
        rcases ctx.hDCS.2.1 c hc with ⟨N, _, hc_grp⟩ | ⟨_, _, hc_adj⟩
        · have hv_om : v < ctx.D.G_cap_algo.n ∧ v ∉ ctx.B_cap ∧ omittedCompNbrs ctx.D.G_cap_algo ctx.B_cap v = N := by
            rcases (hc_grp.2.1 v).mp hv with hN | hom
            · exact (hvp (List.mem_toFinset.mp (hc_grp.1.symm ▸ hN))).elim
            · exact hom
          have hp0_N : c.ports[0]'hpos ∈ omittedCompNbrs ctx.D.G_cap_algo ctx.B_cap v := by
            rw [hv_om.2.2, ← hc_grp.1, List.mem_toFinset]; exact List.getElem_mem hpos
          obtain ⟨_, _, u, _, hreach, hu_adj⟩ := Finset.mem_filter.mp hp0_N
          obtain ⟨q⟩ := hreach
          cases q with
          | nil => exact ⟨_, hu_adj⟩
          | cons hstep _ => exact ⟨_, hstep⟩
        · exact (hvp ((hc_adj.1 v).mpr ((hc_adj.2.1 v).mp hv))).elim
      obtain ⟨w, hvw⟩ := hadj_v
      exact ⟨(ctx.D.G_cap_algo_adj_active ctx.hD hvw).1, hnrem, hnC', ctx.not_extJ_priv_of_adj hvw⟩
  exact ⟨hcmr, hle3, hport_clean, hverts_clean, hno_k1⟩

/-- Every vertex `v` appearing on a `SideOut` flag of `R_cap.map` belongs to `B_cap`, avoids `C'`
and old exterior `P_J` private vertices, is either unmarked (hence `isRemVAlgo v = false`) or lies
in `Ω ⊆ R`, and maps via `psiFromAlgo` into `M_cyl.V_ext` with `D.toG v = toG I (psiFromAlgo v)`. -/
private theorem sideOut_flag_good (ctx : Phase4Ctx) {z : Fin ctx.A.F}
    (hs : ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out z) :
    let v := LiftInputData.flagLab ctx.R_cap z
    let u := ctx.D.psiFromAlgo ctx.hD v
    v ∈ ctx.B_cap ∧
    ctx.D.IsActiveAlgoVert ctx.hD v ∧
    ¬ (ctx.D.J.n ≤ v ∧ v < ctx.D.baseG) ∧
    ¬ (v < ctx.D.J.n ∧ ∃ j : Fin ctx.I.kExt, ∃ x < (ctx.I.PJext j).graph.n,
      ctx.I.A_J.emb ctx.I.extList[j] x = v ∧ v ∉ ctx.I.R) ∧
    (v ∈ ctx.D.R ∨ (ctx.D.baseG ≤ v ∧ ∃ j : Fin ctx.I.kExt, ∃ x < (ctx.I.PGext j).graph.n,
      ctx.D.baseG + ctx.D.A_G.emb ctx.I.extList[j] x = v ∧ ctx.D.A_G.emb ctx.I.extList[j] x ∉ ctx.D.R)) ∧
    u ∈ ctx.M_cyl.V_ext ∧
    u < ctx.I.M_graph.n ∧
    nonRemNonDummy ctx.I u ∧
    ctx.D.toG v = toG ctx.I u ∧
    ctx.D.toG v < ctx.D.G.n ∧
    ¬ isDummyM ctx.I u ∧
    (∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i → u ∈ remVerts ctx.I i → u ∈ ctx.I.ports i) := by
  intro v u
  have hz_lab : ctx.A.lab z = some v := ctx.hlab_eq z
  have hvB : v ∈ ctx.B_cap := (ctx.hDCS.1 v).mp ⟨z, hz_lab⟩
  have hv_act : ctx.D.IsActiveAlgoVert ctx.hD v := ctx.D.mem_B_cap_active ctx.hD ctx.hBG hvB
  have hv_nC' : ¬ (ctx.D.J.n ≤ v ∧ v < ctx.D.baseG) := fun hC' =>
    ctx.hCD_sep' (.trans _ z _ (ctx.hACV.hC'_in z hC') hs.symm)
  have hv_nextJ := ctx.not_extJ_priv_of_mem_B hvB
  have hu_BI : u ∈ ctx.B_I := Finset.mem_image_of_mem _ hvB
  have hu_Vext : u ∈ ctx.M_cyl.V_ext := by
    rw [MixedCylinder.V_ext, ctx.hM_cyl_B, Finset.mem_sdiff]
    refine ⟨hu_BI, fun huC' => ?_⟩
    rw [List.mem_toFinset] at huC'
    have hu_rng := ctx.I.mem_C'_iff.mp huC'
    have hu_lt_base : u < ctx.D.baseG := by
      have hIC : ctx.I.C.length = ctx.D.mC := by change ctx.I.C.length = ctx.D.C.length; rw [ctx.D.C_eq ctx.hD]
      have hIJ : ctx.I.J.n = ctx.D.J.n := rfl
      unfold LiftInputData.baseG; wr_omega
    have hv_eq_u : v = u := by
      rw [← ctx.hinv_B v hvB]; exact ctx.D.psiToAlgo_of_lt_baseG ctx.hD hu_lt_base
    have hIC : ctx.I.C.length = ctx.D.mC := by change ctx.I.C.length = ctx.D.C.length; rw [ctx.D.C_eq ctx.hD]
    have hIJ : ctx.I.J.n = ctx.D.J.n := rfl
    exact hv_nC' ⟨by wr_omega, by unfold LiftInputData.baseG; wr_omega⟩
  have hv_case : v ∈ ctx.D.R ∨ ctx.D.isRemVAlgo v = false := by
    by_cases hrem : ctx.D.isRemVAlgo v = false
    · exact Or.inr hrem
    · left
      have hrt : ctx.D.isRemVAlgo v = true := Bool.eq_true_of_not_eq_false hrem
      have hmt : ctx.D.isMarkAlgo ctx.R_cap v = true := by
        simp only [LiftInputData.isMarkAlgo, decide_eq_true_eq]; exact Or.inr (Or.inl hrt)
      have hsf_out : ctx.A.SameFace ctx.f_out z := by
        by_contra hno
        have hno' : ∀ h : ctx.R_cap.outer < ctx.A.F, ¬ ctx.A.SameFace ⟨ctx.R_cap.outer, h⟩ z := fun _ h => hno h
        exact ctx.hCD_sep' (.trans _ z _ (ctx.hACV.hmark_in v hmt z hz_lab hno') hs.symm)
      -- Since `z` lies on `f_out`, its label `v` belongs to `D.Ω ⊆ D.R`!
      obtain ⟨hfo, hfo_len, hfo_lab⟩ := ctx.hDM.2.1
      have hget_Ω : ∃ i : Fin ctx.D.Ω.length, ctx.A.lab (ctx.A.faceStep^[i.1] ctx.f_out) = some v := by
        rcases (ctx.hAv.1.sameFace_iff_orbits (x := ctx.f_out) (y := z)).mp hsf_out with ⟨k, rfl⟩ | h2
        · refine ⟨⟨k % ctx.D.Ω.length, Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega)⟩, ?_⟩
          have hmod := ctx.A.toMap.faceStep_iterate_mod_faceLength ctx.f_out k
          rw [show ctx.A.faceLength ctx.f_out = ctx.D.Ω.length from hfo_len] at hmod
          rw [hmod]; exact hz_lab
        · obtain ⟨k, hk⟩ := ctx.hAv.1.sameFaceOrbit_t0_iff.mp h2
          have hlab_t0 : ctx.A.lab (ctx.A.t0 z) = some (ctx.D.Ω[k % ctx.D.Ω.length]'(Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega))) := by
            have hmod := ctx.A.toMap.faceStep_iterate_mod_faceLength ctx.f_out k
            rw [show ctx.A.faceLength ctx.f_out = ctx.D.Ω.length from hfo_len] at hmod
            rw [← hk, ← hmod]; exact hfo_lab ⟨k % ctx.D.Ω.length, Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega)⟩
          have hstep_z : ctx.A.faceStep (ctx.A.t0 z) = ctx.A.t1 z := by
            change ctx.A.t1 (ctx.A.t0 (ctx.A.t0 z)) = ctx.A.t1 z; rw [ctx.hAv.1.t0_t0]
          have hlab_next : ctx.A.lab (ctx.A.faceStep^[k + 1] ctx.f_out) = some v := by
            rw [Function.iterate_succ_apply' ctx.A.faceStep, hk, hstep_z, (ctx.hAv.2.1 z).1]; exact hz_lab
          refine ⟨⟨(k + 1) % ctx.D.Ω.length, Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega)⟩, ?_⟩
          have hmod := ctx.A.toMap.faceStep_iterate_mod_faceLength ctx.f_out (k + 1)
          rw [show ctx.A.faceLength ctx.f_out = ctx.D.Ω.length from hfo_len] at hmod
          rw [hmod]; exact hlab_next
      obtain ⟨i, hi_lab⟩ := hget_Ω
      have hv_eq : ctx.D.Ω[i] = v := Option.some.inj ((hfo_lab i).symm.trans hi_lab)
      exact ctx.hD.2.2.1 (List.mem_toFinset.mpr (hv_eq ▸ List.getElem_mem i.2))
  rcases hv_case with hvR | hv_nrem
  · have hvJ : v < ctx.D.J.n := ctx.D.A_J.R_lt v hvR
    have hv_lt_base : v < ctx.D.baseG := by unfold LiftInputData.baseG; wr_omega
    have hu_eq : u = v := ctx.D.psiFromAlgo_of_lt_baseG ctx.hD hv_lt_base
    have hv_lt_M : v < ctx.I.M_graph.n := by
      rw [← ctx.I.G_cap_n_eq_M_graph_n]
      have h1 := ctx.D.psiFromAlgo_lt_G_cap ctx.hD hv_act
      rwa [show ctx.D.psiFromAlgo ctx.hD v = v from hu_eq] at h1
    have htoG_v : ctx.D.toG v = v := by unfold LiftInputData.toG; simp [hvJ]
    have hlift_v : toG ctx.I v = v := toG_of_mem_R ctx.I hvR
    have hnd : ¬ isDummyM ctx.I v := by
      rintro (hC' | ⟨_, _, _, _, _, hnr⟩)
      · have := (ctx.I.mem_C'_iff.mp hC').1; change ctx.D.J.n ≤ v at this; wr_omega
      · exact hnr hvR
    refine ⟨hvB, hv_act, hv_nC', hv_nextJ, Or.inl hvR, hu_Vext, hu_eq.symm ▸ hv_lt_M,
      Or.inl (hu_eq.symm ▸ hvR), by rw [hu_eq, htoG_v, hlift_v],
      by rw [htoG_v]; exact ctx.D.A_G.R_lt v hvR, hu_eq.symm ▸ hnd, ?_⟩
    intro i _ ⟨x, hx, hxu⟩
    have hmem := (ctx.I.A_J.emb_mem_R i x hx).mp (hxu.symm ▸ hu_eq.symm ▸ hvR)
    obtain ⟨p, hp, hpx⟩ := hmem
    have hpu : p = u := by rw [← hxu, ← hpx, ctx.I.A_J.emb_port i p hp]
    exact hpu ▸ hp
  · obtain ⟨hu_lt, hu_nrd, htoG_eq, htoG_lt, hu_nd, hu_nrem, hv_gd⟩ :=
      ctx.good_vert_spec hv_act hv_nrem hv_nC' hv_nextJ
    exact ⟨hvB, hv_act, hv_nC', hv_nextJ, hv_gd, hu_Vext, hu_lt, hu_nrd, htoG_eq, htoG_lt, hu_nd,
      fun i hrem hrv => (hu_nrem i hrem hrv).elim⟩

/-- If a vertex `v` appears on a `SideOut` flag and `v ∉ D_algo`, then EVERY flag of `R_cap.map`
with label `v` lies on `SideOut`! -/
private theorem not_on_CD_all_flags_sideOut (ctx : Phase4Ctx) {v : ℕ}
    (hv_out : ∃ z₀ : Fin ctx.A.F, ctx.A.lab z₀ = some v ∧ ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out z₀)
    (hv_notD : v ∉ ctx.D_algo) :
    ∀ z : Fin ctx.A.F, ctx.A.lab z = some v → ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out z := by
  obtain ⟨z₀, hz₀_lab, hz₀_s⟩ := hv_out
  intro z hz_lab
  have hsv : ctx.A.SameVertex z₀ z := ctx.hAv.2.2 z₀ z v hz₀_lab hz_lab
  have hstep : ∀ a b : Fin ctx.A.F, ctx.A.vStep a b →
      ctx.A.lab a = some v → ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out a →
      ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out b := by
    intro a b hab ha_lab ha_s
    rcases hab with rfl | rfl
    · exact .trans _ a _ ha_s (.rel _ _ (Or.inl (Or.inr rfl)))
    · have hnot_on : ¬ ctx.A.toMap.OnCycle ctx.C_D a := by
        rintro ⟨c, hc, hse⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
        have hlab_c : ctx.A.lab (ctx.C_D[i]'hi) = some v ∨
            ctx.A.lab (ctx.A.t0 (ctx.C_D[i]'hi)) = some v := by
          rcases (ctx.A.sameEdge_iff ctx.hAv.1).mp hse with h1 | h2 | h3 | h4
          · left; rw [← h1]; exact ha_lab
          · right; rw [← h2]; exact ha_lab
          · left; rw [← (ctx.hAv.2.1 _).2, ← h3]; exact ha_lab
          · right; rw [← (ctx.hAv.2.1 _).2, ← ctx.hAv.1.t0_t2, ← h4]; exact ha_lab
        rcases hlab_c with h1 | h2
        · have hvD : v ∈ ctx.D_algo := by
            rw [ctx.hACV.hD_eq, List.mem_map]
            exact ⟨ctx.C_D[i]'hi, List.getElem_mem hi, Option.some.inj ((ctx.hlab_eq _).symm.trans h1)⟩
          exact hv_notD hvD
        · let inxt : Fin ctx.C_D.length := ⟨(i + 1) % ctx.C_D.length, Nat.mod_lt _ ctx.hACV.hCD_cyc.1⟩
          have hsv_nxt : ctx.A.SameVertex (ctx.A.t0 (ctx.C_D[i]'hi)) ctx.C_D[inxt] :=
            ctx.hACV.hCD_cyc.2.2.2 ⟨i, hi⟩
          have hlab_nxt : ctx.A.lab ctx.C_D[inxt] = some v :=
            (ctx.hAv.lab_eq_of_sameVertex hsv_nxt).symm.trans h2
          have hvD : v ∈ ctx.D_algo := by
            rw [ctx.hACV.hD_eq, List.mem_map]
            exact ⟨ctx.C_D[inxt], List.getElem_mem inxt.2, Option.some.inj ((ctx.hlab_eq _).symm.trans hlab_nxt)⟩
          exact hv_notD hvD
      exact .trans _ a _ ha_s (.rel _ _ (Or.inr ⟨rfl, hnot_on⟩))
  -- Induct on `Relation.EqvGen ctx.A.vStep z₀ z`:
  have heqv : Relation.EqvGen ctx.A.vStep z₀ z := Map.sameVertex_iff_eqvGen.mp hsv
  have hgen : ∀ a b : Fin ctx.A.F, Relation.EqvGen ctx.A.vStep a b →
      ctx.A.lab a = some v →
      (ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out a ↔ ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out b) := by
    intro a b h
    induction h with
    | refl _ => intro _; exact Iff.rfl
    | symm x y hxy ih =>
      intro hy
      have hx : ctx.A.lab x = some v := (ctx.hAv.lab_eq_of_sameVertex (Map.sameVertex_iff_eqvGen.mpr hxy)).trans hy
      exact (ih hx).symm
    | trans x y w hxy hyw ih1 ih2 =>
      intro hx
      have hy : ctx.A.lab y = some v := (ctx.hAv.lab_eq_of_sameVertex (Map.sameVertex_iff_eqvGen.mpr hxy)).symm.trans hx
      exact (ih1 hx).trans (ih2 hy)
    | rel x y hxy =>
      intro hx
      have hy : ctx.A.lab y = some v := by
        rcases hxy with rfl | rfl
        · exact (ctx.hAv.2.1 x).1.trans hx
        · exact (ctx.hAv.2.1 x).2.trans hx
      have hyx : ctx.A.vStep y x := by
        rcases hxy with rfl | rfl
        · exact Or.inl (ctx.hAv.1.t1_t1 x).symm
        · exact Or.inr (ctx.hAv.1.t2_t2 x).symm
      exact ⟨hstep x y hxy hx, hstep y x hyx hy⟩
  exact (hgen z₀ z heqv hz₀_lab).mp hz₀_s

/-- Helper: every non-`cE_M`, non-remaining edge `eM` of `I.M_graph` comes from a unique
`capKind ∈ {0, 2}` edge `e` of `G_cap_algo` with `capOrig[e] = toGEdgeIdx I eM.1`! -/
private theorem exists_capEdge_of_M_edge (ctx : Phase4Ctx) {eM : Fin ctx.I.M_graph.m}
    (hnot_cE : eM.1 ∉ ctx.I.cE_M)
    (hnot_rem : ∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i → ¬ isRemEdgeM ctx.I i eM.1) :
    ∃ e : Fin ctx.D.G_cap_algo.m,
      (ctx.D.capKind.getD e.1 0 = 0 ∨ ctx.D.capKind.getD e.1 0 = 2) ∧
      ctx.D.capOrig.getD e.1 0 = toGEdgeIdx ctx.I eM.1 ∧
      ctx.D.G_cap_algo.edge e =
        (ctx.D.psiToAlgo ctx.hD (ctx.I.M_graph.edge eM).1,
         ctx.D.psiToAlgo ctx.hD (ctx.I.M_graph.edge eM).2) := by
  classical
  have hArr := ctx.hD.2.2.2.2.2.2.2.2.2.2
  obtain ⟨heG_lt, h1_nrd, h2_nrd, hGed, hnot_remG⟩ := toGEdgeIdx_spec ctx.I hnot_rem
  wr_set eG : Fin ctx.D.G.m := ⟨toGEdgeIdx ctx.I eM.1, heG_lt⟩
  have hlen_t : ctx.D.capEdgesTagged.length = ctx.D.G_cap_algo.m := by
    change ctx.D.capEdgesTagged.length = (ctx.D.capEdgesTagged.map Prod.fst).length
    rw [List.length_map]
  rcases ctx.D.A_G.edge_cover eG with ⟨b, hb⟩ | ⟨i, f, hf⟩
  · -- Base edge `b` (`kind = 0` in `capKeepJTagged`):
    let eJ : Fin ctx.I.J.m := ctx.I.A_J.baseEdge b
    have hnot_cH : eJ.1 ∉ ctx.D.cH.edges := by
      intro hcH
      -- Then `eM` would be in `I.cE_M`!
      have hkm : ctx.I.keepMEdge eJ = true := by
        rw [ctx.I.keepMEdge_eq_true_iff]
        intro j f' hEq; exact ctx.I.A_J.base_piece_disjoint b ctx.I.extList[j] f' hEq.symm
      have hmem : eJ ∈ (List.finRange ctx.I.J.m).filter ctx.I.keepMEdge :=
        List.mem_filter.mpr ⟨List.mem_finRange eJ, hkm⟩
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
      have hidx_M : idx < ctx.I.M_graph.m := by
        have hlen_cM : ctx.I.C_M_graph.m = ((List.finRange ctx.I.J.m).filter ctx.I.keepMEdge).length := by
          change (ctx.I.mKeepEdges).length = _; unfold LiftInput.mKeepEdges; exact List.length_map _
        have hle_M : ctx.I.C_M_graph.m ≤ ctx.I.M_graph.m := by
          change ctx.I.C_M_graph.edges.length ≤ (ctx.I.C_M_graph.edges ++ _).length
          rw [List.length_append]; wr_omega
        wr_omega
      let eM' : Fin ctx.I.M_graph.m := ⟨idx, hidx_M⟩
      have heM'_nrem : ∀ i' : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i' → ¬ isRemEdgeM ctx.I i' eM'.1 := by
        rintro i' _ ⟨_, f', hf'⟩
        exact ctx.I.A_J.base_piece_disjoint b i' f' (hget.symm.trans hf'.symm)
      have heM'_idx : toGEdgeIdx ctx.I eM'.1 = eG.1 :=
        (toGEdgeIdx_of_baseEdge ctx.I b hidx hget).trans (congrArg Fin.val hb)
      have heq := toGEdgeIdx_injOn ctx.I heM'_nrem hnot_rem heM'_idx
      have hin : eM.1 ∈ ctx.I.cE_M := by
        rw [← heq, ctx.I.mem_cE_M_iff]
        refine ⟨eM'.2, (ctx.I.isVortexEdgeM_eq_true_iff eM').mpr ⟨hidx, ?_⟩⟩
        change ((List.finRange ctx.I.J.m).filter ctx.I.keepMEdge)[idx].1 ∈ ctx.I.cH.edges
        rw [hget]; exact ctx.D.cH_eq ctx.hD ▸ hcH
      exact hnot_cE hin
    have how0 : ctx.D.ownerEJ.getD eJ.1 0 = 0 := ((hArr.2.2.2.2.2.2.2.2.2.1 eJ).1).mpr ⟨b, rfl⟩
    have htag_mem : (ctx.D.J.edges.getD eJ.1 (0, 0), 0, ctx.D.baseJtoG.getD eJ.1 0) ∈ ctx.D.capKeepJTagged := by
      unfold LiftInputData.capKeepJTagged
      rw [List.mem_filterMap]
      refine ⟨eJ.1, List.mem_range.mpr eJ.2, ?_⟩
      have hcond : eJ.1 ∉ ctx.D.cH.edges ∧ (ctx.D.ownerEJ.getD eJ.1 0 = 0 ∨ ctx.D.extFlag (ctx.D.ownerEJ.getD eJ.1 0 - 1) = false) :=
        ⟨hnot_cH, Or.inl how0⟩
      have hdec := decide_eq_true hcond
      dsimp only
      rw [ite_eq_left hdec]; simp only [how0, ↓reduceIte]
    have htag_all : (ctx.D.J.edges.getD eJ.1 (0, 0), 0, ctx.D.baseJtoG.getD eJ.1 0) ∈ ctx.D.capEdgesTagged := by
      unfold LiftInputData.capEdgesTagged
      exact List.mem_append_left _ (List.mem_append_left _ htag_mem)
    obtain ⟨idx, hidx, hget_t⟩ := List.mem_iff_getElem.mp htag_all
    let e : Fin ctx.D.G_cap_algo.m := ⟨idx, hlen_t ▸ hidx⟩
    have hk0 : ctx.D.capKind.getD e.1 0 = 0 := by
      unfold LiftInputData.capKind
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hidx), List.getElem_map, hget_t]
    have horig : ctx.D.capOrig.getD e.1 0 = toGEdgeIdx ctx.I eM.1 := by
      unfold LiftInputData.capOrig
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hidx), List.getElem_map, hget_t]
      change ctx.D.baseJtoG.getD (ctx.D.A_J.baseEdge b).1 0 = toGEdgeIdx ctx.I eM.1
      rw [hArr.2.2.2.2.2.2.2.2.2.2.2 b, hb]
    have hed : ctx.D.G_cap_algo.edge e =
        (ctx.D.psiToAlgo ctx.hD (ctx.I.M_graph.edge eM).1, ctx.D.psiToAlgo ctx.hD (ctx.I.M_graph.edge eM).2) := by
      obtain ⟨heG', hGed', eM2, heM2_nrem, heM2_idx, hM2_ed⟩ := ctx.capEdge_kind02_spec e.2 (Or.inl hk0)
      have heM_eq : eM2 = eM := toGEdgeIdx_injOn ctx.I heM2_nrem hnot_rem (heM2_idx.trans horig)
      subst heM_eq
      rw [hM2_ed]
      have hed_e : ctx.D.G_cap_algo.edge e = ctx.D.J.edge (ctx.D.A_J.baseEdge b) := by
        have h1 : ctx.D.G_cap_algo.edge e = (ctx.D.capEdgesTagged[idx]'hidx).1 := by
          change (ctx.D.capEdgesTagged.map Prod.fst)[idx]'(by rw [List.length_map]; exact hidx) = _
          exact List.getElem_map _
        rw [h1, hget_t]; exact List.getD_eq_getElem _ _ eJ.2
      have hact1 : ctx.D.IsActiveAlgoVert ctx.hD (ctx.D.G_cap_algo.edge e).1 := by
        rw [hed_e]
        exact Or.inl (lt_of_lt_of_le (ctx.hD.2.1.1 _ (List.getElem_mem (ctx.D.A_J.baseEdge b).2)).1 (Nat.le_add_right _ _))
      have hact2 : ctx.D.IsActiveAlgoVert ctx.hD (ctx.D.G_cap_algo.edge e).2 := by
        rw [hed_e]
        exact Or.inl (lt_of_lt_of_le (ctx.hD.2.1.1 _ (List.getElem_mem (ctx.D.A_J.baseEdge b).2)).2 (Nat.le_add_right _ _))
      rw [ctx.D.psiToAlgo_psiFromAlgo ctx.hD hact1, ctx.D.psiToAlgo_psiFromAlgo ctx.hD hact2]
    exact ⟨e, Or.inl hk0, horig, hed⟩
  · -- Piece edge `(i, f)` (`kind = 2` in `capExtGTagged`):
    have hext_i : ctx.I.IsExteriorPiece i := by
      by_contra hrem; exact hnot_remG i hrem f hf
    have how_i : ctx.D.ownerEG.getD eG.1 0 = i.1 + 1 := ((hArr.2.2.2.2.2.2.2.1 eG).2 i).mpr ⟨f, hf⟩
    have hef_i : ctx.D.extFlag i.1 = true := (ctx.D.extFlag_eq_true_iff ctx.hD i).mpr hext_i
    have htag_mem : ((ctx.D.fromG (ctx.D.G.edges.getD eG.1 (0, 0)).1,
        ctx.D.fromG (ctx.D.G.edges.getD eG.1 (0, 0)).2), 2, eG.1) ∈ ctx.D.capExtGTagged := by
      unfold LiftInputData.capExtGTagged
      rw [List.mem_filterMap]
      refine ⟨eG.1, List.mem_range.mpr eG.2, ?_⟩
      have hcond : 0 < ctx.D.ownerEG.getD eG.1 0 ∧ ctx.D.extFlag (ctx.D.ownerEG.getD eG.1 0 - 1) = true :=
        ⟨by wr_omega, by rw [how_i, Nat.add_sub_cancel]; exact hef_i⟩
      have hdec := decide_eq_true hcond
      dsimp only
      rw [ite_eq_left hdec]
    have htag_all : ((ctx.D.fromG (ctx.D.G.edges.getD eG.1 (0, 0)).1,
        ctx.D.fromG (ctx.D.G.edges.getD eG.1 (0, 0)).2), 2, eG.1) ∈ ctx.D.capEdgesTagged := by
      unfold LiftInputData.capEdgesTagged
      exact List.mem_append_left _ (List.mem_append_right _ htag_mem)
    obtain ⟨idx, hidx, hget_t⟩ := List.mem_iff_getElem.mp htag_all
    let e : Fin ctx.D.G_cap_algo.m := ⟨idx, hlen_t ▸ hidx⟩
    have hk2 : ctx.D.capKind.getD e.1 0 = 2 := by
      unfold LiftInputData.capKind
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hidx), List.getElem_map, hget_t]
    have horig : ctx.D.capOrig.getD e.1 0 = toGEdgeIdx ctx.I eM.1 := by
      unfold LiftInputData.capOrig
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hidx), List.getElem_map, hget_t]
    have hed : ctx.D.G_cap_algo.edge e =
        (ctx.D.psiToAlgo ctx.hD (ctx.I.M_graph.edge eM).1, ctx.D.psiToAlgo ctx.hD (ctx.I.M_graph.edge eM).2) := by
      obtain ⟨heG', hGed', eM2, heM2_nrem, heM2_idx, hM2_ed⟩ := ctx.capEdge_kind02_spec e.2 (Or.inr hk2)
      have heM_eq : eM2 = eM := toGEdgeIdx_injOn ctx.I heM2_nrem hnot_rem (heM2_idx.trans horig)
      subst heM_eq
      rw [hM2_ed]
      have hed_e : ctx.D.G_cap_algo.edge e =
          (ctx.D.fromG (ctx.D.G.edge eG).1, ctx.D.fromG (ctx.D.G.edge eG).2) := by
        have h1 : ctx.D.G_cap_algo.edge e = (ctx.D.capEdgesTagged[idx]'hidx).1 := by
          change (ctx.D.capEdgesTagged.map Prod.fst)[idx]'(by rw [List.length_map]; exact hidx) = _
          exact List.getElem_map _
        rw [h1, hget_t, List.getD_eq_getElem _ _ eG.2]; rfl
      have hfromG_act : ∀ x < (ctx.D.P_G i).graph.n,
          ctx.D.IsActiveAlgoVert ctx.hD (ctx.D.fromG (ctx.D.A_G.emb i x)) := by
        intro x hx
        by_cases hR : ctx.D.A_G.emb i x ∈ ctx.D.R
        · have how0 : ctx.D.ownerVG.getD (ctx.D.A_G.emb i x) 0 = 0 :=
            ((hArr.2.2.2.1 (ctx.D.A_G.emb i x) (ctx.D.A_G.emb_lt i x hx)).1).mpr hR
          unfold LiftInputData.fromG; rw [ite_eq_left how0]
          exact Or.inl (lt_of_lt_of_le (ctx.D.A_J.R_lt _ hR) (Nat.le_add_right _ _))
        · have how_i' : ctx.D.ownerVG.getD (ctx.D.A_G.emb i x) 0 = i.1 + 1 :=
            ((hArr.2.2.2.1 (ctx.D.A_G.emb i x) (ctx.D.A_G.emb_lt i x hx)).2 i).mpr ⟨hR, x, hx, rfl⟩
          have hne0 : ctx.D.ownerVG.getD (ctx.D.A_G.emb i x) 0 ≠ 0 := by wr_omega
          unfold LiftInputData.fromG; rw [ite_eq_right hne0]
          obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp ((ctx.I.mem_extList_iff i).mpr hext_i)
          refine Or.inr ⟨Nat.le_add_right _ _, by unfold LiftInputData.nCap LiftInputData.baseG; have := ctx.D.A_G.emb_lt i x hx; wr_omega,
            ⟨j, hj⟩, x, by change x < (ctx.D.P_G ctx.I.extList[j]).graph.n; rw [hji]; exact hx,
            by rw [Nat.add_sub_cancel_left]; change ctx.D.A_G.emb ctx.I.extList[j] x = _; rw [hji],
            by rw [Nat.add_sub_cancel_left]; exact hR⟩
      have hval := (ctx.D.P_G i).valid _ (List.getElem_mem f.2)
      have hact1 : ctx.D.IsActiveAlgoVert ctx.hD (ctx.D.G_cap_algo.edge e).1 := by
        rw [hed_e, ← hf, ctx.D.A_G.pieceEdge_eq]; exact hfromG_act _ hval.1
      have hact2 : ctx.D.IsActiveAlgoVert ctx.hD (ctx.D.G_cap_algo.edge e).2 := by
        rw [hed_e, ← hf, ctx.D.A_G.pieceEdge_eq]; exact hfromG_act _ hval.2
      rw [ctx.D.psiToAlgo_psiFromAlgo ctx.hD hact1, ctx.D.psiToAlgo_psiFromAlgo ctx.hD hact2]
    exact ⟨e, Or.inr hk2, horig, hed⟩

/-- Data produced by Section 5: the outer peeled sphere map `M_out_I` on `(I.M_graph, I.Ω)`,
the mixed cylindrical rendition `R_new`, the lower bound `4 ≤ D_algo.length`, and exact
correspondence with `R_G_algo`'s non-vortex cells and `c_new_G`. -/
private structure RNewData (ctx : Phase4Ctx) where
  M_out : NodeMap
  e_o : {z : Fin ctx.A.F // ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out z ∨
    ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out (ctx.A.t2 z)} ≃ Fin M_out.F
  f_D_o : Fin M_out.F
  iso : Map.Iso (LiftInputData.M_out_G ctx.D ctx.R_cap ctx.C_D ctx.isSideOut).toMap M_out.toMap
  hMov : M_out.IsValid
  hMoχ : M_out.eulerChar = 2
  hMG_χ : (LiftInputData.M_out_G ctx.D ctx.R_cap ctx.C_D ctx.isSideOut).eulerChar = 2
  he_o_lab : ∀ z, M_out.lab (e_o z) = ctx.A.lab z.1
  hMG_lab : ∀ x, (LiftInputData.M_out_G ctx.D ctx.R_cap ctx.C_D ctx.isSideOut).lab x =
    (M_out.lab (iso.equiv x)).map ctx.D.toG
  hks_iso : ∀ (z : Fin ctx.A.F) (hz : ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out z ∨
    ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out (ctx.A.t2 z)),
    ∃ h : (LiftInputData.keptOutFlags ctx.A.toMap ctx.isSideOut).idxOf z <
      (LiftInputData.M_out_G ctx.D ctx.R_cap ctx.C_D ctx.isSideOut).F,
      iso.equiv ⟨(LiftInputData.keptOutFlags ctx.A.toMap ctx.isSideOut).idxOf z, h⟩ = e_o ⟨z, hz⟩
  hfl_fD : M_out.faceLength f_D_o = ctx.C_D.length
  hiter_fD : ∀ i : Fin ctx.C_D.length,
    (e_o.symm (M_out.faceStep^[i.1] f_D_o)).1 = ctx.C_D[i] ∧
    M_out.lab (M_out.faceStep^[i.1] f_D_o) = ctx.A.lab ctx.C_D[i]
  hface_o : ∀ f : Fin ctx.A.F, ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out f →
    ∃ hf, ¬ M_out.SameFace f_D_o (e_o ⟨f, hf⟩) ∧
      (∀ n : ℕ, (e_o.symm (M_out.faceStep^[n] (e_o ⟨f, hf⟩))).1 = ctx.A.faceStep^[n] f) ∧
      M_out.faceLength (e_o ⟨f, hf⟩) = ctx.A.faceLength f ∧
      (∀ w, M_out.SameFace (e_o ⟨f, hf⟩) (e_o w) ↔ ctx.A.SameFace f w.1) ∧
      (∀ ω : List ℕ, ctx.A.AppearsAround f ω → M_out.AppearsAround (e_o ⟨f, hf⟩) ω)
  D_I : List ℕ
  hD_I_eq : D_I = ctx.D_algo.map (ctx.D.psiFromAlgo ctx.hD)
  hD_I_nodup : D_I.Nodup
  hD_I_sub : ∀ v ∈ D_I, v ∈ ctx.M_cyl.V_ext
  hD_I_no_rem_priv : ∀ v ∈ D_I, ∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i →
    v ∈ remVerts ctx.I i → v ∈ ctx.I.ports i
  hD4 : 4 ≤ ctx.D_algo.length
  V_out : Finset ℕ
  hV_out_sub : V_out ⊆ ctx.M_cyl.V_ext
  R_new : Rendition
  hR_new_map : R_new.map = M_out.relabel (ctx.D.psiFromAlgo ctx.hD)
  hR_new_outer : R_new.outer = (e_o ⟨ctx.f_out, Or.inl (.refl _)⟩).1
  hR_new_rend : R_new.IsRendition ⟨ctx.I.M_graph, ctx.I.Ω⟩
  hR_new_cyl : R_new.IsCylindrical
  hR_new_center_face : (R_new.cells[R_new.center]'hR_new_cyl.1).face = f_D_o.1
  hR_new_nodes : ∀ v, R_new.map.IsNode v ↔ v ∈ V_out
  hR_new_vortex_ports : (R_new.cells[R_new.center]'hR_new_cyl.1).ports = D_I
  hR_new_ord_clean : ∀ idx : Fin R_new.cells.length, idx.1 ≠ R_new.center →
    (∀ v ∈ R_new.cells[idx].verts, ∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i → v ∉ remVerts ctx.I i) ∧
    (∀ j ∈ R_new.cells[idx].edges, ∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i → ¬ isRemEdgeM ctx.I i j) ∧
    (∀ j ∈ R_new.cells[idx].edges, j ∉ ctx.I.cE_M) ∧
    (∀ v ∈ R_new.cells[idx].verts, ¬ isDummyM ctx.I v)
  hrem_edges_in_vortex : ∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i →
    ∀ j < ctx.I.M_graph.m, isRemEdgeM ctx.I i j → j ∈ (R_new.cells[R_new.center]'hR_new_cyl.1).edges
  hrem_verts_in_vortex : ∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i →
    ∀ v, v ∈ remVerts ctx.I i → v ∈ (R_new.cells[R_new.center]'hR_new_cyl.1).verts
  hdummy_isolated_new : ∀ v, isDummyM ctx.I v →
    v ∉ D_I ∧ v ∉ V_out ∧
    ∀ j ∈ (R_new.cells[R_new.center]'hR_new_cyl.1).edges,
      ∀ h : j < ctx.I.M_graph.m, (ctx.I.M_graph.edge ⟨j, h⟩).1 ≠ v ∧ (ctx.I.M_graph.edge ⟨j, h⟩).2 ≠ v
  hord_len : R_new.center = (LiftInputData.ordCells_G ctx.D ctx.R_cap ctx.isSideOut).length
  hcells_len : R_new.cells.length = R_new.center + 1
  hord_match : ∀ k (hk : k < R_new.center),
    let cM := R_new.cells[k]'(by wr_omega)
    let cG := (LiftInputData.ordCells_G ctx.D ctx.R_cap ctx.isSideOut)[k]'(by wr_omega)
    cG.ports = cM.ports.map (toG ctx.I) ∧
    cG.verts = cM.verts.map (toG ctx.I) ∧
    cG.edges = cM.edges.map (toGEdgeIdx ctx.I) ∧
    (∃ h : cG.face < (LiftInputData.M_out_G ctx.D ctx.R_cap ctx.C_D ctx.isSideOut).F,
      (iso.equiv ⟨cG.face, h⟩).1 = cM.face)
  hc_new_G_edges_sub : ∀ e ∈ (LiftInputData.c_new_G ctx.D ctx.R_cap ctx.C_D ctx.D_algo ctx.isSideOut).edges,
    (∃ eM : Fin ctx.I.M_graph.m,
      eM.1 ∈ (R_new.cells[R_new.center]'hR_new_cyl.1).edges ∧
      (∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i → ¬ isRemEdgeM ctx.I i eM.1) ∧
      toGEdgeIdx ctx.I eM.1 = e) ∨
    (∃ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i ∧ ∃ f : Fin (ctx.I.P_G i).graph.m,
      (ctx.I.A_G.pieceEdge i f).1 = e)
  hc_new_M_not_ord : ∀ eM : Fin ctx.I.M_graph.m,
    eM.1 ∈ (R_new.cells[R_new.center]'hR_new_cyl.1).edges →
    eM.1 ∉ ctx.I.cE_M →
    (∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i → ¬ isRemEdgeM ctx.I i eM.1) →
    ∃ e : Fin ctx.D.G_cap_algo.m,
      (ctx.D.capKind.getD e.1 0 = 0 ∨ ctx.D.capKind.getD e.1 0 = 2) ∧
      ctx.D.capOrig.getD e.1 0 = toGEdgeIdx ctx.I eM.1 ∧
      ctx.D.G_cap_algo.edge e =
        (ctx.D.psiToAlgo ctx.hD (ctx.I.M_graph.edge eM).1,
         ctx.D.psiToAlgo ctx.hD (ctx.I.M_graph.edge eM).2) ∧
      ∃ c ∈ ctx.R_cap.cells, e.1 ∈ c.edges ∧
        ∀ hcf : c.face < ctx.A.F, ¬ (ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out ⟨c.face, hcf⟩ ∧ 0 < c.ports.length)

private theorem relabel_isValid_of_injOn {M : NodeMap} (hM : M.IsValid) {f : ℕ → ℕ}
    (hf : ∀ a b, M.IsNode a → M.IsNode b → f a = f b → a = b) : (M.relabel f).IsValid := by
  refine ⟨hM.1, fun z => ⟨congrArg (Option.map f) (hM.2.1 z).1, congrArg (Option.map f) (hM.2.1 z).2⟩, ?_⟩
  intro a b v ha hb
  dsimp only [NodeMap.relabel] at ha hb
  cases hla : M.lab a with
  | none => simp [hla] at ha
  | some u₁ =>
    cases hlb : M.lab b with
    | none => simp [hlb] at hb
    | some u₂ =>
      simp only [hla, hlb, Option.map_some, Option.some.injEq] at ha hb
      have hu : u₁ = u₂ := hf u₁ u₂ ⟨a, hla⟩ ⟨b, hlb⟩ (ha.trans hb.symm)
      exact hM.2.2 a b u₁ hla (hu ▸ hlb)

private theorem appearsAround_relabel {M : NodeMap} {f : Fin M.F} {ω : List ℕ}
    (h : M.AppearsAround f ω) (g : ℕ → ℕ) : (M.relabel g).AppearsAround f (ω.map g) := by
  obtain ⟨r, hsf, pos, hsm, hlt, hlab⟩ := h
  refine ⟨r, hsf, fun i => pos ⟨i.1, by simpa using i.2⟩,
    fun i j hij => hsm hij, fun i => hlt ⟨i.1, by simpa using i.2⟩, fun i => ?_⟩
  dsimp only [NodeMap.relabel]
  rw [hlab ⟨i.1, by simpa using i.2⟩]; simp

private theorem appearsAround_of_len_lab' {M : NodeMap} {f : Fin M.F} {ω : List ℕ}
    (hfl : M.faceLength f = ω.length)
    (hlab : ∀ i : Fin ω.length, M.lab (M.faceStep^[i.1] f) = some ω[i]) :
    M.AppearsAround f ω :=
  ⟨f, M.sameFace_refl f, fun i => i.1, fun _ _ h => h, fun i => by rw [hfl]; exact i.2, hlab⟩

section RNewSplit
open scoped Classical

private structure RNewCore (ctx : Phase4Ctx) where
  M_out : NodeMap
  e_o : {z : Fin ctx.A.F // ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out z ∨
    ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out (ctx.A.t2 z)} ≃ Fin M_out.F
  f_D_o : Fin M_out.F
  hMov : M_out.IsValid
  hMoχ : M_out.eulerChar = 2
  he_o_lab : ∀ z, M_out.lab (e_o z) = ctx.A.lab z.1
  hfl_fD : M_out.faceLength f_D_o = ctx.C_D.length
  hiter_fD : ∀ i : Fin ctx.C_D.length,
    (e_o.symm (M_out.faceStep^[i.1] f_D_o)).1 = ctx.C_D[i] ∧
    M_out.lab (M_out.faceStep^[i.1] f_D_o) = ctx.A.lab ctx.C_D[i]
  hface_o : ∀ f : Fin ctx.A.F, ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out f →
    ∃ hf, ¬ M_out.SameFace f_D_o (e_o ⟨f, hf⟩) ∧
      (∀ n : ℕ, (e_o.symm (M_out.faceStep^[n] (e_o ⟨f, hf⟩))).1 = ctx.A.faceStep^[n] f) ∧
      M_out.faceLength (e_o ⟨f, hf⟩) = ctx.A.faceLength f ∧
      (∀ w, M_out.SameFace (e_o ⟨f, hf⟩) (e_o w) ↔ ctx.A.SameFace f w.1) ∧
      (∀ ω : List ℕ, ctx.A.AppearsAround f ω → M_out.AppearsAround (e_o ⟨f, hf⟩) ω)

private noncomputable abbrev RNewCore.M_out_I {ctx : Phase4Ctx} (S : RNewCore ctx) : NodeMap :=
  S.M_out.relabel (ctx.D.psiFromAlgo ctx.hD)

private noncomputable abbrev RNewCore.V_out {ctx : Phase4Ctx} (S : RNewCore ctx) : Finset ℕ :=
  ctx.M_cyl.V_ext.filter fun u => S.M_out_I.IsNode u

private noncomputable abbrev RNewCore.D_I {ctx : Phase4Ctx} (_S : RNewCore ctx) : List ℕ :=
  ctx.D_algo.map (ctx.D.psiFromAlgo ctx.hD)

private noncomputable abbrev RNewCore.eM_of {ctx : Phase4Ctx} (_S : RNewCore ctx) (e : ℕ) : ℕ :=
  if h : e < ctx.D.G_cap_algo.m ∧ (ctx.D.capKind.getD e 0 = 0 ∨ ctx.D.capKind.getD e 0 = 2) then
    ((ctx.capEdge_kind02_spec h.1 h.2).choose_spec.2.choose).1
  else 0

private noncomputable abbrev RNewCore.keepCellPred {ctx : Phase4Ctx} (_S : RNewCore ctx) : Cell → Bool := fun c =>
  if h : c.face < ctx.A.F then ctx.isSideOut ⟨c.face, h⟩ && decide (0 < c.ports.length) else false

private noncomputable abbrev RNewCore.keptCapCells {ctx : Phase4Ctx} (S : RNewCore ctx) : List Cell :=
  ctx.R_cap.cells.filter S.keepCellPred

private noncomputable abbrev RNewCore.mkOrdM {ctx : Phase4Ctx} (S : RNewCore ctx) (c : Cell) : Cell :=
  { ports := c.ports.map (ctx.D.psiFromAlgo ctx.hD)
    verts := c.verts.map (ctx.D.psiFromAlgo ctx.hD)
    edges := (c.edges.filter fun e => decide (ctx.D.capKind.getD e 0 = 0 ∨ ctx.D.capKind.getD e 0 = 2)).map S.eM_of
    face := if h1 : c.face < ctx.A.F then
      if h2 : ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out ⟨c.face, h1⟩ then
        (S.e_o ⟨⟨c.face, h1⟩, Or.inl h2⟩).1 else 0 else 0 }

private noncomputable abbrev RNewCore.mkOrdG {ctx : Phase4Ctx} (_S : RNewCore ctx) (c : Cell) : Cell :=
  { ports := c.ports.map ctx.D.toG
    verts := c.verts.map ctx.D.toG
    edges := (c.edges.filter fun e => decide (ctx.D.capKind.getD e 0 = 0 ∨ ctx.D.capKind.getD e 0 = 2)).map
      fun e => ctx.D.capOrig.getD e 0
    face := if h : c.face < ctx.A.F then LiftInputData.newFlagOf ctx.A.toMap ctx.isSideOut ⟨c.face, h⟩ else 0 }

private noncomputable abbrev RNewCore.ordCells_M {ctx : Phase4Ctx} (S : RNewCore ctx) : List Cell :=
  S.keptCapCells.map S.mkOrdM

private noncomputable abbrev RNewCore.c_new_M {ctx : Phase4Ctx} (S : RNewCore ctx) : Cell :=
  { ports := S.D_I
    verts := S.D_I ++ (List.range ctx.I.M_graph.n).filter fun u =>
      decide (¬ S.M_out_I.IsNode u ∧ ∀ c ∈ S.ordCells_M, u ∉ c.verts)
    edges := (List.range ctx.I.M_graph.m).filter fun j =>
      decide (∀ c ∈ S.ordCells_M, j ∉ c.edges)
    face := S.f_D_o.1 }

private noncomputable abbrev RNewCore.R_new {ctx : Phase4Ctx} (S : RNewCore ctx) : Rendition :=
  { map := S.M_out_I
    outer := (S.e_o ⟨ctx.f_out, Or.inl (.refl _)⟩).1
    cells := S.ordCells_M ++ [S.c_new_M]
    center := S.ordCells_M.length }

private theorem RNewCore.basic_facts {ctx : Phase4Ctx} (S : RNewCore ctx) :
    (∀ v, S.M_out.IsNode v →
      ∃ z : Fin ctx.A.F, ctx.A.lab z = some v ∧ ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out z) ∧
    (∀ v, S.M_out.IsNode v → v ∈ ctx.B_cap) ∧
    S.M_out_I.IsValid ∧
    (S.V_out ⊆ ctx.M_cyl.V_ext) ∧
    (∀ u, S.M_out_I.IsNode u ↔ u ∈ S.V_out) ∧
    (∀ u, S.M_out_I.IsNode u → u < ctx.I.M_graph.n) ∧
    (∀ v ∈ ctx.D_algo,
      ∃ z : Fin ctx.A.F, ctx.A.lab z = some v ∧ ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out z) ∧
    S.D_I.Nodup ∧
    (∀ u ∈ S.D_I, u ∈ ctx.M_cyl.V_ext) ∧
    (∀ u ∈ S.D_I, ∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i →
      u ∈ remVerts ctx.I i → u ∈ ctx.I.ports i) ∧
    (∀ e (he : e < ctx.D.G_cap_algo.m)
      (hk : ctx.D.capKind.getD e 0 = 0 ∨ ctx.D.capKind.getD e 0 = 2),
      ∃ hlt : S.eM_of e < ctx.I.M_graph.m,
        (∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i → ¬ isRemEdgeM ctx.I i (S.eM_of e)) ∧
        toGEdgeIdx ctx.I (S.eM_of e) = ctx.D.capOrig.getD e 0 ∧
        ctx.I.M_graph.edge ⟨S.eM_of e, hlt⟩ =
          (ctx.D.psiFromAlgo ctx.hD (ctx.D.G_cap_algo.edge ⟨e, he⟩).1,
           ctx.D.psiFromAlgo ctx.hD (ctx.D.G_cap_algo.edge ⟨e, he⟩).2)) ∧
    (∀ c, c ∈ S.keptCapCells ↔
      c ∈ ctx.R_cap.cells ∧ ∃ hcf : c.face < ctx.A.F,
        ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out ⟨c.face, hcf⟩ ∧ 0 < c.ports.length) ∧
    (∀ i j : Fin S.keptCapCells.length, i ≠ j →
      ∃ (hi : S.keptCapCells[i].face < ctx.A.F) (hj : S.keptCapCells[j].face < ctx.A.F),
        ¬ ctx.A.SameFace ⟨S.keptCapCells[i].face, hi⟩ ⟨S.keptCapCells[j].face, hj⟩) ∧
    (∀ i : Fin S.keptCapCells.length, ∃ idx : Fin ctx.R_cap.cells.length,
      ctx.R_cap.cells[idx] = S.keptCapCells[i]) ∧
    LiftInputData.ordCells_G ctx.D ctx.R_cap ctx.isSideOut = S.keptCapCells.map S.mkOrdG := by
  rcases S with ⟨M_out, e_o, f_D_o, hMov, hMoχ, he_o_lab, hfl_fD, hiter_fD, hface_o⟩
  let M_out_I : NodeMap := M_out.relabel (ctx.D.psiFromAlgo ctx.hD)
  -- Every node `v` of `M_out` appears on a `SideOut` flag of `ctx.A`, hence satisfies `sideOut_flag_good`:
  have hMout_node_sideOut : ∀ v, M_out.IsNode v →
      ∃ z : Fin ctx.A.F, ctx.A.lab z = some v ∧ ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out z := by
    rintro v ⟨x, hx⟩
    let zx := e_o.symm x
    have hl : ctx.A.lab zx.1 = some v := by
      have := he_o_lab zx; simp only [zx, Equiv.apply_symm_apply] at this; exact this.symm.trans hx
    rcases zx.2 with h1 | h2
    · exact ⟨zx.1, hl, h1⟩
    · exact ⟨ctx.A.t2 zx.1, (ctx.hAv.2.1 zx.1).2.trans hl, h2⟩
  have hMout_node_B : ∀ v, M_out.IsNode v → v ∈ ctx.B_cap := fun v hv => by
    obtain ⟨z, hz, hs⟩ := hMout_node_sideOut v hv
    have hfl : LiftInputData.flagLab ctx.R_cap z = v := Option.some.inj ((ctx.hlab_eq z).symm.trans hz)
    exact hfl ▸ (ctx.sideOut_flag_good hs).1
  have hMoutI_v : M_out_I.IsValid :=
    relabel_isValid_of_injOn hMov fun a b ha hb hEq => by
      have haB := hMout_node_B a ha; have hbB := hMout_node_B b hb
      rw [← ctx.hinv_B a haB, ← ctx.hinv_B b hbB, hEq]
  have hMoutI_χ : M_out_I.eulerChar = 2 := hMoχ
  let V_out : Finset ℕ := ctx.M_cyl.V_ext.filter fun u => M_out_I.IsNode u
  have hV_out_sub : V_out ⊆ ctx.M_cyl.V_ext := Finset.filter_subset _ _
  have hMoutI_nodes : ∀ u, M_out_I.IsNode u ↔ u ∈ V_out := fun u => by
    constructor
    · rintro ⟨x, hx⟩
      dsimp only [M_out_I, NodeMap.relabel] at hx
      cases hmx : M_out.lab x with
      | none => simp [hmx] at hx
      | some v =>
        simp only [hmx, Option.map_some, Option.some.injEq] at hx
        subst hx
        obtain ⟨z, hz, hs⟩ := hMout_node_sideOut v ⟨x, hmx⟩
        have hfl : LiftInputData.flagLab ctx.R_cap z = v := Option.some.inj ((ctx.hlab_eq z).symm.trans hz)
        exact Finset.mem_filter.mpr ⟨hfl ▸ (ctx.sideOut_flag_good hs).2.2.2.2.2.1, ⟨x, by simp [M_out_I, hmx]⟩⟩
    · intro hu; exact (Finset.mem_filter.mp hu).2
  have hMoutI_lt : ∀ u, M_out_I.IsNode u → u < ctx.I.M_graph.n := fun u hu => by
    have huV := hV_out_sub ((hMoutI_nodes u).mp hu)
    exact ctx.M_cyl.hRM_rend.2.2.1 u ((ctx.M_cyl.hRM_nodes u).mpr huV)
  -- `D_I` properties:
  let D_I : List ℕ := ctx.D_algo.map (ctx.D.psiFromAlgo ctx.hD)
  have hD_algo_sideOut : ∀ v ∈ ctx.D_algo,
      ∃ z : Fin ctx.A.F, ctx.A.lab z = some v ∧ ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out z := by
    intro v hv
    rw [ctx.hACV.hD_eq, List.mem_map] at hv
    obtain ⟨c, hc, rfl⟩ := hv
    exact ⟨ctx.A.t2 c, (ctx.hAv.2.1 c).2.trans (ctx.hlab_eq c), ctx.hCD_out' c hc⟩
  have hD_I_nodup : D_I.Nodup := by
    refine List.Nodup.map_on ?_ ctx.hACV.hD_nodup
    intro a ha b hb hEq
    obtain ⟨za, hza, hsa⟩ := hD_algo_sideOut a ha
    obtain ⟨zb, hzb, hsb⟩ := hD_algo_sideOut b hb
    have haB : a ∈ ctx.B_cap := (Option.some.inj ((ctx.hlab_eq za).symm.trans hza)) ▸ (ctx.sideOut_flag_good hsa).1
    have hbB : b ∈ ctx.B_cap := (Option.some.inj ((ctx.hlab_eq zb).symm.trans hzb)) ▸ (ctx.sideOut_flag_good hsb).1
    rw [← ctx.hinv_B a haB, ← ctx.hinv_B b hbB, hEq]
  have hD_I_sub : ∀ u ∈ D_I, u ∈ ctx.M_cyl.V_ext := by
    intro u hu; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    obtain ⟨z, hz, hs⟩ := hD_algo_sideOut v hv
    exact (Option.some.inj ((ctx.hlab_eq z).symm.trans hz)) ▸ (ctx.sideOut_flag_good hs).2.2.2.2.2.1
  have hD_I_no_rem_priv : ∀ u ∈ D_I, ∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i →
      u ∈ remVerts ctx.I i → u ∈ ctx.I.ports i := by
    intro u hu i hrem hru; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    obtain ⟨z, hz, hs⟩ := hD_algo_sideOut v hv
    have hfl : LiftInputData.flagLab ctx.R_cap z = v := Option.some.inj ((ctx.hlab_eq z).symm.trans hz)
    exact (hfl ▸ (ctx.sideOut_flag_good hs).2.2.2.2.2.2.2.2.2.2.2) i hrem hru
  -- Helper: noncomputable edge map `eM_of e` on `capKind ∈ {0, 2}` edges of `G_cap_algo`:
  let eM_of : ℕ → ℕ := fun e =>
    if h : e < ctx.D.G_cap_algo.m ∧ (ctx.D.capKind.getD e 0 = 0 ∨ ctx.D.capKind.getD e 0 = 2) then
      ((ctx.capEdge_kind02_spec h.1 h.2).choose_spec.2.choose).1
    else 0
  have heM_of_spec : ∀ e (he : e < ctx.D.G_cap_algo.m)
      (hk : ctx.D.capKind.getD e 0 = 0 ∨ ctx.D.capKind.getD e 0 = 2),
      ∃ hlt : eM_of e < ctx.I.M_graph.m,
        (∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i → ¬ isRemEdgeM ctx.I i (eM_of e)) ∧
        toGEdgeIdx ctx.I (eM_of e) = ctx.D.capOrig.getD e 0 ∧
        ctx.I.M_graph.edge ⟨eM_of e, hlt⟩ =
          (ctx.D.psiFromAlgo ctx.hD (ctx.D.G_cap_algo.edge ⟨e, he⟩).1,
           ctx.D.psiFromAlgo ctx.hD (ctx.D.G_cap_algo.edge ⟨e, he⟩).2) := by
    intro e he hk
    have hcond : e < ctx.D.G_cap_algo.m ∧ (ctx.D.capKind.getD e 0 = 0 ∨ ctx.D.capKind.getD e 0 = 2) := ⟨he, hk⟩
    have heq : eM_of e = ((ctx.capEdge_kind02_spec hcond.1 hcond.2).choose_spec.2.choose).1 := dite_eq_left hcond
    let eM := (ctx.capEdge_kind02_spec hcond.1 hcond.2).choose_spec.2.choose
    have hsp := (ctx.capEdge_kind02_spec hcond.1 hcond.2).choose_spec.2.choose_spec
    exact ⟨heq ▸ eM.2, by simpa [heq] using hsp.1, by simpa [heq] using hsp.2.1,
      by convert hsp.2.2 using 2; exact Fin.ext heq⟩
  -- Build non-vortex cells `ordCells_M` matching `ordCells_G` 1-to-1!
  let keepCellPred : Cell → Bool := fun c =>
    if h : c.face < ctx.A.F then ctx.isSideOut ⟨c.face, h⟩ && decide (0 < c.ports.length) else false
  let keptCapCells : List Cell := ctx.R_cap.cells.filter keepCellPred
  have hkept_mem : ∀ c, c ∈ keptCapCells ↔
      c ∈ ctx.R_cap.cells ∧ ∃ hcf : c.face < ctx.A.F,
        ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out ⟨c.face, hcf⟩ ∧ 0 < c.ports.length := fun c => by
    simp only [keptCapCells, List.mem_filter, keepCellPred]
    constructor
    · rintro ⟨hc, hpred⟩
      split_ifs at hpred with hcf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
      exact ⟨hc, hcf, (ctx.hsideOut_iff _).mp hpred.1, hpred.2⟩
    · rintro ⟨hc, hcf, hs, hpos⟩
      refine ⟨hc, ?_⟩
      simp only [hcf, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨(ctx.hsideOut_iff _).mpr hs, hpos⟩
  have hkept_cap_idx : ∀ i j : Fin keptCapCells.length, i ≠ j →
      ∃ (hi : keptCapCells[i].face < ctx.A.F) (hj : keptCapCells[j].face < ctx.A.F),
        ¬ ctx.A.SameFace ⟨keptCapCells[i].face, hi⟩ ⟨keptCapCells[j].face, hj⟩ := by
    -- Pull back via `List.filter` from `R_cap.cells` pairwise-distinct faces!
    suffices h : ∀ (L : List Cell),
        (∀ (i j : ℕ) (hiL : i < L.length) (hjL : j < L.length), i ≠ j →
          ∀ (hi : (L[i]'hiL).face < ctx.A.F) (hj : (L[j]'hjL).face < ctx.A.F),
          ¬ ctx.A.SameFace ⟨(L[i]'hiL).face, hi⟩ ⟨(L[j]'hjL).face, hj⟩) →
        ∀ (i j : ℕ) (hiF : i < (L.filter keepCellPred).length) (hjF : j < (L.filter keepCellPred).length),
          i ≠ j →
          ∀ (hi : ((L.filter keepCellPred)[i]'hiF).face < ctx.A.F)
            (hj : ((L.filter keepCellPred)[j]'hjF).face < ctx.A.F),
          ¬ ctx.A.SameFace ⟨((L.filter keepCellPred)[i]'hiF).face, hi⟩
            ⟨((L.filter keepCellPred)[j]'hjF).face, hj⟩ by
      intro i j hij
      obtain ⟨_, hi, _, _⟩ := (hkept_mem _).mp (List.getElem_mem i.2)
      obtain ⟨_, hj, _, _⟩ := (hkept_mem _).mp (List.getElem_mem j.2)
      exact ⟨hi, hj, h ctx.R_cap.cells
        (fun a b ha hb hab hfa hfb => ctx.hR_rend.2.2.2.2.2.2.1 ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hab (congrArg Fin.val h)) hfa hfb)
        i.1 j.1 i.2 j.2 (fun h => hij (Fin.ext h)) hi hj⟩
    intro L hL
    induction L with
    | nil => intro i _ hiF; simp at hiF
    | cons a as ih =>
      have has : ∀ (i j : ℕ) (hiL : i < as.length) (hjL : j < as.length), i ≠ j →
          ∀ (hi : (as[i]'hiL).face < ctx.A.F) (hj : (as[j]'hjL).face < ctx.A.F),
          ¬ ctx.A.SameFace ⟨(as[i]'hiL).face, hi⟩ ⟨(as[j]'hjL).face, hj⟩ := fun i j hiL hjL hij =>
        hL (i + 1) (j + 1) (Nat.succ_lt_succ hiL) (Nat.succ_lt_succ hjL) (by wr_omega)
      cases hp : keepCellPred a with
      | false =>
        intro i j hiF hjF hij hi hj
        simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte] at hiF hjF hi hj ⊢
        exact ih has i j hiF hjF hij hi hj
      | true =>
        intro i j hiF hjF hij hi hj
        simp only [List.filter_cons, hp, ↓reduceIte] at hiF hjF hi hj ⊢
        cases i with
        | zero =>
          cases j with
          | zero => exact (hij rfl).elim
          | succ j' =>
            have hj' : j' < (as.filter keepCellPred).length := Nat.lt_of_succ_lt_succ hjF
            have hmem : (as.filter keepCellPred)[j']'hj' ∈ as := (List.mem_filter.mp (List.getElem_mem hj')).1
            obtain ⟨r, hr, hgetr⟩ := List.mem_iff_getElem.mp hmem
            have h1 := hL 0 (r + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hr) (Nat.zero_ne_add_one r) hi
              (by simpa [hgetr] using hj)
            simpa [hgetr] using h1
        | succ i' =>
          cases j with
          | zero =>
            have hi' : i' < (as.filter keepCellPred).length := Nat.lt_of_succ_lt_succ hiF
            have hmem : (as.filter keepCellPred)[i']'hi' ∈ as := (List.mem_filter.mp (List.getElem_mem hi')).1
            obtain ⟨r, hr, hgetr⟩ := List.mem_iff_getElem.mp hmem
            have h1 := hL (r + 1) 0 (Nat.succ_lt_succ hr) (Nat.zero_lt_succ _) (Nat.add_one_ne_zero r)
              (by simpa [hgetr] using hi) hj
            simpa [hgetr] using h1
          | succ j' =>
            exact ih has i' j' (Nat.lt_of_succ_lt_succ hiF) (Nat.lt_of_succ_lt_succ hjF) (by wr_omega) hi hj
  -- Similarly, distinct indices in `keptCapCells` come from distinct indices of `R_cap.cells`:
  have hkept_orig_idx : ∀ i : Fin keptCapCells.length, ∃ idx : Fin ctx.R_cap.cells.length,
      ctx.R_cap.cells[idx] = keptCapCells[i] := fun i => by
    obtain ⟨r, hr, hgetr⟩ := List.mem_iff_getElem.mp ((hkept_mem _).mp (List.getElem_mem i.2)).1
    exact ⟨⟨r, hr⟩, hgetr⟩
  let mkOrdG : Cell → Cell := fun c =>
    { ports := c.ports.map ctx.D.toG
      verts := c.verts.map ctx.D.toG
      edges := (c.edges.filter fun e => decide (ctx.D.capKind.getD e 0 = 0 ∨ ctx.D.capKind.getD e 0 = 2)).map
        fun e => ctx.D.capOrig.getD e 0
      face := if h : c.face < ctx.A.F then LiftInputData.newFlagOf ctx.A.toMap ctx.isSideOut ⟨c.face, h⟩ else 0 }
  have hordG_eq : LiftInputData.ordCells_G ctx.D ctx.R_cap ctx.isSideOut = keptCapCells.map mkOrdG := by
    unfold LiftInputData.ordCells_G
    dsimp only [keptCapCells, keepCellPred, mkOrdG]
    induction ctx.R_cap.cells with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases hcf : c.face < ctx.A.F
      · simp only [hcf, ↓reduceDIte]
        cases hkp : (ctx.isSideOut ⟨c.face, hcf⟩ && decide (0 < c.ports.length))
        · simp only [Bool.false_eq_true, ↓reduceIte, ih]
        · simp only [↓reduceIte, hcf, ↓reduceDIte, List.map_cons, ih]
      · simp only [hcf, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, ih]
  exact ⟨hMout_node_sideOut, hMout_node_B, hMoutI_v, hV_out_sub, hMoutI_nodes, hMoutI_lt,
    hD_algo_sideOut, hD_I_nodup, hD_I_sub, hD_I_no_rem_priv, heM_of_spec, hkept_mem,
    hkept_cap_idx, hkept_orig_idx, hordG_eq⟩

private lemma RNewCore.cells_len {ctx : Phase4Ctx} (S : RNewCore ctx) :
    S.R_new.cells.length = S.ordCells_M.length + 1 := by simp [RNewCore.R_new]

private lemma RNewCore.get_ord {ctx : Phase4Ctx} (S : RNewCore ctx) (k : ℕ) (hk : k < S.ordCells_M.length) :
    S.R_new.cells[k]'(by have := S.cells_len; wr_omega) = S.ordCells_M[k]'hk := by
  dsimp only [RNewCore.R_new]; exact List.getElem_append_left hk

private lemma RNewCore.get_cen {ctx : Phase4Ctx} (S : RNewCore ctx) :
    S.R_new.cells[S.ordCells_M.length]'(by have := S.cells_len; wr_omega) = S.c_new_M := by
  dsimp only [RNewCore.R_new]; rw [List.getElem_append_right (le_refl _)]; simp

private theorem RNewCore.ord_clean {ctx : Phase4Ctx} (S : RNewCore ctx) :
    ∀ c ∈ S.keptCapCells,
      let cM := S.mkOrdM c
      cM.ports.Nodup ∧ (∀ u ∈ cM.ports, u ∈ cM.verts) ∧ (∀ u ∈ cM.verts, u < ctx.I.M_graph.n) ∧
      (∃ h : cM.face < S.M_out_I.F, S.M_out_I.AppearsAround ⟨cM.face, h⟩ cM.ports ∧
        ¬ S.M_out_I.SameFace ⟨cM.face, h⟩ ⟨S.R_new.outer, (S.e_o ⟨ctx.f_out, Or.inl (.refl _)⟩).2⟩ ∧
        ¬ S.M_out_I.SameFace S.f_D_o ⟨cM.face, h⟩) ∧
      cM.ports.length ≤ 3 ∧
      (∀ u ∈ cM.verts, ∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i → u ∉ remVerts ctx.I i) ∧
      (∀ j ∈ cM.edges, ∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i → ¬ isRemEdgeM ctx.I i j) ∧
      (∀ j ∈ cM.edges, j ∉ ctx.I.cE_M) ∧
      (∀ u ∈ cM.verts, ¬ isDummyM ctx.I u) ∧
      (∀ j ∈ cM.edges, ∃ h : j < ctx.I.M_graph.m,
        (ctx.I.M_graph.edge ⟨j, h⟩).1 ∈ cM.verts ∧ (ctx.I.M_graph.edge ⟨j, h⟩).2 ∈ cM.verts) ∧
      (∀ u ∈ cM.verts, S.M_out_I.IsNode u → u ∈ cM.ports) := by
  obtain ⟨_, hMout_node_B, _, _, _, _, _, _, _, _, heM_of_spec, hkept_mem, _, _, _⟩ := S.basic_facts
  rcases S with ⟨M_out, e_o, f_D_o, hMov, hMoχ, he_o_lab, hfl_fD, hiter_fD, hface_o⟩
  let M_out_I := RNewCore.M_out_I ⟨M_out, e_o, f_D_o, hMov, hMoχ, he_o_lab, hfl_fD, hiter_fD, hface_o⟩
  let eM_of := RNewCore.eM_of ⟨M_out, e_o, f_D_o, hMov, hMoχ, he_o_lab, hfl_fD, hiter_fD, hface_o⟩
  let keptCapCells := RNewCore.keptCapCells ⟨M_out, e_o, f_D_o, hMov, hMoχ, he_o_lab, hfl_fD, hiter_fD, hface_o⟩
  let mkOrdM := RNewCore.mkOrdM ⟨M_out, e_o, f_D_o, hMov, hMoχ, he_o_lab, hfl_fD, hiter_fD, hface_o⟩
  let R_new := RNewCore.R_new ⟨M_out, e_o, f_D_o, hMov, hMoχ, he_o_lab, hfl_fD, hiter_fD, hface_o⟩
  intro c hc_kept
  ·
    obtain ⟨hc_mem, hcf, hs, hpos⟩ := (hkept_mem c).mp hc_kept
    obtain ⟨hcmr, hle3, hport_cl, hverts_cl, hno_k1⟩ := ctx.sideOut_cell_clean hc_mem hcf hs hpos
    have hc_props := ctx.hR_rend.2.2.2.2.1 c hc_mem
    have hface_eq : (mkOrdM c).face = (e_o ⟨⟨c.face, hcf⟩, Or.inl hs⟩).1 := by
      dsimp only [mkOrdM]; rw [dite_eq_left hcf, dite_eq_left hs]
    obtain ⟨hf_k, hf_ne_D, _, _, hf_sf, hf_app⟩ := hface_o ⟨c.face, hcf⟩ hs
    have hfo_ne : ¬ M_out_I.SameFace ⟨(mkOrdM c).face, hface_eq ▸ (e_o ⟨⟨c.face, hcf⟩, Or.inl hs⟩).2⟩
        ⟨R_new.outer, (e_o ⟨ctx.f_out, Or.inl (.refl _)⟩).2⟩ := by
      have hfin : (⟨(mkOrdM c).face, hface_eq ▸ (e_o ⟨⟨c.face, hcf⟩, Or.inl hs⟩).2⟩ : Fin M_out_I.F) =
          e_o ⟨⟨c.face, hcf⟩, hf_k⟩ := Fin.ext hface_eq
      rw [hfin]
      change ¬ M_out.SameFace (e_o ⟨⟨c.face, hcf⟩, hf_k⟩) (e_o ⟨ctx.f_out, Or.inl (.refl _)⟩)
      rw [hf_sf ⟨ctx.f_out, Or.inl (.refl _)⟩]
      exact ctx.hR_rend.2.2.2.2.2.1 c hc_mem hcf ctx.f_out.2
    have hports_nd : (mkOrdM c).ports.Nodup := by
      refine List.Nodup.map_on ?_ hc_props.1
      intro a ha b hb hEq
      rw [← ctx.hinv_B a (hport_cl a ha).2.2, ← ctx.hinv_B b (hport_cl b hb).2.2, hEq]
    have hports_sub : ∀ u ∈ (mkOrdM c).ports, u ∈ (mkOrdM c).verts := fun u hu => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact List.mem_map.mpr ⟨v, hc_props.2.1 v hv, rfl⟩
    have hverts_lt : ∀ u ∈ (mkOrdM c).verts, u < ctx.I.M_graph.n := fun u hu => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      obtain ⟨ha, hr, hc', hnj⟩ := hverts_cl v hv
      exact (ctx.good_vert_spec ha hr hc' hnj).1
    have happ_M : M_out_I.AppearsAround ⟨(mkOrdM c).face, hface_eq ▸ (e_o ⟨⟨c.face, hcf⟩, Or.inl hs⟩).2⟩
        (mkOrdM c).ports := by
      have hfin : (⟨(mkOrdM c).face, hface_eq ▸ (e_o ⟨⟨c.face, hcf⟩, Or.inl hs⟩).2⟩ : Fin M_out_I.F) =
          e_o ⟨⟨c.face, hcf⟩, hf_k⟩ := Fin.ext hface_eq
      rw [hfin]
      obtain ⟨_, happ_c⟩ := hc_props.2.2.2
      exact appearsAround_relabel (hf_app c.ports happ_c) (ctx.D.psiFromAlgo ctx.hD)
    have hne_D : ¬ M_out_I.SameFace f_D_o ⟨(mkOrdM c).face, hface_eq ▸ (e_o ⟨⟨c.face, hcf⟩, Or.inl hs⟩).2⟩ := by
      have hfin : (⟨(mkOrdM c).face, hface_eq ▸ (e_o ⟨⟨c.face, hcf⟩, Or.inl hs⟩).2⟩ : Fin M_out_I.F) =
          e_o ⟨⟨c.face, hcf⟩, hf_k⟩ := Fin.ext hface_eq
      rw [hfin]; exact hf_ne_D
    have hv_nrem : ∀ u ∈ (mkOrdM c).verts, ∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i → u ∉ remVerts ctx.I i := by
      intro u hu; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      obtain ⟨ha, hr, hc', hnj⟩ := hverts_cl v hv
      exact (ctx.good_vert_spec ha hr hc' hnj).2.2.2.2.2.1
    have hv_ndum : ∀ u ∈ (mkOrdM c).verts, ¬ isDummyM ctx.I u := by
      intro u hu; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      obtain ⟨ha, hr, hc', hnj⟩ := hverts_cl v hv
      exact (ctx.good_vert_spec ha hr hc' hnj).2.2.2.2.1
    have he_all : ∀ j ∈ (mkOrdM c).edges,
        (∃ h : j < ctx.I.M_graph.m,
          (ctx.I.M_graph.edge ⟨j, h⟩).1 ∈ (mkOrdM c).verts ∧ (ctx.I.M_graph.edge ⟨j, h⟩).2 ∈ (mkOrdM c).verts) ∧
        (∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i → ¬ isRemEdgeM ctx.I i j) ∧
        j ∉ ctx.I.cE_M := by
      intro j hj
      obtain ⟨e, he_f, rfl⟩ := List.mem_map.mp hj
      obtain ⟨he_c, hk_e⟩ := List.mem_filter.mp he_f
      simp only [decide_eq_true_eq] at hk_e
      obtain ⟨he_lt, hv1, hv2⟩ := ctx.hR_rend.2.2.2.2.2.2.2.1 c hc_mem e he_c
      obtain ⟨hlt, hnrem, htoG, hed⟩ := heM_of_spec e he_lt hk_e
      refine ⟨⟨hlt, ?_, ?_⟩, hnrem, ?_⟩
      · rw [hed]; exact List.mem_map.mpr ⟨_, hv1, rfl⟩
      · rw [hed]; exact List.mem_map.mpr ⟨_, hv2, rfl⟩
      · -- Show `eM_of e ∉ I.cE_M`: if `eM_of e ∈ I.cE_M`, its endpoints in `M_graph` lie in `cH.verts`
        -- AND `eM_of e` comes from a `J`-edge `eJ ∈ cH.edges`; since `eM_of e` is non-remaining,
        -- `eJ` is a base edge `b` (`toGEdgeIdx (eM_of e) = (A_G.baseEdge b).1`), so `e` has `capKind = 0`
        -- (`eJ ∈ capKeepJTagged`), contradicting `eJ ∉ cH.edges`!
        intro hcE
        obtain ⟨hm', hisv⟩ := (ctx.I.mem_cE_M_iff (eM_of e)).mp hcE
        obtain ⟨hlt_k, heJ_cH⟩ := (ctx.I.isVortexEdgeM_eq_true_iff ⟨eM_of e, hm'⟩).mp hisv
        -- `eJ := kept[eM_of e]` is in `I.cH.edges`, and not in any exterior or remaining piece:
        let eJ := ((List.finRange ctx.I.J.m).filter ctx.I.keepMEdge)[eM_of e]'hlt_k
        rcases ctx.I.A_J.edge_cover eJ with ⟨b, hb⟩ | ⟨i, f, hf⟩
        · have hidx_b : toGEdgeIdx ctx.I (eM_of e) = (ctx.I.A_G.baseEdge b).1 :=
            toGEdgeIdx_of_baseEdge ctx.I b hlt_k hb.symm
          -- Meanwhile `e` is in `capEdgesTagged` with `capOrig[e] = (A_G.baseEdge b).1`:
          have hlen_t : ctx.D.capEdgesTagged.length = ctx.D.G_cap_algo.m := by
            change ctx.D.capEdgesTagged.length = (ctx.D.capEdgesTagged.map Prod.fst).length
            rw [List.length_map]
          have htag_mem : ctx.D.capEdgesTagged[e]'(hlen_t.symm ▸ he_lt) ∈ ctx.D.capEdgesTagged := List.getElem_mem _
          have hk_t : (ctx.D.capEdgesTagged[e]'(hlen_t.symm ▸ he_lt)).2.1 = ctx.D.capKind.getD e 0 := by
            unfold LiftInputData.capKind
            rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlen_t.symm ▸ he_lt), List.getElem_map]
          have ho_t : (ctx.D.capEdgesTagged[e]'(hlen_t.symm ▸ he_lt)).2.2 = (ctx.D.A_G.baseEdge b).1 := by
            have : ctx.D.capOrig.getD e 0 = (ctx.D.capEdgesTagged[e]'(hlen_t.symm ▸ he_lt)).2.2 := by
              unfold LiftInputData.capOrig
              rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlen_t.symm ▸ he_lt), List.getElem_map]
            rw [← this, ← htoG, hidx_b]; rfl
          unfold LiftInputData.capEdgesTagged at htag_mem
          rcases List.mem_append.mp htag_mem with h12 | haux
          · rcases List.mem_append.mp h12 with h1 | h2
            · obtain ⟨eJ', heJ'_r, heJ'_eq⟩ := List.mem_filterMap.mp h1
              rw [List.mem_range] at heJ'_r; dsimp only at heJ'_eq
              by_cases hcond : eJ' ∉ ctx.D.cH.edges ∧ (ctx.D.ownerEJ.getD eJ' 0 = 0 ∨ ctx.D.extFlag (ctx.D.ownerEJ.getD eJ' 0 - 1) = false)
              · have hdec := decide_eq_true hcond
                simp only [hdec, ↓reduceIte, Option.some.injEq] at heJ'_eq
                have how0 : ctx.D.ownerEJ.getD eJ' 0 = 0 := by
                  have h1' : (ctx.D.capEdgesTagged[e]'(hlen_t.symm ▸ he_lt)).2.1 = if ctx.D.ownerEJ.getD eJ' 0 = 0 then 0 else 1 :=
                    (congrArg (fun x => x.2.1) heJ'_eq).symm
                  rw [hk_t] at h1'; split_ifs at h1' with h0
                  · exact h0
                  · rcases hk_e with h | h <;> wr_omega
                have hArr := ctx.hD.2.2.2.2.2.2.2.2.2.2
                obtain ⟨b', hb'⟩ := ((hArr.2.2.2.2.2.2.2.2.2.1 ⟨eJ', heJ'_r⟩).1).mp how0
                have hb'_val : (ctx.D.A_J.baseEdge b').1 = eJ' := congrArg Fin.val hb'
                have hb_val : (ctx.D.A_J.baseEdge b).1 = eJ.1 := congrArg Fin.val hb
                have hbase_eq : (ctx.D.A_G.baseEdge b').1 = (ctx.D.A_G.baseEdge b).1 := by
                  have h2' := (congrArg (fun x => x.2.2) heJ'_eq).symm
                  simp only [how0, ↓reduceIte] at h2'
                  rw [← hArr.2.2.2.2.2.2.2.2.2.2.2 b', hb'_val, ← h2']; exact ho_t
                have hbb' : b' = b := ctx.D.A_G.baseEdge_inj (Fin.ext hbase_eq)
                have heJ_eq : eJ' = eJ.1 := by
                  rw [← hb'_val, hbb', hb_val]
                exact hcond.1 (heJ_eq ▸ ctx.D.cH_eq ctx.hD ▸ heJ_cH)
              · have hdec := decide_eq_false hcond; simp only [hdec, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at heJ'_eq
            · obtain ⟨eG', heG'_r, heG'_eq⟩ := List.mem_filterMap.mp h2
              rw [List.mem_range] at heG'_r; dsimp only at heG'_eq
              by_cases hcond : 0 < ctx.D.ownerEG.getD eG' 0 ∧ ctx.D.extFlag (ctx.D.ownerEG.getD eG' 0 - 1) = true
              · have hdec := decide_eq_true hcond
                simp only [hdec, ↓reduceIte, Option.some.injEq] at heG'_eq
                have heG'_eq' : eG' = (ctx.D.A_G.baseEdge b).1 := (congrArg (fun x => x.2.2) heG'_eq).trans ho_t
                have hArr := ctx.hD.2.2.2.2.2.2.2.2.2.2
                have h0 : ctx.D.ownerEG.getD eG' 0 = 0 := ((hArr.2.2.2.2.2.2.2.1 ⟨eG', heG'_r⟩).1).mpr ⟨b, Fin.ext heG'_eq'.symm⟩
                have := hcond.1; rw [h0] at this; wr_omega
              · have hdec := decide_eq_false hcond; simp only [hdec, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at heG'_eq
          · obtain ⟨_, _, haux_eq⟩ := List.mem_map.mp haux
            have h3 : (ctx.D.capEdgesTagged[e]'(hlen_t.symm ▸ he_lt)).2.1 = 3 := (congrArg (fun x => x.2.1) haux_eq).symm
            rw [hk_t] at h3; rcases hk_e with h | h <;> wr_omega
        · by_cases hext : ctx.I.IsExteriorPiece i
          · obtain ⟨j0, hj0, hji⟩ := List.mem_iff_getElem.mp ((ctx.I.mem_extList_iff i).mpr hext)
            have hkm := (ctx.I.keepMEdge_eq_true_iff eJ).mp (List.mem_filter.mp (List.getElem_mem hlt_k)).2
            exact hkm ⟨j0, hj0⟩ ⟨f.1, by change f.1 < (ctx.D.P_J ctx.I.extList[j0]).graph.m; rw [hji]; exact f.2⟩
              (by
                have hc : ∀ (i1 i2 : Fin ctx.D.k) (f1 : Fin (ctx.D.P_J i1).graph.m) (f2 : Fin (ctx.D.P_J i2).graph.m),
                    i1 = i2 → f1.1 = f2.1 → ctx.D.A_J.pieceEdge i1 f1 = ctx.D.A_J.pieceEdge i2 f2 := by
                  rintro i1 _ f1 f2 rfl hf12; congr 1; exact Fin.ext hf12
                exact (hc _ _ _ f hji rfl).trans hf)
          · exact hnrem i hext ⟨hlt_k, f, hf⟩
    have hnode_port : ∀ u ∈ (mkOrdM c).verts, M_out_I.IsNode u → u ∈ (mkOrdM c).ports := by
      intro u hu huN
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      have hv_act := (hverts_cl v hv).1
      obtain ⟨x, hx⟩ := huN
      dsimp only [M_out_I, NodeMap.relabel] at hx
      cases hmx : M_out.lab x with
      | none => simp [hmx] at hx
      | some v' =>
        simp only [hmx, Option.map_some, Option.some.injEq] at hx
        have hv'B : v' ∈ ctx.B_cap := hMout_node_B v' ⟨x, hmx⟩
        have hv_eq : v = v' := by
          rw [← ctx.D.psiToAlgo_psiFromAlgo ctx.hD hv_act, ← hx, ctx.hinv_B v' hv'B]
        subst hv_eq
        exact List.mem_map.mpr ⟨v, ctx.hR_rend.2.2.2.2.2.2.2.2.2.2.1 c hc_mem v hv ((ctx.hDCS.1 v).mpr hv'B), rfl⟩
    exact ⟨hports_nd, hports_sub, hverts_lt, ⟨hface_eq ▸ (e_o ⟨⟨c.face, hcf⟩, Or.inl hs⟩).2, happ_M, hfo_ne, hne_D⟩,
      by simpa [mkOrdM] using hle3, hv_nrem, fun j hj => (he_all j hj).2.1, fun j hj => (he_all j hj).2.2,
      hv_ndum, fun j hj => (he_all j hj).1, hnode_port⟩
  -- Unified endpoint lemma for `c_new_M.edges`: any endpoint `u` of `I.M_graph.edge ⟨j, hjm⟩`
  -- with `∀ c ∈ ordCells_M, j ∉ c.edges` lies in `c_new_M.verts`!
private theorem RNewCore.c_new_end_one {ctx : Phase4Ctx} (S : RNewCore ctx)
    (j : ℕ) (hjm : j < ctx.I.M_graph.m) (hj_not_ord : ∀ c ∈ S.ordCells_M, j ∉ c.edges)
    (u : ℕ) (hu_end : u = (ctx.I.M_graph.edge ⟨j, hjm⟩).1 ∨ u = (ctx.I.M_graph.edge ⟨j, hjm⟩).2) :
    u ∈ S.c_new_M.verts := by
  obtain ⟨hMout_node_sideOut, _, _, _, _, _, _, _, _, _, heM_of_spec, hkept_mem, _, _, _⟩ := S.basic_facts
  rcases S with ⟨M_out, e_o, f_D_o, hMov, hMoχ, he_o_lab, hfl_fD, hiter_fD, hface_o⟩
  let M_out_I := RNewCore.M_out_I ⟨M_out, e_o, f_D_o, hMov, hMoχ, he_o_lab, hfl_fD, hiter_fD, hface_o⟩
  let D_I := RNewCore.D_I ⟨M_out, e_o, f_D_o, hMov, hMoχ, he_o_lab, hfl_fD, hiter_fD, hface_o⟩
  let eM_of := RNewCore.eM_of ⟨M_out, e_o, f_D_o, hMov, hMoχ, he_o_lab, hfl_fD, hiter_fD, hface_o⟩
  let keptCapCells := RNewCore.keptCapCells ⟨M_out, e_o, f_D_o, hMov, hMoχ, he_o_lab, hfl_fD, hiter_fD, hface_o⟩
  let mkOrdM := RNewCore.mkOrdM ⟨M_out, e_o, f_D_o, hMov, hMoχ, he_o_lab, hfl_fD, hiter_fD, hface_o⟩
  let ordCells_M := RNewCore.ordCells_M ⟨M_out, e_o, f_D_o, hMov, hMoχ, he_o_lab, hfl_fD, hiter_fD, hface_o⟩
  let c_new_M := RNewCore.c_new_M ⟨M_out, e_o, f_D_o, hMov, hMoχ, he_o_lab, hfl_fD, hiter_fD, hface_o⟩
  ·
    have hu_lt : u < ctx.I.M_graph.n := by
      have hv := ctx.I.M_graph_isValid _ (List.getElem_mem hjm)
      rcases hu_end with rfl | rfl; exact hv.1; exact hv.2
    by_cases huD : u ∈ D_I
    · exact List.mem_append_left _ huD
    · apply List.mem_append_right
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      have hu_not_node : ¬ M_out_I.IsNode u := by
        -- Case A: suppose `M_out_I.IsNode u` (and `u ∉ D_I`) → contradiction!
        intro huN
        obtain ⟨x, hx⟩ := huN
        dsimp only [M_out_I, NodeMap.relabel] at hx
        cases hmx : M_out.lab x with
        | none => simp [hmx] at hx
        | some v =>
          simp only [hmx, Option.map_some, Option.some.injEq] at hx
          subst hx
          obtain ⟨z₀, hz₀_lab, hz₀_s⟩ := hMout_node_sideOut v ⟨x, hmx⟩
          have hv_notD : v ∉ ctx.D_algo := fun hvD => huD (List.mem_map.mpr ⟨v, hvD, rfl⟩)
          have hv_all_out := ctx.not_on_CD_all_flags_sideOut ⟨z₀, hz₀_lab, hz₀_s⟩ hv_notD
          have hfl₀ : LiftInputData.flagLab ctx.R_cap z₀ = v := Option.some.inj ((ctx.hlab_eq z₀).symm.trans hz₀_lab)
          have hgood := ctx.sideOut_flag_good hz₀_s
          have hvB : v ∈ ctx.B_cap := hfl₀ ▸ hgood.1
          -- Helper: `v` cannot be marked! Because any marked vertex in `B_cap` with a non-`f_out` flag
          -- has that flag on `Side_in`, contradicting `hv_all_out`; and `v` is NOT in `C` or `remVerts`!
          have hv_not_cE : j ∉ ctx.I.cE_M := by
            intro hcE
            -- Then `psiFromAlgo v ∈ cH.verts` and `∈ B_I`, so `psiFromAlgo v ∈ I.C`!
            obtain ⟨_, hv1, hv2⟩ := ctx.M_cyl.hRM_rend.2.2.2.2.2.2.2.1 _
              (List.getElem_mem ctx.M_cyl.hRM_cyl.1) j (ctx.M_cyl.hRM_vortex.2.2.symm ▸ hcE)
            have hu_cH : ctx.D.psiFromAlgo ctx.hD v ∈ ctx.I.cH.verts := by
              rw [ctx.M_cyl.hRM_vortex.2.1] at hv1 hv2
              rcases hu_end with h1 | h2; exact h1 ▸ hv1; exact h2 ▸ hv2
            have hu_C : ctx.D.psiFromAlgo ctx.hD v ∈ ctx.I.C :=
              ctx.M_cyl.hRM_cH_cap _ hu_cH (ctx.hM_cyl_B ▸ Finset.mem_image_of_mem _ hvB)
            have hv_C : v ∈ ctx.D.C := by
              have hu_ltJ : ctx.D.psiFromAlgo ctx.hD v < ctx.D.baseG := by
                have hltJ : ctx.D.psiFromAlgo ctx.hD v < ctx.I.J.n :=
                  (ctx.I.hRJ_rend.2.2.2.2.1 _ ctx.I.cH_mem).2.2.1 _ hu_cH
                unfold LiftInputData.baseG; change _ < ctx.D.J.n at hltJ; wr_omega
              have hveq : v = ctx.D.psiFromAlgo ctx.hD v := by
                conv_lhs => rw [← ctx.hinv_B v hvB]
                exact ctx.D.psiToAlgo_of_lt_baseG ctx.hD hu_ltJ
              rw [hveq, ctx.D.C_eq ctx.hD]; exact hu_C
            have hv_mark : ctx.D.isMarkAlgo ctx.R_cap v = true := by
              simp only [LiftInputData.isMarkAlgo, decide_eq_true_eq]; exact Or.inl hv_C
            -- Find a non-`f_out` flag at `v` (from the spoke `(v, J.n + r)` in `G_cap_algo`!):
            obtain ⟨r, hr, hvr⟩ := List.mem_iff_getElem.mp hv_C
            have hsp_adj : ctx.D.G_cap_algo.adj.Adj (ctx.D.J.n + r) v := by
              have hne : ctx.D.J.n + r ≠ v := by
                have hvJ : v < ctx.D.J.n := by
                  have hltJ : ctx.D.psiFromAlgo ctx.hD v < ctx.I.J.n :=
                    (ctx.I.hRJ_rend.2.2.2.2.1 _ ctx.I.cH_mem).2.2.1 _ hu_cH
                  have hu_ltB : ctx.D.psiFromAlgo ctx.hD v < ctx.D.baseG := by
                    unfold LiftInputData.baseG; change _ < ctx.D.J.n at hltJ; wr_omega
                  have hveq : v = ctx.D.psiFromAlgo ctx.hD v := by
                    conv_lhs => rw [← ctx.hinv_B v hvB]
                    exact ctx.D.psiToAlgo_of_lt_baseG ctx.hD hu_ltB
                  rw [hveq]; exact hltJ
                wr_omega
              refine ⟨hne, (ctx.D.J.n + r, v), ?_, Or.inl ⟨rfl, rfl⟩⟩
              change (ctx.D.J.n + r, v) ∈ ctx.D.capEdgesTagged.map Prod.fst
              rw [List.mem_map]
              refine ⟨((ctx.D.J.n + r, v), 3, 0), ?_, rfl⟩
              unfold LiftInputData.capEdgesTagged
              apply List.mem_append_right
              rw [List.mem_map]
              refine ⟨(ctx.D.J.n + r, v), ?_, rfl⟩
              unfold LiftInputData.capAuxEdges
              apply List.mem_append_left; apply List.mem_append_right
              rw [List.mem_map]
              exact ⟨r, List.mem_range.mpr hr, by rw [List.getD_eq_getElem _ _ hr, hvr]⟩
            obtain ⟨e_sp, he_sp_lt, he_sp_joins⟩ : ∃ (e : ℕ) (he : e < ctx.D.G_cap_algo.m),
                Joins (ctx.D.G_cap_algo.edge ⟨e, he⟩) (ctx.D.J.n + r) v := by
              obtain ⟨_, ed, hed, hj'⟩ := hsp_adj
              obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hed
              exact ⟨idx, hidx, by change Joins (ctx.D.G_cap_algo.edges[idx]'hidx) _ _; rw [hget]; exact hj'⟩
            obtain ⟨c_sp_idx, he_sp_in, _⟩ := ctx.hR_rend.2.2.2.2.2.2.2.2.1 e_sp he_sp_lt
            have hc_sp_mem : ctx.R_cap.cells[c_sp_idx] ∈ ctx.R_cap.cells := List.getElem_mem c_sp_idx.2
            obtain ⟨_, hv_sp1, hv_sp2⟩ := ctx.hR_rend.2.2.2.2.2.2.2.1 _ hc_sp_mem e_sp he_sp_in
            have hv_in_csp : v ∈ ctx.R_cap.cells[c_sp_idx].verts := by
              rcases he_sp_joins with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact hv_sp2; exact hv_sp1
            have hv_port_csp : v ∈ ctx.R_cap.cells[c_sp_idx].ports :=
              ctx.hR_rend.2.2.2.2.2.2.2.2.2.2.1 _ hc_sp_mem v hv_in_csp ((ctx.hDCS.1 v).mpr hvB)
            obtain ⟨hcf_sp, happ_sp⟩ := (ctx.hR_rend.2.2.2.2.1 _ hc_sp_mem).2.2.2
            obtain ⟨r_sp, hsf_sp, pos_sp, _, _, hlab_sp⟩ := happ_sp
            obtain ⟨ip, hip, hget_ip⟩ := List.mem_iff_getElem.mp hv_port_csp
            let w_sp := ctx.A.faceStep^[pos_sp ⟨ip, hip⟩] r_sp
            have hsf_w : ctx.A.SameFace ⟨ctx.R_cap.cells[c_sp_idx].face, hcf_sp⟩ w_sp :=
              hsf_sp.trans (ctx.A.sameFace_faceStep_iterate r_sp _)
            have hw_lab : ctx.A.lab w_sp = some v := (hlab_sp ⟨ip, hip⟩).trans (congrArg some hget_ip)
            have hw_no_out : ∀ h : ctx.R_cap.outer < ctx.A.F, ¬ ctx.A.SameFace ⟨ctx.R_cap.outer, h⟩ w_sp := fun h ho =>
              ctx.hR_rend.2.2.2.2.2.1 _ hc_sp_mem hcf_sp h (hsf_w.trans ho.symm)
            exact ctx.hCD_sep' (.trans _ w_sp _ (ctx.hACV.hmark_in v hv_mark w_sp hw_lab hw_no_out)
              (hv_all_out w_sp hw_lab).symm)
          -- Also `j` cannot be a remaining-piece edge!
          have hv_not_rem : ∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i → ¬ isRemEdgeM ctx.I i j := by
            intro i hrem hje
            -- Then `u = psiFromAlgo v ∈ remVerts I i`, so `v` has `isRemVAlgo v = true`, hence `isMarkAlgo = true`!
            obtain ⟨hlt_k, f, hf⟩ := hje
            have heM_eq : ctx.I.M_graph.edge ⟨j, hjm⟩ = ctx.I.J.edge (ctx.I.A_J.pieceEdge i f) := by
              rw [ctx.I.M_graph_edge_of_lt_kept ⟨j, hjm⟩ hlt_k]
              change ctx.I.J.edge ((mKeptEdgeList ctx.I)[j]'hlt_k) = _
              rw [← hf]
            have hfv := (ctx.I.P_J i).valid _ (List.getElem_mem f.2)
            have hu_rem : ctx.D.psiFromAlgo ctx.hD v ∈ remVerts ctx.I i := by
              rw [heM_eq, ctx.I.A_J.pieceEdge_eq] at hu_end
              rcases hu_end with h1 | h2
              · exact ⟨_, hfv.1, h1.symm⟩
              · exact ⟨_, hfv.2, h2.symm⟩
            have hv_rem_ltJ : ctx.D.psiFromAlgo ctx.hD v < ctx.D.J.n := by
              obtain ⟨y, hy, hyu⟩ := hu_rem; exact hyu ▸ ctx.D.A_J.emb_lt i y hy
            have hv_rem_ltB : ctx.D.psiFromAlgo ctx.hD v < ctx.D.baseG := by
              unfold LiftInputData.baseG; wr_omega
            have hv_eq_u : v = ctx.D.psiFromAlgo ctx.hD v := by
              conv_lhs => rw [← ctx.hinv_B v hvB]
              exact ctx.D.psiToAlgo_of_lt_baseG ctx.hD hv_rem_ltB
            have hv_rem_t : ctx.D.isRemVAlgo v = true :=
              (ctx.D.isRemVAlgo_eq_true_iff ctx.hD v).mpr ⟨i, hrem, hv_eq_u ▸ hu_rem⟩
            have hv_mark : ctx.D.isMarkAlgo ctx.R_cap v = true := by
              simp only [LiftInputData.isMarkAlgo, decide_eq_true_eq]; exact Or.inr (Or.inl hv_rem_t)
            -- `j` itself is in `capKeepJTagged` (since `j ∉ cE_M` → `pieceEdge i f ∉ cH.edges`), so `v` has a non-`f_out` flag!
            have heJ_not_cH : (ctx.I.A_J.pieceEdge i f).1 ∉ ctx.D.cH.edges := fun hcH =>
              hv_not_cE ((ctx.I.mem_cE_M_iff j).mpr ⟨hjm, (ctx.I.isVortexEdgeM_eq_true_iff ⟨j, hjm⟩).mpr
                ⟨hlt_k, hf ▸ ctx.D.cH_eq ctx.hD ▸ hcH⟩⟩)
            have hArr := ctx.hD.2.2.2.2.2.2.2.2.2.2
            have how_i : ctx.D.ownerEJ.getD (ctx.I.A_J.pieceEdge i f).1 0 = i.1 + 1 :=
              ((hArr.2.2.2.2.2.2.2.2.2.1 (ctx.I.A_J.pieceEdge i f)).2 i).mpr ⟨f, rfl⟩
            have hef_f : ctx.D.extFlag i.1 = false := by
              cases hb : ctx.D.extFlag i.1
              · rfl
              · exact (hrem ((ctx.D.extFlag_eq_true_iff ctx.hD i).mp hb)).elim
            have htag_m : (ctx.D.J.edges.getD (ctx.I.A_J.pieceEdge i f).1 (0, 0), 1, (ctx.I.A_J.pieceEdge i f).1) ∈
                ctx.D.capEdgesTagged := by
              unfold LiftInputData.capEdgesTagged
              apply List.mem_append_left; apply List.mem_append_left
              unfold LiftInputData.capKeepJTagged; rw [List.mem_filterMap]
              refine ⟨(ctx.I.A_J.pieceEdge i f).1, List.mem_range.mpr (ctx.I.A_J.pieceEdge i f).2, ?_⟩
              have hcond : (ctx.I.A_J.pieceEdge i f).1 ∉ ctx.D.cH.edges ∧
                  (ctx.D.ownerEJ.getD (ctx.I.A_J.pieceEdge i f).1 0 = 0 ∨
                   ctx.D.extFlag (ctx.D.ownerEJ.getD (ctx.I.A_J.pieceEdge i f).1 0 - 1) = false) :=
                ⟨heJ_not_cH, Or.inr (by rw [how_i, Nat.add_sub_cancel]; exact hef_f)⟩
              have hdec := decide_eq_true hcond
              have hne0 : ctx.D.ownerEJ.getD (ctx.I.A_J.pieceEdge i f).1 0 ≠ 0 := by wr_omega
              dsimp only
              rw [ite_eq_left hdec]; simp only [hne0, ↓reduceIte]
            obtain ⟨e_r, he_r_lt, hget_r⟩ := List.mem_iff_getElem.mp htag_m
            have he_r_m : e_r < ctx.D.G_cap_algo.m := by
              change e_r < (ctx.D.capEdgesTagged.map Prod.fst).length; rw [List.length_map]; exact he_r_lt
            obtain ⟨c_r_idx, he_r_in, _⟩ := ctx.hR_rend.2.2.2.2.2.2.2.2.1 e_r he_r_m
            have hc_r_mem := List.getElem_mem c_r_idx.2
            obtain ⟨_, hv_r1, hv_r2⟩ := ctx.hR_rend.2.2.2.2.2.2.2.1 _ hc_r_mem e_r he_r_in
            have hed_r : ctx.D.G_cap_algo.edge ⟨e_r, he_r_m⟩ = ctx.I.M_graph.edge ⟨j, hjm⟩ := by
              have h1 : ctx.D.G_cap_algo.edge ⟨e_r, he_r_m⟩ = (ctx.D.capEdgesTagged[e_r]'he_r_lt).1 := by
                change (ctx.D.capEdgesTagged.map Prod.fst)[e_r]'(by rw [List.length_map]; exact he_r_lt) = _
                exact List.getElem_map _
              rw [h1, hget_r, heM_eq]
              exact List.getD_eq_getElem _ _ (ctx.I.A_J.pieceEdge i f).2
            have hv_in_cr : v ∈ ctx.R_cap.cells[c_r_idx].verts := by
              have hv_r1' : (ctx.D.G_cap_algo.edge ⟨e_r, he_r_m⟩).1 ∈ ctx.R_cap.cells[c_r_idx].verts := hv_r1
              have hv_r2' : (ctx.D.G_cap_algo.edge ⟨e_r, he_r_m⟩).2 ∈ ctx.R_cap.cells[c_r_idx].verts := hv_r2
              rw [hed_r] at hv_r1' hv_r2'
              rcases hu_end with h1 | h2
              · rw [hv_eq_u, h1]; exact hv_r1'
              · rw [hv_eq_u, h2]; exact hv_r2'
            have hv_port_cr : v ∈ ctx.R_cap.cells[c_r_idx].ports :=
              ctx.hR_rend.2.2.2.2.2.2.2.2.2.2.1 _ hc_r_mem v hv_in_cr ((ctx.hDCS.1 v).mpr hvB)
            obtain ⟨hcf_r, happ_r⟩ := (ctx.hR_rend.2.2.2.2.1 _ hc_r_mem).2.2.2
            obtain ⟨r_r, hsf_r, pos_r, _, _, hlab_r⟩ := happ_r
            obtain ⟨ip, hip, hget_ip⟩ := List.mem_iff_getElem.mp hv_port_cr
            let w_r := ctx.A.faceStep^[pos_r ⟨ip, hip⟩] r_r
            have hsf_w : ctx.A.SameFace ⟨ctx.R_cap.cells[c_r_idx].face, hcf_r⟩ w_r :=
              hsf_r.trans (ctx.A.sameFace_faceStep_iterate r_r _)
            have hw_lab : ctx.A.lab w_r = some v := (hlab_r ⟨ip, hip⟩).trans (congrArg some hget_ip)
            have hw_no_out : ∀ h : ctx.R_cap.outer < ctx.A.F, ¬ ctx.A.SameFace ⟨ctx.R_cap.outer, h⟩ w_r := fun h ho =>
              ctx.hR_rend.2.2.2.2.2.1 _ hc_r_mem hcf_r h (hsf_w.trans ho.symm)
            exact ctx.hCD_sep' (.trans _ w_r _ (ctx.hACV.hmark_in v hv_mark w_r hw_lab hw_no_out)
              (hv_all_out w_r hw_lab).symm)
          -- Now `j` is non-`cE_M` and non-remaining → comes from a `capKind ∈ {0, 2}` edge `e` of `G_cap_algo`!
          obtain ⟨e, hk_e, horig_e, hed_e⟩ := ctx.exists_capEdge_of_M_edge (eM := ⟨j, hjm⟩) hv_not_cE hv_not_rem
          obtain ⟨c_idx, he_in, _⟩ := ctx.hR_rend.2.2.2.2.2.2.2.2.1 e.1 e.2
          have hc_mem := List.getElem_mem c_idx.2
          obtain ⟨_, hv1, hv2⟩ := ctx.hR_rend.2.2.2.2.2.2.2.1 _ hc_mem e.1 he_in
          have hv_in_c : v ∈ ctx.R_cap.cells[c_idx].verts := by
            have hv1' : (ctx.D.G_cap_algo.edge e).1 ∈ ctx.R_cap.cells[c_idx].verts := hv1
            have hv2' : (ctx.D.G_cap_algo.edge e).2 ∈ ctx.R_cap.cells[c_idx].verts := hv2
            rw [hed_e] at hv1' hv2'
            rcases hu_end with h1 | h2
            · rw [← ctx.hinv_B v hvB, h1]; exact hv1'
            · rw [← ctx.hinv_B v hvB, h2]; exact hv2'
          have hv_port_c : v ∈ ctx.R_cap.cells[c_idx].ports :=
            ctx.hR_rend.2.2.2.2.2.2.2.2.2.2.1 _ hc_mem v hv_in_c ((ctx.hDCS.1 v).mpr hvB)
          have hpos_c : 0 < ctx.R_cap.cells[c_idx].ports.length := List.length_pos_of_mem hv_port_c
          obtain ⟨hcf_c, happ_c⟩ := (ctx.hR_rend.2.2.2.2.1 _ hc_mem).2.2.2
          obtain ⟨r_c, hsf_c, pos_c, _, _, hlab_c⟩ := happ_c
          obtain ⟨ip, hip, hget_ip⟩ := List.mem_iff_getElem.mp hv_port_c
          let w_c := ctx.A.faceStep^[pos_c ⟨ip, hip⟩] r_c
          have hsf_w : ctx.A.SameFace ⟨ctx.R_cap.cells[c_idx].face, hcf_c⟩ w_c :=
            hsf_c.trans (ctx.A.sameFace_faceStep_iterate r_c _)
          have hw_lab : ctx.A.lab w_c = some v := (hlab_c ⟨ip, hip⟩).trans (congrArg some hget_ip)
          have hcf_out : ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out ⟨ctx.R_cap.cells[c_idx].face, hcf_c⟩ :=
            .trans _ w_c _ (hv_all_out w_c hw_lab) ((Map.sameFace_iff_eqvGen.mp hsf_w.symm).mono fun _ _ h => Or.inl h)
          have hc_kept : ctx.R_cap.cells[c_idx] ∈ keptCapCells :=
            (hkept_mem _).mpr ⟨hc_mem, hcf_c, hcf_out, hpos_c⟩
          have hj_in_ord : j ∈ (mkOrdM ctx.R_cap.cells[c_idx]).edges := by
            obtain ⟨hlt', hnrem', htoG', _⟩ := heM_of_spec e.1 e.2 hk_e
            have heM_eq : (⟨eM_of e.1, hlt'⟩ : Fin ctx.I.M_graph.m) = ⟨j, hjm⟩ :=
              toGEdgeIdx_injOn ctx.I hnrem' hv_not_rem (htoG'.trans horig_e)
            have hj_eq : eM_of e.1 = j := congrArg Fin.val heM_eq
            rw [← hj_eq]
            exact List.mem_map.mpr ⟨e.1, List.mem_filter.mpr ⟨he_in, decide_eq_true hk_e⟩, rfl⟩
          exact hj_not_ord (mkOrdM ctx.R_cap.cells[c_idx]) (List.mem_map.mpr ⟨_, hc_kept, rfl⟩) hj_in_ord
      refine ⟨hu_lt, hu_not_node, ?_⟩
      · -- Case B: suppose `u ∈ cM.verts` for some `cM ∈ ordCells_M` (and `u ∉ D_I`, `¬ M_out_I.IsNode u`) → contradiction!
        intro cM hcM hu_cM
        obtain ⟨c, hc_kept, rfl⟩ := List.mem_map.mp hcM
        obtain ⟨hc_mem, hcf, hs, hpos⟩ := (hkept_mem c).mp hc_kept
        obtain ⟨hcmr, _, hport_cl, hverts_cl, hno_k1⟩ := ctx.sideOut_cell_clean hc_mem hcf hs hpos
        obtain ⟨v, hv_c, rfl⟩ := List.mem_map.mp hu_cM
        obtain ⟨hv_act, hv_nrem, hv_nC', hv_nextJ⟩ := hverts_cl v hv_c
        have hv_notB : v ∉ ctx.B_cap := by
          intro hvB
          have hv_port : v ∈ c.ports := ctx.hR_rend.2.2.2.2.2.2.2.2.2.2.1 c hc_mem v hv_c ((ctx.hDCS.1 v).mpr hvB)
          obtain ⟨_, happ_c⟩ := (ctx.hR_rend.2.2.2.2.1 c hc_mem).2.2.2
          obtain ⟨r_c, hsf_c, pos_c, _, _, hlab_c⟩ := happ_c
          obtain ⟨ip, hip, hget_ip⟩ := List.mem_iff_getElem.mp hv_port
          let w_c := ctx.A.faceStep^[pos_c ⟨ip, hip⟩] r_c
          have hw_s : ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out w_c := by
            dsimp only [Map.SameFaceSide] at hs ⊢
            have hsf_cw : ctx.A.toMap.SameFace ⟨c.face, hcf⟩ w_c := hsf_c.trans (ctx.A.sameFace_faceStep_iterate r_c _)
            exact Relation.EqvGen.trans _ ⟨c.face, hcf⟩ _ hs
              (@Relation.EqvGen.mono _ _ (ctx.A.toMap.faceStepOff (ctx.A.toMap.OnCycle ctx.C_D))
                (fun _ _ h => Or.inl h) _ _ (Map.sameFace_iff_eqvGen.mp hsf_cw))
          have hw_lab : ctx.A.lab w_c = some v := (hlab_c ⟨ip, hip⟩).trans (congrArg some hget_ip)
          exact hu_not_node ⟨e_o ⟨w_c, Or.inl hw_s⟩, by simp [M_out_I, he_o_lab, hw_lab]⟩
        -- `j` cannot be a remaining-piece edge (since `psiFromAlgo v ∉ remVerts I i`):
        have hj_not_rem : ∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i → ¬ isRemEdgeM ctx.I i j := by
          intro i hrem ⟨hlt_k, f, hf⟩
          have heM_eq : ctx.I.M_graph.edge ⟨j, hjm⟩ = ctx.I.J.edge (ctx.I.A_J.pieceEdge i f) := by
            rw [ctx.I.M_graph_edge_of_lt_kept ⟨j, hjm⟩ hlt_k]
            change ctx.I.J.edge ((mKeptEdgeList ctx.I)[j]'hlt_k) = _
            rw [← hf]
          have hfv := (ctx.I.P_J i).valid _ (List.getElem_mem f.2)
          rw [heM_eq, ctx.I.A_J.pieceEdge_eq] at hu_end
          have hrv : ctx.D.psiFromAlgo ctx.hD v ∈ remVerts ctx.I i := by
            rcases hu_end with h1 | h2; exact ⟨_, hfv.1, h1.symm⟩; exact ⟨_, hfv.2, h2.symm⟩
          exact (ctx.good_vert_spec hv_act hv_nrem hv_nC' hv_nextJ).2.2.2.2.2.1 i hrem hrv
        -- `j` cannot be in `I.cE_M`: if `j ∈ I.cE_M`, `psiFromAlgo v ∈ cH.verts`, and since `v ∉ B_cap`,
        -- `v ∈ c.verts \ c.ports` has an incident `G_cap_algo`-edge, while every vertex of `cH.verts \ C`
        -- is isolated in `G_cap`!
        have hj_not_cE : j ∉ ctx.I.cE_M := by
          intro hcE
          obtain ⟨_, hv1, hv2⟩ := ctx.M_cyl.hRM_rend.2.2.2.2.2.2.2.1 _
            (List.getElem_mem ctx.M_cyl.hRM_cyl.1) j (ctx.M_cyl.hRM_vortex.2.2.symm ▸ hcE)
          have hu_cH : ctx.D.psiFromAlgo ctx.hD v ∈ ctx.I.cH.verts := by
            rw [ctx.M_cyl.hRM_vortex.2.1] at hv1 hv2
            rcases hu_end with h1 | h2; exact h1 ▸ hv1; exact h2 ▸ hv2
          have hu_notB : ctx.D.psiFromAlgo ctx.hD v ∉ ctx.B_I := fun hBI =>
            hv_notB (ctx.D.psiToAlgo_psiFromAlgo ctx.hD hv_act ▸ (ctx.hinv_BI _ hBI).1)
          have hu_notC : ctx.D.psiFromAlgo ctx.hD v ∉ ctx.I.C := fun hC =>
            hu_notB (ctx.hM_cyl_B ▸ ctx.M_cyl.hC_sub _ hC)
          -- Meanwhile `v ∈ c.verts \ c.ports` with `0 < c.ports.length` → `v` has an incident edge in `G_cap_algo`
          -- → `psiFromAlgo v` has an incident edge in `I.G_cap`!
          have hadj_v : ∃ w, ctx.D.G_cap_algo.adj.Adj v w := by
            rcases ctx.hDCS.2.1 c hc_mem with ⟨N, _, hc_grp⟩ | ⟨_, _, hc_adj⟩
            · have hv_notp : v ∉ c.ports := fun hp => hv_notB (hport_cl v hp).2.2
              have hv_om : omittedCompNbrs ctx.D.G_cap_algo ctx.B_cap v = N := by
                rcases (hc_grp.2.1 v).mp hv_c with hN | hom
                · exact (hv_notp (List.mem_toFinset.mp (hc_grp.1.symm ▸ hN))).elim
                · exact hom.2.2
              have hp0_N : c.ports[0]'hpos ∈ omittedCompNbrs ctx.D.G_cap_algo ctx.B_cap v := by
                rw [hv_om, ← hc_grp.1, List.mem_toFinset]; exact List.getElem_mem hpos
              obtain ⟨_, _, w0, _, hreach, hw0_adj⟩ := Finset.mem_filter.mp hp0_N
              obtain ⟨q⟩ := hreach
              cases q with
              | nil => exact ⟨_, hw0_adj⟩
              | cons hstep _ => exact ⟨_, hstep⟩
            · exact (hv_notB (hport_cl v ((hc_adj.1 v).mpr ((hc_adj.2.1 v).mp hv_c))).2.2).elim
          obtain ⟨w, hvw⟩ := hadj_v
          have hadj_I : ctx.I.G_cap.adj.Adj (ctx.D.psiFromAlgo ctx.hD v) (ctx.D.psiFromAlgo ctx.hD w) :=
            ctx.D.G_cap_algo_adj_psiFromAlgo ctx.hD hvw
          obtain ⟨hne_I, ed, hed_cap, hjoins_I⟩ := hadj_I
          have hu_ltJ : ctx.D.psiFromAlgo ctx.hD v < ctx.I.J.n :=
            (ctx.I.hRJ_rend.2.2.2.2.1 _ ctx.I.cH_mem).2.2.1 _ hu_cH
          have hu_notN_RJ : ¬ ctx.I.R_J.map.IsNode (ctx.D.psiFromAlgo ctx.hD v) := fun hN =>
            hu_notC (ctx.I.hRJ_rend.2.2.2.2.2.2.2.2.2.2.1 _ ctx.I.cH_mem _ hu_cH hN)
          unfold LiftInput.G_cap assemble at hed_cap
          rcases List.mem_append.mp hed_cap with hC | hP
          · simp only [LiftInput.C_cap_graph, List.mem_append] at hC
            rcases hC with ((((h | h) | h) | h) | h) | h
            · simp only [LiftInput.capKeepEdges, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at h
              obtain ⟨eJ, hkc, rfl⟩ := h
              have hnot_cH := ((ctx.I.keepCapEdge_eq_true_iff eJ).mp hkc).1
              obtain ⟨idxJ, heJ_in, _⟩ := ctx.I.hRJ_rend.2.2.2.2.2.2.2.2.1 eJ.1 eJ.2
              have hidxJ_ne : idxJ ≠ ⟨ctx.I.R_J.center, ctx.I.hRJ_cyl.1⟩ := fun hEq =>
                hnot_cH (by simpa [LiftInput.cH, hEq] using heJ_in)
              obtain ⟨_, hj1, hj2⟩ := ctx.I.hRJ_rend.2.2.2.2.2.2.2.1 _ (List.getElem_mem idxJ.2) eJ.1 heJ_in
              have hu_in_idxJ : ctx.D.psiFromAlgo ctx.hD v ∈ ctx.I.R_J.cells[idxJ].verts := by
                rcases hjoins_I with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ hj1; exact h2 ▸ hj2
              exact hu_notN_RJ (ctx.I.hRJ_rend.2.2.2.2.2.2.2.2.2.2.2 idxJ ⟨ctx.I.R_J.center, ctx.I.hRJ_cyl.1⟩
                hidxJ_ne _ hu_in_idxJ hu_cH)
            · simp only [LiftInput.ΩRimEdges, List.mem_map, List.mem_finRange, true_and] at h
              obtain ⟨t, rfl⟩ := h
              have huΩ : ctx.D.psiFromAlgo ctx.hD v ∈ ctx.I.Ω := by
                rcases hjoins_I with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact h1 ▸ List.getElem_mem _
                · exact h2 ▸ List.getElem_mem _
              exact hu_notB (ctx.hBI_link.1 (List.mem_toFinset.mpr huΩ))
            · simp only [LiftInput.CRimEdges, List.mem_map, List.mem_finRange, true_and] at h
              obtain ⟨r, rfl⟩ := h
              rcases hjoins_I with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hu_notC (h1 ▸ List.getElem_mem _)
              · exact hu_notC (h2 ▸ List.getElem_mem _)
            · simp only [LiftInput.C'RimEdges, List.mem_map, List.mem_finRange, true_and] at h
              obtain ⟨r, rfl⟩ := h
              rcases hjoins_I with ⟨h1, _⟩ | ⟨_, h2⟩ <;> dsimp only at * <;> wr_omega
            · simp only [LiftInput.spoke1Edges, List.mem_map, List.mem_finRange, true_and] at h
              obtain ⟨r, rfl⟩ := h
              rcases hjoins_I with ⟨h1, _⟩ | ⟨_, h2⟩
              · dsimp only at h1; wr_omega
              · exact hu_notC (h2 ▸ List.getElem_mem _)
            · simp only [LiftInput.spoke2Edges, List.mem_map, List.mem_finRange, true_and] at h
              obtain ⟨r, rfl⟩ := h
              rcases hjoins_I with ⟨h1, _⟩ | ⟨_, h2⟩
              · dsimp only at h1; wr_omega
              · exact hu_notC (h2 ▸ List.getElem_mem _)
          · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hP
            obtain ⟨j0, ep, hep, rfl⟩ := hP
            have hval := (ctx.I.PGext j0).valid ep hep
            have hex : ∃ x < (ctx.I.PGext j0).graph.n,
                assembleEmb ctx.I.C_cap_graph ctx.I.portsExt ctx.I.PGext j0 x = ctx.D.psiFromAlgo ctx.hD v := by
              rcases hjoins_I with ⟨h1, _⟩ | ⟨_, h2⟩
              · dsimp only at h1; exact ⟨ep.1, hval.1, h1⟩
              · dsimp only at h2; exact ⟨ep.2, hval.2, h2⟩
            obtain ⟨x, hx, hxu⟩ := hex
            by_cases hp : ∃ p ∈ ctx.I.portsExt j0, (ctx.I.PGext j0).portVert p = x
            · obtain ⟨p, hp_m, rfl⟩ := hp
              rw [assembleEmb_port j0 hp_m] at hxu
              -- `p` is a terminal of exterior piece `j0`, AND `p ∈ cH.verts` → by
              -- `IsExteriorPiece`, `p ∈ C`!
              have hext := (ctx.I.mem_extList_iff _).mp (List.getElem_mem j0.2)
              have hx_emb : ctx.I.A_J.emb ctx.I.extList[j0] ((ctx.I.PJext j0).portVert p) = p :=
                ctx.I.A_J.emb_port _ p hp_m
              have hport_lt := (ctx.I.PJext j0).portVert_lt p hp_m
              have hpC : p ∈ ctx.I.C := hx_emb ▸ (hext.2 _ hport_lt (hx_emb.symm ▸ hxu ▸ hu_cH)).2
              exact hu_notC (hxu ▸ hpC)
            · rw [assembleEmb_priv j0 hp] at hxu
              have hoff : ctx.I.C_cap_graph.n ≤ assembleOffset ctx.I.C_cap_graph ctx.I.portsExt ctx.I.PGext j0 :=
                Nat.le_add_right _ _
              change ctx.I.J.n + ctx.I.C.length ≤ _ at hoff; wr_omega
        -- Now `j` is non-`cE_M` and non-remaining → comes from a `capKind ∈ {0, 2}` edge `e` of `G_cap_algo`!
        obtain ⟨e, hk_e, horig_e, hed_e⟩ := ctx.exists_capEdge_of_M_edge (eM := ⟨j, hjm⟩) hj_not_cE hj_not_rem
        obtain ⟨c'_idx, he_in, _⟩ := ctx.hR_rend.2.2.2.2.2.2.2.2.1 e.1 e.2
        have hc'_mem := List.getElem_mem c'_idx.2
        obtain ⟨_, hv1, hv2⟩ := ctx.hR_rend.2.2.2.2.2.2.2.1 _ hc'_mem e.1 he_in
        have hv_in_c' : v ∈ ctx.R_cap.cells[c'_idx].verts := by
          change (ctx.D.G_cap_algo.edge e).1 ∈ _ at hv1
          change (ctx.D.G_cap_algo.edge e).2 ∈ _ at hv2
          rw [hed_e] at hv1 hv2
          rcases hu_end with h1 | h2
          · rw [← ctx.D.psiToAlgo_psiFromAlgo ctx.hD hv_act, h1]; exact hv1
          · rw [← ctx.D.psiToAlgo_psiFromAlgo ctx.hD hv_act, h2]; exact hv2
        obtain ⟨c_idx, hget_c⟩ : ∃ idx : Fin ctx.R_cap.cells.length, ctx.R_cap.cells[idx] = c := by
          obtain ⟨r, hr, hgetr⟩ := List.mem_iff_getElem.mp hc_mem; exact ⟨⟨r, hr⟩, hgetr⟩
        have hidx_eq : c'_idx = c_idx := by
          by_contra hne
          have hvN := ctx.hR_rend.2.2.2.2.2.2.2.2.2.2.2 c'_idx c_idx hne v hv_in_c' (hget_c.symm ▸ hv_c)
          exact hv_notB ((ctx.hDCS.1 v).mp hvN)
        have he_in_c : e.1 ∈ c.edges := hget_c ▸ hidx_eq ▸ he_in
        obtain ⟨hlt', hnrem', htoG', _⟩ := heM_of_spec e.1 e.2 hk_e
        have heM_eq : (⟨eM_of e.1, hlt'⟩ : Fin ctx.I.M_graph.m) = ⟨j, hjm⟩ :=
          toGEdgeIdx_injOn ctx.I hnrem' hj_not_rem (htoG'.trans horig_e)
        have hj_eq : eM_of e.1 = j := congrArg Fin.val heM_eq
        have hj_in_cM : j ∈ (mkOrdM c).edges := by
          rw [← hj_eq]
          exact List.mem_map.mpr ⟨e.1, List.mem_filter.mpr ⟨he_in_c, decide_eq_true hk_e⟩, rfl⟩
        exact hj_not_ord (mkOrdM c) (List.mem_map.mpr ⟨c, hc_kept, rfl⟩) hj_in_cM

private theorem RNewCore.isRendition_and_cyl {ctx : Phase4Ctx} (S : RNewCore ctx) :
    S.R_new.IsRendition ⟨ctx.I.M_graph, ctx.I.Ω⟩ ∧ S.R_new.IsCylindrical ∧ 4 ≤ ctx.D_algo.length := by
  obtain ⟨_, _, hMoutI_v, _, _, hMoutI_lt, hD_algo_sideOut, hD_I_nodup, hD_I_sub, _,
    heM_of_spec, hkept_mem, hkept_cap_idx, hkept_orig_idx, _⟩ := S.basic_facts
  have hord_clean := S.ord_clean
  have hc_new_end_one := S.c_new_end_one
  have hcells_len_S := S.cells_len
  have hget_ord_S := S.get_ord
  have hget_cen_S := S.get_cen
  rcases S with ⟨M_out, e_o, f_D_o, hMov, hMoχ, he_o_lab, hfl_fD, hiter_fD, hface_o⟩
  let S0 : RNewCore ctx := ⟨M_out, e_o, f_D_o, hMov, hMoχ, he_o_lab, hfl_fD, hiter_fD, hface_o⟩
  let M_out_I := S0.M_out_I; let D_I := S0.D_I; let eM_of := S0.eM_of
  let keptCapCells := S0.keptCapCells; let mkOrdM := S0.mkOrdM
  let ordCells_M := S0.ordCells_M; let c_new_M := S0.c_new_M; let R_new := S0.R_new
  have hMoutI_χ : M_out_I.eulerChar = 2 := hMoχ
  have hcells_len : R_new.cells.length = ordCells_M.length + 1 := hcells_len_S
  have hget_ord : ∀ (k : ℕ) (hk : k < ordCells_M.length),
      R_new.cells[k]'(by wr_omega) = ordCells_M[k]'hk := hget_ord_S
  have hget_cen : R_new.cells[ordCells_M.length]'(by wr_omega) = c_new_M := hget_cen_S
  have hR_new_rend : R_new.IsRendition ⟨ctx.I.M_graph, ctx.I.Ω⟩ := by
    have hΩ_map : ctx.D.Ω.map (ctx.D.psiFromAlgo ctx.hD) = ctx.I.Ω := by
      change ctx.D.Ω.map (ctx.D.psiFromAlgo ctx.hD) = ctx.D.Ω
      conv_rhs => rw [← List.map_id ctx.D.Ω]
      exact List.map_congr_left fun v hv =>
        ctx.D.psiFromAlgo_of_lt_baseG ctx.hD (by
          have := ctx.D.A_J.R_lt v (ctx.hD.2.2.1 (List.mem_toFinset.mpr hv))
          unfold LiftInputData.baseG; wr_omega)
    obtain ⟨hfo_k, hfo_ne_D, _, _, hfo_sf, hfo_app⟩ := hface_o ctx.f_out (.refl _)
    have houter_app : M_out_I.AppearsAround ⟨R_new.outer, (e_o ⟨ctx.f_out, Or.inl (.refl _)⟩).2⟩ ctx.I.Ω := by
      have hfin : (⟨R_new.outer, (e_o ⟨ctx.f_out, Or.inl (.refl _)⟩).2⟩ : Fin M_out_I.F) = e_o ⟨ctx.f_out, hfo_k⟩ := rfl
      rw [hfin, ← hΩ_map]
      obtain ⟨_, happ_Ω⟩ := ctx.hR_rend.2.2.2.1
      exact appearsAround_relabel (hfo_app ctx.D.Ω happ_Ω) (ctx.D.psiFromAlgo ctx.hD)
    have hfD_app : M_out_I.AppearsAround f_D_o D_I := by
      have hlen_D : D_I.length = ctx.C_D.length := by
        simp [D_I, ctx.hACV.hD_eq]
      refine appearsAround_of_len_lab' (hfl_fD.trans hlen_D.symm) fun i => ?_
      have hi' : i.1 < ctx.C_D.length := by wr_omega
      dsimp only [M_out_I, NodeMap.relabel]
      rw [(hiter_fD ⟨i.1, hi'⟩).2, ctx.hlab_eq]
      simp [D_I, ctx.hACV.hD_eq]
    -- Edge uniqueness across `ordCells_M`:
    have hord_edge_uniq : ∀ i₁ i₂ : Fin ordCells_M.length, ∀ j,
        j ∈ ordCells_M[i₁].edges → j ∈ ordCells_M[i₂].edges → i₁ = i₂ := by
      intro i₁ i₂ j hj₁ hj₂
      have hlen_m : ordCells_M.length = keptCapCells.length := List.length_map mkOrdM
      have hi₁ : i₁.1 < keptCapCells.length := hlen_m ▸ i₁.2
      have hi₂ : i₂.1 < keptCapCells.length := hlen_m ▸ i₂.2
      rw [Fin.getElem_fin, List.getElem_map] at hj₁ hj₂
      obtain ⟨e₁, he₁_f, he₁_eq⟩ := List.mem_map.mp hj₁
      obtain ⟨e₂, he₂_f, he₂_eq⟩ := List.mem_map.mp hj₂
      obtain ⟨he₁_c, hk₁⟩ := List.mem_filter.mp he₁_f
      obtain ⟨he₂_c, hk₂⟩ := List.mem_filter.mp he₂_f
      simp only [decide_eq_true_eq] at hk₁ hk₂
      have hc₁_mem := ((hkept_mem _).mp (List.getElem_mem hi₁)).1
      have hc₂_mem := ((hkept_mem _).mp (List.getElem_mem hi₂)).1
      have he₁_lt := (ctx.hR_rend.2.2.2.2.2.2.2.1 _ hc₁_mem e₁ he₁_c).1
      have he₂_lt := (ctx.hR_rend.2.2.2.2.2.2.2.1 _ hc₂_mem e₂ he₂_c).1
      obtain ⟨_, _, htoG₁, _⟩ := heM_of_spec e₁ he₁_lt hk₁
      obtain ⟨_, _, htoG₂, _⟩ := heM_of_spec e₂ he₂_lt hk₂
      have he_eq : e₁ = e₂ := ctx.capEdge_orig_inj he₁_lt he₂_lt hk₁ hk₂
        (htoG₁.symm.trans ((congrArg (toGEdgeIdx ctx.I) (he₁_eq.trans he₂_eq.symm)).trans htoG₂))
      subst he_eq
      obtain ⟨idx₁, hidx₁⟩ := hkept_orig_idx ⟨i₁.1, hi₁⟩
      obtain ⟨idx₂, hidx₂⟩ := hkept_orig_idx ⟨i₂.1, hi₂⟩
      obtain ⟨_, _, huniq_R⟩ := ctx.hR_rend.2.2.2.2.2.2.2.2.1 e₁ he₁_lt
      have hidx_eq : idx₁ = idx₂ :=
        (huniq_R idx₁ (hidx₁.symm ▸ he₁_c)).trans (huniq_R idx₂ (hidx₂.symm ▸ he₂_c)).symm
      by_contra hne
      have hne' : (⟨i₁.1, hi₁⟩ : Fin keptCapCells.length) ≠ ⟨i₂.1, hi₂⟩ := fun h =>
        hne (Fin.ext (by simpa using congrArg Fin.val h))
      obtain ⟨hf₁, hf₂, hnsf⟩ := hkept_cap_idx ⟨i₁.1, hi₁⟩ ⟨i₂.1, hi₂⟩ hne'
      have hsame_c : keptCapCells[i₁.1]'hi₁ = keptCapCells[i₂.1]'hi₂ := hidx₁.symm.trans (hidx_eq ▸ hidx₂)
      have hfeq : (⟨(keptCapCells[i₁.1]'hi₁).face, hf₁⟩ : Fin ctx.A.F) = ⟨(keptCapCells[i₂.1]'hi₂).face, hf₂⟩ :=
        Fin.ext (congrArg Cell.face hsame_c)
      exact hnsf (hfeq ▸ ctx.A.sameFace_refl _)
    refine ⟨hMoutI_v, hMoutI_χ, hMoutI_lt,
      ⟨(e_o ⟨ctx.f_out, Or.inl (.refl _)⟩).2, houter_app⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Cell properties
      intro c hc
      dsimp only [R_new] at hc
      rcases List.mem_append.mp hc with hord | hcen
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hord
        obtain ⟨h1, h2, h3, ⟨h4a, h4b, _, _⟩, _⟩ := hord_clean c₀ hc₀
        exact ⟨h1, h2, h3, h4a, h4b⟩
      · rw [List.mem_singleton] at hcen; subst hcen
        refine ⟨hD_I_nodup, fun u hu => List.mem_append_left _ hu, fun u hu => ?_, f_D_o.2, hfD_app⟩
        rcases List.mem_append.mp hu with h1 | h2
        · exact ctx.M_cyl.hRM_rend.2.2.1 u ((ctx.M_cyl.hRM_nodes u).mpr (hD_I_sub u h1))
        · exact List.mem_range.mp (List.mem_filter.mp h2).1
    · -- Cell faces ≠ outer face
      intro c hc hcf ho
      dsimp only [R_new] at hc
      rcases List.mem_append.mp hc with hord | hcen
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hord
        obtain ⟨_, _, _, ⟨_, _, hne, _⟩, _⟩ := hord_clean c₀ hc₀
        exact hne
      · rw [List.mem_singleton] at hcen; subst hcen
        exact hfo_ne_D
    · -- Pairwise distinct cell faces
      intro i j hij hi hj
      by_cases hi_o : i.1 < ordCells_M.length <;> by_cases hj_o : j.1 < ordCells_M.length
      · have hlen_m : ordCells_M.length = keptCapCells.length := List.length_map mkOrdM
        have hi' : i.1 < keptCapCells.length := hlen_m ▸ hi_o
        have hj' : j.1 < keptCapCells.length := hlen_m ▸ hj_o
        have hgi : R_new.cells[i] = mkOrdM (keptCapCells[i.1]'hi') := by
          rw [Fin.getElem_fin, hget_ord i.1 hi_o]; exact List.getElem_map mkOrdM
        have hgj : R_new.cells[j] = mkOrdM (keptCapCells[j.1]'hj') := by
          rw [Fin.getElem_fin, hget_ord j.1 hj_o]; exact List.getElem_map mkOrdM
        obtain ⟨_, hfi, hsi, _⟩ := (hkept_mem _).mp (List.getElem_mem hi')
        obtain ⟨_, hfj, hsj, _⟩ := (hkept_mem _).mp (List.getElem_mem hj')
        have hfi_eq : R_new.cells[i].face = (e_o ⟨⟨(keptCapCells[i.1]'hi').face, hfi⟩, Or.inl hsi⟩).1 := by
          rw [hgi]; dsimp only [mkOrdM]; rw [dite_eq_left hfi, dite_eq_left hsi]
        have hfj_eq : R_new.cells[j].face = (e_o ⟨⟨(keptCapCells[j.1]'hj').face, hfj⟩, Or.inl hsj⟩).1 := by
          rw [hgj]; dsimp only [mkOrdM]; rw [dite_eq_left hfj, dite_eq_left hsj]
        obtain ⟨_, _, _, _, hsf_i, _⟩ := hface_o ⟨(keptCapCells[i.1]'hi').face, hfi⟩ hsi
        have hfin_i : (⟨R_new.cells[i].face, hi⟩ : Fin M_out.F) = e_o ⟨⟨(keptCapCells[i.1]'hi').face, hfi⟩, Or.inl hsi⟩ :=
          Fin.ext hfi_eq
        have hfin_j : (⟨R_new.cells[j].face, hj⟩ : Fin M_out.F) = e_o ⟨⟨(keptCapCells[j.1]'hj').face, hfj⟩, Or.inl hsj⟩ :=
          Fin.ext hfj_eq
        change ¬ M_out.SameFace ⟨R_new.cells[i].face, hi⟩ ⟨R_new.cells[j].face, hj⟩
        rw [hfin_i, hfin_j, hsf_i]
        exact (hkept_cap_idx ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))).2.2
      · have hj_c : j.1 = ordCells_M.length := by have := j.2; wr_omega
        have hlen_m : ordCells_M.length = keptCapCells.length := List.length_map mkOrdM
        have hi' : i.1 < keptCapCells.length := hlen_m ▸ hi_o
        have hgi : R_new.cells[i] = mkOrdM (keptCapCells[i.1]'hi') := by
          rw [Fin.getElem_fin, hget_ord i.1 hi_o]; exact List.getElem_map mkOrdM
        have hgj : R_new.cells[j] = c_new_M := by rw [Fin.getElem_fin]; simpa [hj_c] using hget_cen
        obtain ⟨_, _, _, ⟨_, _, _, hneD⟩, _⟩ := hord_clean _ (List.getElem_mem hi')
        intro hsf; apply hneD
        have hfin_j : (⟨R_new.cells[j].face, hj⟩ : Fin M_out_I.F) = f_D_o :=
          Fin.ext (congrArg Cell.face hgj)
        have hfin_i : (⟨R_new.cells[i].face, hi⟩ : Fin M_out_I.F) =
            ⟨(mkOrdM (keptCapCells[i.1]'hi')).face, (congrArg Cell.face hgi) ▸ hi⟩ :=
          Fin.ext (congrArg Cell.face hgi)
        rw [hfin_j, hfin_i] at hsf; exact hsf.symm
      · have hi_c : i.1 = ordCells_M.length := by have := i.2; wr_omega
        have hlen_m : ordCells_M.length = keptCapCells.length := List.length_map mkOrdM
        have hj' : j.1 < keptCapCells.length := hlen_m ▸ hj_o
        have hgj : R_new.cells[j] = mkOrdM (keptCapCells[j.1]'hj') := by
          rw [Fin.getElem_fin, hget_ord j.1 hj_o]; exact List.getElem_map mkOrdM
        have hgi : R_new.cells[i] = c_new_M := by rw [Fin.getElem_fin]; simpa [hi_c] using hget_cen
        obtain ⟨_, _, _, ⟨_, _, _, hneD⟩, _⟩ := hord_clean _ (List.getElem_mem hj')
        intro hsf; apply hneD
        have hfin_i : (⟨R_new.cells[i].face, hi⟩ : Fin M_out_I.F) = f_D_o :=
          Fin.ext (congrArg Cell.face hgi)
        have hfin_j : (⟨R_new.cells[j].face, hj⟩ : Fin M_out_I.F) =
            ⟨(mkOrdM (keptCapCells[j.1]'hj')).face, (congrArg Cell.face hgj) ▸ hj⟩ :=
          Fin.ext (congrArg Cell.face hgj)
        rw [hfin_i, hfin_j] at hsf; exact hsf
      · have hi_c : i.1 = ordCells_M.length := by have := i.2; wr_omega
        have hj_c : j.1 = ordCells_M.length := by have := j.2; wr_omega
        exact (hij (Fin.ext (hi_c.trans hj_c.symm))).elim
    · -- Edge endpoints in cells
      intro c hc j hj
      dsimp only [R_new] at hc
      rcases List.mem_append.mp hc with hord | hcen
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hord
        exact (hord_clean c₀ hc₀).2.2.2.2.2.2.2.2.2.1 j hj
      · rw [List.mem_singleton] at hcen; subst hcen
        simp only [c_new_M, List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
        exact ⟨hj.1, hc_new_end_one j hj.1 hj.2 _ (Or.inl rfl), hc_new_end_one j hj.1 hj.2 _ (Or.inr rfl)⟩
    · -- Unique edge ownership
      intro j hjm
      by_cases hex : ∃ c ∈ ordCells_M, j ∈ c.edges
      · obtain ⟨c, hc, hjc⟩ := hex
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
        refine ⟨⟨k, by wr_omega⟩, by rw [Fin.getElem_fin, hget_ord k hk]; exact hjc, ?_⟩
        intro i' hi'
        by_cases hi'_o : i'.1 < ordCells_M.length
        · rw [Fin.getElem_fin, hget_ord i'.1 hi'_o] at hi'
          have hEq := hord_edge_uniq ⟨i'.1, hi'_o⟩ ⟨k, hk⟩ j hi' hjc
          exact Fin.ext (by simpa using congrArg Fin.val hEq)
        · have hi'_c : i'.1 = ordCells_M.length := by have := i'.2; wr_omega
          rw [Fin.getElem_fin] at hi'
          have hcen : R_new.cells[i'.1]'i'.2 = c_new_M := by simpa [hi'_c] using hget_cen
          rw [hcen] at hi'
          simp only [c_new_M, List.mem_filter, List.mem_range, decide_eq_true_eq] at hi'
          exact (hi'.2 (ordCells_M[k]'hk) (List.getElem_mem hk) hjc).elim
      · push Not at hex
        refine ⟨⟨ordCells_M.length, by wr_omega⟩, ?_, ?_⟩
        · rw [Fin.getElem_fin, hget_cen]
          simp only [c_new_M, List.mem_filter, List.mem_range, decide_eq_true_eq]
          exact ⟨hjm, hex⟩
        · intro i' hi'
          by_cases hi'_o : i'.1 < ordCells_M.length
          · rw [Fin.getElem_fin, hget_ord i'.1 hi'_o] at hi'
            exact (hex _ (List.getElem_mem hi'_o) hi').elim
          · have h1 : i'.1 < ordCells_M.length + 1 := hcells_len ▸ i'.2
            exact Fin.ext (by dsimp only; wr_omega)
    · -- Vertex coverage
      intro u hu
      by_cases huN : M_out_I.IsNode u
      · exact Or.inl huN
      · by_cases huO : ∃ c ∈ ordCells_M, u ∈ c.verts
        · obtain ⟨c, hc, huc⟩ := huO
          exact Or.inr ⟨c, List.mem_append_left _ hc, huc⟩
        · push Not at huO
          right; refine ⟨c_new_M, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
          apply List.mem_append_right
          simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
          exact ⟨hu, huN, huO⟩
    · -- Node in cell is a terminal
      intro c hc u hu huN
      dsimp only [R_new] at hc
      rcases List.mem_append.mp hc with hord | hcen
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hord
        exact (hord_clean c₀ hc₀).2.2.2.2.2.2.2.2.2.2 u hu huN
      · rw [List.mem_singleton] at hcen; subst hcen
        rcases List.mem_append.mp hu with h1 | h2
        · exact h1
        · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at h2
          exact (h2.2.1 huN).elim
    · -- Distinct cells only meet at nodes
      intro i j hij u hui huj
      by_cases hi_o : i.1 < ordCells_M.length <;> by_cases hj_o : j.1 < ordCells_M.length
      · have hlen_m : ordCells_M.length = keptCapCells.length := List.length_map mkOrdM
        have hi' : i.1 < keptCapCells.length := hlen_m ▸ hi_o
        have hj' : j.1 < keptCapCells.length := hlen_m ▸ hj_o
        rw [Fin.getElem_fin, hget_ord i.1 hi_o, List.getElem_map] at hui
        rw [Fin.getElem_fin, hget_ord j.1 hj_o, List.getElem_map] at huj
        obtain ⟨vi, hvi, hvi_eq⟩ := List.mem_map.mp hui
        obtain ⟨vj, hvj, hvj_eq⟩ := List.mem_map.mp huj
        obtain ⟨hci_mem, hfi, hsi, hposi⟩ := (hkept_mem _).mp (List.getElem_mem hi')
        obtain ⟨hcj_mem, hfj, hsj, hposj⟩ := (hkept_mem _).mp (List.getElem_mem hj')
        have hvi_act := ((ctx.sideOut_cell_clean hci_mem hfi hsi hposi).2.2.2.1 vi hvi).1
        have hvj_act := ((ctx.sideOut_cell_clean hcj_mem hfj hsj hposj).2.2.2.1 vj hvj).1
        have hv_eq : vi = vj := by
          rw [← ctx.D.psiToAlgo_psiFromAlgo ctx.hD hvi_act, ← ctx.D.psiToAlgo_psiFromAlgo ctx.hD hvj_act,
            hvi_eq.trans hvj_eq.symm]
        subst hv_eq
        obtain ⟨idx₁, hidx₁⟩ := hkept_orig_idx ⟨i.1, hi'⟩
        obtain ⟨idx₂, hidx₂⟩ := hkept_orig_idx ⟨j.1, hj'⟩
        have hidx_ne : idx₁ ≠ idx₂ := fun hEq => by
          obtain ⟨hf1, hf2, hnsf⟩ := hkept_cap_idx ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
          have hsame : keptCapCells[i.1]'hi' = keptCapCells[j.1]'hj' := hidx₁.symm.trans (hEq ▸ hidx₂)
          have hfeq : (⟨(keptCapCells[i.1]'hi').face, hf1⟩ : Fin ctx.A.F) = ⟨(keptCapCells[j.1]'hj').face, hf2⟩ :=
            Fin.ext (congrArg Cell.face hsame)
          exact hnsf (hfeq ▸ ctx.A.sameFace_refl _)
        have hvN := ctx.hR_rend.2.2.2.2.2.2.2.2.2.2.2 idx₁ idx₂ hidx_ne vi (hidx₁.symm ▸ hvi) (hidx₂.symm ▸ hvj)
        have hvp : vi ∈ (keptCapCells[i.1]'hi').ports :=
          ctx.hR_rend.2.2.2.2.2.2.2.2.2.2.1 _ hci_mem vi hvi hvN
        obtain ⟨_, happ_i⟩ := (ctx.hR_rend.2.2.2.2.1 _ hci_mem).2.2.2
        obtain ⟨r_i, hsf_i, pos_i, _, _, hlab_i⟩ := happ_i
        obtain ⟨ip, hip, hget_ip⟩ := List.mem_iff_getElem.mp hvp
        let w_i := ctx.A.faceStep^[pos_i ⟨ip, hip⟩] r_i
        have hw_s : ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out w_i := by
          dsimp only [Map.SameFaceSide] at hsi ⊢
          have hsf_iw : ctx.A.toMap.SameFace ⟨_, hfi⟩ w_i := hsf_i.trans (ctx.A.sameFace_faceStep_iterate r_i _)
          exact Relation.EqvGen.trans _ ⟨_, hfi⟩ _ hsi
            (@Relation.EqvGen.mono _ _ (ctx.A.toMap.faceStepOff (ctx.A.toMap.OnCycle ctx.C_D))
              (fun _ _ h => Or.inl h) _ _ (Map.sameFace_iff_eqvGen.mp hsf_iw))
        refine ⟨e_o ⟨w_i, Or.inl hw_s⟩, ?_⟩
        dsimp only [R_new, M_out_I, NodeMap.relabel]
        rw [he_o_lab, hlab_i ⟨ip, hip⟩, Fin.getElem_fin, hget_ip, Option.map_some, hvi_eq]
      · have hj_c : j.1 = ordCells_M.length := by have := j.2; wr_omega
        rw [Fin.getElem_fin, hget_ord i.1 hi_o] at hui
        rw [Fin.getElem_fin] at huj
        have hcen : R_new.cells[j.1]'j.2 = c_new_M := by simpa [hj_c] using hget_cen
        rw [hcen] at huj
        rcases List.mem_append.mp huj with huD | huF
        · obtain ⟨v, hvD, rfl⟩ := List.mem_map.mp huD
          obtain ⟨z, hz, hs⟩ := hD_algo_sideOut v hvD
          refine ⟨e_o ⟨z, Or.inl hs⟩, ?_⟩
          dsimp only [R_new, M_out_I, NodeMap.relabel]; rw [he_o_lab, hz]; rfl
        · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at huF
          exact (huF.2.2 _ (List.getElem_mem hi_o) hui).elim
      · have hi_c : i.1 = ordCells_M.length := by have := i.2; wr_omega
        rw [Fin.getElem_fin, hget_ord j.1 hj_o] at huj
        rw [Fin.getElem_fin] at hui
        have hcen : R_new.cells[i.1]'i.2 = c_new_M := by simpa [hi_c] using hget_cen
        rw [hcen] at hui
        rcases List.mem_append.mp hui with huD | huF
        · obtain ⟨v, hvD, rfl⟩ := List.mem_map.mp huD
          obtain ⟨z, hz, hs⟩ := hD_algo_sideOut v hvD
          refine ⟨e_o ⟨z, Or.inl hs⟩, ?_⟩
          dsimp only [R_new, M_out_I, NodeMap.relabel]; rw [he_o_lab, hz]; rfl
        · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at huF
          exact (huF.2.2 _ (List.getElem_mem hj_o) huj).elim
      · have hi_c : i.1 = ordCells_M.length := by have := i.2; wr_omega
        have hj_c : j.1 = ordCells_M.length := by have := j.2; wr_omega
        exact (hij (Fin.ext (hi_c.trans hj_c.symm))).elim
  have hR_new_cyl : R_new.IsCylindrical := by
    refine ⟨by change ordCells_M.length < R_new.cells.length; wr_omega, fun i hi => ?_⟩
    have hi_o : i.1 < ordCells_M.length := by have h2 := i.2; change i.1 ≠ ordCells_M.length at hi; wr_omega
    have hlen_m : ordCells_M.length = keptCapCells.length := List.length_map mkOrdM
    rw [Fin.getElem_fin, hget_ord i.1 hi_o, List.getElem_map]
    exact (hord_clean _ (List.getElem_mem (hlen_m ▸ hi_o))).2.2.2.2.1
  -- Immediate payoff: `4 ≤ D_algo.length`!
  have hD4 : 4 ≤ ctx.D_algo.length := by
    by_contra hlt
    have hle3 : D_I.length ≤ 3 := by simp [D_I]; wr_omega
    have hord : (Society.mk ctx.I.M_graph ctx.I.Ω).HasOrdinaryRendition := by
      refine ⟨R_new, hR_new_rend, fun c hc => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      by_cases hkc : k = R_new.center
      · have : R_new.cells[k]'hk = c_new_M := by simpa [show k = ordCells_M.length from hkc] using hget_cen
        rw [this]; exact hle3
      · exact hR_new_cyl.2 ⟨k, hk⟩ hkc
    exact (lemma_8_3_iff ctx.I.S_M_isValid).mp hord ctx.I.M_graph_hasProperCross
  exact ⟨hR_new_rend, hR_new_cyl, hD4⟩

private theorem RNewCore.final_facts {ctx : Phase4Ctx} (S : RNewCore ctx)
    (iso : Map.Iso (LiftInputData.M_out_G ctx.D ctx.R_cap ctx.C_D ctx.isSideOut).toMap S.M_out.toMap)
    (hks_iso : ∀ (z : Fin ctx.A.F) (hz : ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out z ∨
      ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out (ctx.A.t2 z)),
      ∃ h : (LiftInputData.keptOutFlags ctx.A.toMap ctx.isSideOut).idxOf z <
        (LiftInputData.M_out_G ctx.D ctx.R_cap ctx.C_D ctx.isSideOut).F,
        iso.equiv ⟨(LiftInputData.keptOutFlags ctx.A.toMap ctx.isSideOut).idxOf z, h⟩ = S.e_o ⟨z, hz⟩) :
    let hR_new_cyl := S.isRendition_and_cyl.2.1
    let hord_len : S.R_new.center = (LiftInputData.ordCells_G ctx.D ctx.R_cap ctx.isSideOut).length := by
      change S.ordCells_M.length = _; rw [S.basic_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; simp [RNewCore.ordCells_M]
    (∀ idx : Fin S.R_new.cells.length, idx.1 ≠ S.R_new.center →
      (∀ v ∈ S.R_new.cells[idx].verts, ∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i → v ∉ remVerts ctx.I i) ∧
      (∀ j ∈ S.R_new.cells[idx].edges, ∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i → ¬ isRemEdgeM ctx.I i j) ∧
      (∀ j ∈ S.R_new.cells[idx].edges, j ∉ ctx.I.cE_M) ∧
      (∀ v ∈ S.R_new.cells[idx].verts, ¬ isDummyM ctx.I v)) ∧
    (∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i →
      ∀ j < ctx.I.M_graph.m, isRemEdgeM ctx.I i j → j ∈ (S.R_new.cells[S.R_new.center]'hR_new_cyl.1).edges) ∧
    (∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i →
      ∀ u, u ∈ remVerts ctx.I i → u ∈ (S.R_new.cells[S.R_new.center]'hR_new_cyl.1).verts) ∧
    (∀ u, isDummyM ctx.I u →
      u ∉ S.D_I ∧ u ∉ S.V_out ∧
      ∀ j ∈ (S.R_new.cells[S.R_new.center]'hR_new_cyl.1).edges,
        ∀ h : j < ctx.I.M_graph.m, (ctx.I.M_graph.edge ⟨j, h⟩).1 ≠ u ∧ (ctx.I.M_graph.edge ⟨j, h⟩).2 ≠ u) ∧
    (∀ k (hk : k < S.R_new.center),
      let cM := S.R_new.cells[k]'(by have := S.cells_len; change k < S.ordCells_M.length at hk; wr_omega)
      let cG := (LiftInputData.ordCells_G ctx.D ctx.R_cap ctx.isSideOut)[k]'(by wr_omega)
      cG.ports = cM.ports.map (toG ctx.I) ∧
      cG.verts = cM.verts.map (toG ctx.I) ∧
      cG.edges = cM.edges.map (toGEdgeIdx ctx.I) ∧
      (∃ h : cG.face < (LiftInputData.M_out_G ctx.D ctx.R_cap ctx.C_D ctx.isSideOut).F,
        (iso.equiv ⟨cG.face, h⟩).1 = cM.face)) ∧
    (∀ e ∈ (LiftInputData.c_new_G ctx.D ctx.R_cap ctx.C_D ctx.D_algo ctx.isSideOut).edges,
      (∃ eM : Fin ctx.I.M_graph.m,
        eM.1 ∈ (S.R_new.cells[S.R_new.center]'hR_new_cyl.1).edges ∧
        (∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i → ¬ isRemEdgeM ctx.I i eM.1) ∧
        toGEdgeIdx ctx.I eM.1 = e) ∨
      (∃ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i ∧ ∃ f : Fin (ctx.I.P_G i).graph.m,
        (ctx.I.A_G.pieceEdge i f).1 = e)) ∧
    (∀ eM : Fin ctx.I.M_graph.m,
      eM.1 ∈ (S.R_new.cells[S.R_new.center]'hR_new_cyl.1).edges →
      eM.1 ∉ ctx.I.cE_M →
      (∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i → ¬ isRemEdgeM ctx.I i eM.1) →
      ∃ e : Fin ctx.D.G_cap_algo.m,
        (ctx.D.capKind.getD e.1 0 = 0 ∨ ctx.D.capKind.getD e.1 0 = 2) ∧
        ctx.D.capOrig.getD e.1 0 = toGEdgeIdx ctx.I eM.1 ∧
        ctx.D.G_cap_algo.edge e =
          (ctx.D.psiToAlgo ctx.hD (ctx.I.M_graph.edge eM).1,
           ctx.D.psiToAlgo ctx.hD (ctx.I.M_graph.edge eM).2) ∧
        ∃ c ∈ ctx.R_cap.cells, e.1 ∈ c.edges ∧
          ∀ hcf : c.face < ctx.A.F, ¬ (ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out ⟨c.face, hcf⟩ ∧ 0 < c.ports.length)) := by
  obtain ⟨hMout_node_sideOut, hMout_node_B, _, hV_out_sub, hMoutI_nodes, _, _, _, hD_I_sub, _,
    heM_of_spec, hkept_mem, _, _, hordG_eq⟩ := S.basic_facts
  have hord_clean := S.ord_clean
  obtain ⟨hR_new_rend, hR_new_cyl, _⟩ := S.isRendition_and_cyl
  have hcells_len_S := S.cells_len
  have hget_ord_S := S.get_ord
  have hget_cen_S := S.get_cen
  rcases S with ⟨M_out, e_o, f_D_o, hMov, hMoχ, he_o_lab, hfl_fD, hiter_fD, hface_o⟩
  let S0 : RNewCore ctx := ⟨M_out, e_o, f_D_o, hMov, hMoχ, he_o_lab, hfl_fD, hiter_fD, hface_o⟩
  let M_out_I := S0.M_out_I; let V_out := S0.V_out; let D_I := S0.D_I
  let eM_of := S0.eM_of; let keptCapCells := S0.keptCapCells
  let mkOrdM := S0.mkOrdM; let mkOrdG := S0.mkOrdG
  let ordCells_M := S0.ordCells_M; let c_new_M := S0.c_new_M; let R_new := S0.R_new
  have hcells_len : R_new.cells.length = ordCells_M.length + 1 := hcells_len_S
  have hget_ord : ∀ (k : ℕ) (hk : k < ordCells_M.length),
      R_new.cells[k]'(by wr_omega) = ordCells_M[k]'hk := hget_ord_S
  have hget_cen : R_new.cells[ordCells_M.length]'(by wr_omega) = c_new_M := hget_cen_S
  -- Remaining `RNewData` fields:
  have hR_new_ord_clean : ∀ idx : Fin R_new.cells.length, idx.1 ≠ R_new.center →
      (∀ v ∈ R_new.cells[idx].verts, ∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i → v ∉ remVerts ctx.I i) ∧
      (∀ j ∈ R_new.cells[idx].edges, ∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i → ¬ isRemEdgeM ctx.I i j) ∧
      (∀ j ∈ R_new.cells[idx].edges, j ∉ ctx.I.cE_M) ∧
      (∀ v ∈ R_new.cells[idx].verts, ¬ isDummyM ctx.I v) := by
    intro idx hne
    have hi_o : idx.1 < ordCells_M.length := by have h2 := idx.2; change idx.1 ≠ ordCells_M.length at hne; wr_omega
    have hlen_m : ordCells_M.length = keptCapCells.length := List.length_map mkOrdM
    rw [Fin.getElem_fin, hget_ord idx.1 hi_o, List.getElem_map]
    obtain ⟨_, _, _, _, _, h1, h2, h3, h4, _, _⟩ := hord_clean _ (List.getElem_mem (hlen_m ▸ hi_o))
    exact ⟨h1, h2, h3, h4⟩
  have hrem_edges_in_vortex : ∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i →
      ∀ j < ctx.I.M_graph.m, isRemEdgeM ctx.I i j → j ∈ (R_new.cells[R_new.center]'hR_new_cyl.1).edges := by
    intro i hrem j hjm hje
    obtain ⟨idx, hj_idx, _⟩ := hR_new_rend.2.2.2.2.2.2.2.2.1 j hjm
    by_cases hcen : idx.1 = R_new.center
    · simpa [Fin.getElem_fin, hcen] using hj_idx
    · exact ((hR_new_ord_clean idx hcen).2.1 j hj_idx i hrem hje).elim
  have hrem_verts_in_vortex : ∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i →
      ∀ u, u ∈ remVerts ctx.I i → u ∈ (R_new.cells[R_new.center]'hR_new_cyl.1).verts := by
    intro i hrem u hru
    obtain ⟨x, hxlt, rfl⟩ := hru
    have hu_lt : ctx.I.A_J.emb i x < ctx.I.M_graph.n :=
      (assemble_assembly ctx.I.C_M_graph_isValid ctx.I.portsExt ctx.I.PGext ctx.I.portsExt_subset_M).ctx_lt
        (ctx.I.A_J.emb i x) (Finset.mem_range.mpr (by dsimp only [LiftInput.C_M_graph]; have := ctx.I.A_J.emb_lt i x hxlt; wr_omega))
    by_cases huO : ctx.I.A_J.emb i x ∈ V_out
    · -- `u` is a node of `M_out_I` AND `u ∈ remVerts I i`!
      obtain ⟨c₀, hc₀C, q, _⟩ := marks_connected_to_C ctx.I ctx.M_cyl (hV_out_sub huO)
        (Or.inr (Or.inl ⟨i, hrem, x, hxlt, rfl⟩))
      -- Every mark `m ∈ V_ext` has a non-`f_out` flag in `R_cap.map`!
      -- (If `q = nil`, `m ∈ C`, so `m` has a `C'`-spoke cell; if `q = cons y _`, `(m, y)` is in `M_cyl.E_ext`,
      --  which is a non-`f_out` edge of `R_cap.map` via `edge_of_torso_in_Rcap`!)
      -- Hence by `hACV.hmark_in`, that non-`f_out` flag is on `Side_in`!
      -- Since `m` ALSO has a `SideOut` flag (from `huO`), `m` MUST be in `D_I` (by `not_on_CD_all_flags_sideOut`)!!
      have hv_eq : ctx.D.psiFromAlgo ctx.hD (ctx.I.A_J.emb i x) = ctx.I.A_J.emb i x :=
        ctx.D.psiFromAlgo_of_lt_baseG ctx.hD (by have := ctx.I.A_J.emb_lt i x hxlt; unfold LiftInputData.baseG; change _ < ctx.D.J.n at this; wr_omega)
      have hv_mark : ctx.D.isMarkAlgo ctx.R_cap (ctx.I.A_J.emb i x) = true := by
        simp only [LiftInputData.isMarkAlgo, decide_eq_true_eq]
        exact Or.inr (Or.inl ((ctx.D.isRemVAlgo_eq_true_iff ctx.hD _).mpr ⟨i, hrem, x, hxlt, rfl⟩))
      have hv_has_in : ∃ z : Fin ctx.A.F, ctx.A.lab z = some (ctx.I.A_J.emb i x) ∧
          ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_in z := by
        have hlt_base : ctx.I.A_J.emb i x < ctx.D.baseG := by
          have h1 : ctx.I.A_J.emb i x < ctx.D.J.n := ctx.D.A_J.emb_lt i x hxlt
          unfold LiftInputData.baseG; wr_omega
        have hvB : ctx.I.A_J.emb i x ∈ ctx.B_cap := by
          have hBI : ctx.I.A_J.emb i x ∈ ctx.B_I := ctx.hM_cyl_B ▸ (Finset.mem_sdiff.mp (hV_out_sub huO)).1
          have := (ctx.hinv_BI _ hBI).1
          rwa [ctx.D.psiToAlgo_of_lt_baseG ctx.hD hlt_base] at this
        have hfrom_adj : ∀ {w0 : ℕ}, ctx.D.G_cap_algo.adj.Adj (ctx.I.A_J.emb i x) w0 →
            ∃ z : Fin ctx.A.F, ctx.A.lab z = some (ctx.I.A_J.emb i x) ∧
              ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_in z := by
          intro w0 hadj0
          obtain ⟨_, ed, hed, hjs⟩ := hadj0
          obtain ⟨e, he, hget⟩ := List.mem_iff_getElem.mp hed
          obtain ⟨c_idx, he_in, _⟩ := ctx.hR_rend.2.2.2.2.2.2.2.2.1 e he
          have hc_m := List.getElem_mem c_idx.2
          obtain ⟨_, hv1, hv2⟩ := ctx.hR_rend.2.2.2.2.2.2.2.1 _ hc_m e he_in
          have hv_in : ctx.I.A_J.emb i x ∈ ctx.R_cap.cells[c_idx].verts := by
            change (ctx.D.G_cap_algo.edges[e]'he).1 ∈ _ at hv1
            change (ctx.D.G_cap_algo.edges[e]'he).2 ∈ _ at hv2
            rw [hget] at hv1 hv2
            rcases hjs with ⟨h1, _⟩ | ⟨_, h2⟩
            · rw [← h1]; exact hv1
            · rw [← h2]; exact hv2
          have hvp := ctx.hR_rend.2.2.2.2.2.2.2.2.2.2.1 _ hc_m _ hv_in ((ctx.hDCS.1 _).mpr hvB)
          obtain ⟨hcf, r, hsf, pos, _, _, hlab⟩ := (ctx.hR_rend.2.2.2.2.1 _ hc_m).2.2.2
          obtain ⟨ip, hip, hget_ip⟩ := List.mem_iff_getElem.mp hvp
          let w := ctx.A.faceStep^[pos ⟨ip, hip⟩] r
          have hw_lab : ctx.A.lab w = some (ctx.I.A_J.emb i x) := (hlab ⟨ip, hip⟩).trans (congrArg some hget_ip)
          have hw_no : ∀ h : ctx.R_cap.outer < ctx.A.F, ¬ ctx.A.SameFace ⟨ctx.R_cap.outer, h⟩ w := fun h ho =>
            ctx.hR_rend.2.2.2.2.2.1 _ hc_m hcf h ((hsf.trans (ctx.A.sameFace_faceStep_iterate r _)).trans ho.symm)
          exact ⟨w, hw_lab, ctx.hACV.hmark_in _ hv_mark w hw_lab hw_no⟩
        cases q with
        | nil =>
          have hvC : ctx.I.A_J.emb i x ∈ ctx.D.C := by rw [ctx.D.C_eq ctx.hD]; exact hc₀C
          obtain ⟨r, hr, hvr⟩ := List.mem_iff_getElem.mp hvC
          have hadj_sp : ctx.D.G_cap_algo.adj.Adj (ctx.I.A_J.emb i x) (ctx.D.J.n + r) := by
            have hltJ : ctx.I.A_J.emb i x < ctx.D.J.n := ctx.D.A_J.emb_lt i x hxlt
            refine ⟨by wr_omega, (ctx.D.J.n + r, ctx.I.A_J.emb i x), ?_, Or.inr ⟨rfl, rfl⟩⟩
            change _ ∈ ctx.D.capEdgesTagged.map Prod.fst; rw [List.mem_map]
            refine ⟨((_, _), 3, 0), List.mem_append_right _ (List.mem_map.mpr ⟨_, ?_, rfl⟩), rfl⟩
            unfold LiftInputData.capAuxEdges; apply List.mem_append_left; apply List.mem_append_right
            rw [List.mem_map]; exact ⟨r, List.mem_range.mpr hr, by rw [List.getD_eq_getElem _ _ hr, hvr]⟩
          exact hfrom_adj hadj_sp
        | @cons _ y _ hmy _ =>
          have htor : (setTorso ctx.D.G_cap_algo ctx.B_cap).Adj (ctx.I.A_J.emb i x) (ctx.D.psiToAlgo ctx.hD y) := by
            have hyB : y ∈ ctx.B_I := ctx.hM_cyl_B ▸ (Finset.mem_sdiff.mp hmy.2.1).1
            have huB : ctx.I.A_J.emb i x ∈ ctx.B_I := ctx.hM_cyl_B ▸ (Finset.mem_sdiff.mp hmy.1).1
            have h1 := (ctx.htorso_iff (ctx.I.A_J.emb i x) huB y hyB).mpr (ctx.hM_cyl_B ▸ hmy.2.2)
            rwa [ctx.D.psiToAlgo_of_lt_baseG ctx.hD hlt_base] at h1
          rcases htor.2.2.2 with hdir | ⟨a, _, _, _, _, hau, _⟩
          · exact hfrom_adj hdir
          · exact hfrom_adj hau.symm
      have huD : ctx.I.A_J.emb i x ∈ D_I := by
        by_contra hnotD
        obtain ⟨z_in, hz_in_lab, hz_in_s⟩ := hv_has_in
        obtain ⟨x0, hx0⟩ := (hMoutI_nodes _).mpr huO
        dsimp only [M_out_I, NodeMap.relabel] at hx0
        cases hmx : M_out.lab x0 with
        | none => simp [hmx] at hx0
        | some v0 =>
          simp only [hmx, Option.map_some, Option.some.injEq] at hx0
          have hv0B := hMout_node_B v0 ⟨x0, hmx⟩
          have hv0_eq : v0 = ctx.I.A_J.emb i x := by
            have hlt_b : ctx.I.A_J.emb i x < ctx.D.baseG := by
              have h1 : ctx.I.A_J.emb i x < ctx.D.J.n := ctx.D.A_J.emb_lt i x hxlt
              unfold LiftInputData.baseG; wr_omega
            rw [← ctx.hinv_B v0 hv0B, hx0, ctx.D.psiToAlgo_of_lt_baseG ctx.hD hlt_b]
          have hnotD_a : ctx.I.A_J.emb i x ∉ ctx.D_algo := fun h => hnotD (hv_eq ▸ List.mem_map.mpr ⟨_, h, rfl⟩)
          have hz_out := ctx.not_on_CD_all_flags_sideOut (hv0_eq ▸ hMout_node_sideOut v0 ⟨x0, hmx⟩) hnotD_a z_in hz_in_lab
          exact ctx.hCD_sep' (.trans _ z_in _ hz_in_s hz_out.symm)
      rw [show R_new.cells[R_new.center]'hR_new_cyl.1 = c_new_M from hget_cen]
      exact List.mem_append_left _ huD
    · rcases hR_new_rend.2.2.2.2.2.2.2.2.2.1 _ hu_lt with huN | ⟨c, hc, huc⟩
      · exact (huO ((hMoutI_nodes _).mp huN)).elim
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
        by_cases hkc : k = R_new.center
        · simpa [hkc] using huc
        · exact ((hR_new_ord_clean ⟨k, hk⟩ hkc).1 _ huc i hrem ⟨x, hxlt, rfl⟩).elim
  have hdummy_isolated_new : ∀ u, isDummyM ctx.I u →
      u ∉ D_I ∧ u ∉ V_out ∧
      ∀ j ∈ (R_new.cells[R_new.center]'hR_new_cyl.1).edges,
        ∀ h : j < ctx.I.M_graph.m, (ctx.I.M_graph.edge ⟨j, h⟩).1 ≠ u ∧ (ctx.I.M_graph.edge ⟨j, h⟩).2 ≠ u := by
    intro u huD
    have hu_not_Vext : u ∉ ctx.M_cyl.V_ext := fun h => by
      have ⟨h1, h2⟩ := ctx.M_cyl.hV_ext_non_dummy u h
      rcases huD with hC' | hpriv; exact h1 hC'; exact h2 hpriv
    refine ⟨fun hD => hu_not_Vext (hD_I_sub u hD), fun hO => hu_not_Vext (hV_out_sub hO), fun j _ hjm => ?_⟩
    obtain ⟨idx, hj_idx, _⟩ := ctx.M_cyl.hRM_rend.2.2.2.2.2.2.2.2.1 j hjm
    obtain ⟨_, hv1, hv2⟩ := ctx.M_cyl.hRM_rend.2.2.2.2.2.2.2.1 _ (List.getElem_mem idx.2) j hj_idx
    by_cases hcen : idx.1 = ctx.M_cyl.R_M.center
    · have hu_not_cH : u ∉ ctx.I.cH.verts := by
        intro hucH
        rcases huD with hC' | ⟨_, j0, x0, hx0, hxw, huR⟩
        · have hlt := (ctx.I.hRJ_rend.2.2.2.2.1 ctx.I.cH ctx.I.cH_mem).2.2.1 u hucH
          dsimp only at hlt
          dsimp only [LiftInput.C'] at hC'
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hC'; wr_omega
        · have hext := (ctx.I.mem_extList_iff ctx.I.extList[j0]).mp (List.getElem_mem j0.2)
          exact huR (ctx.I.A_J.ports_subset _ (hxw ▸ (hext.2 x0 hx0 (hxw.symm ▸ hucH)).1))
      have hceq : ctx.M_cyl.R_M.cells[idx.1]'idx.2 = ctx.M_cyl.R_M.cells[ctx.M_cyl.R_M.center]'ctx.M_cyl.hRM_cyl.1 := by
        simp [hcen]
      rw [hceq, ctx.M_cyl.hRM_vortex.2.1] at hv1 hv2
      exact ⟨fun h => hu_not_cH (h ▸ hv1), fun h => hu_not_cH (h ▸ hv2)⟩
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · have he0 := (ctx.M_cyl.hRM_dummy_isolated idx hcen u (h ▸ hv1) huD).2; rw [he0] at hj_idx; exact List.not_mem_nil hj_idx
      · have he0 := (ctx.M_cyl.hRM_dummy_isolated idx hcen u (h ▸ hv2) huD).2; rw [he0] at hj_idx; exact List.not_mem_nil hj_idx
  -- `hord_match`: exact match between `ordCells_M` and `ordCells_G`:
  have hord_len : R_new.center = (LiftInputData.ordCells_G ctx.D ctx.R_cap ctx.isSideOut).length := by
    change ordCells_M.length = _; rw [hordG_eq]; simp [ordCells_M]
  have hord_match : ∀ k (hk : k < R_new.center),
      let cM := R_new.cells[k]'(by have := hcells_len; change k < ordCells_M.length at hk; wr_omega)
      let cG := (LiftInputData.ordCells_G ctx.D ctx.R_cap ctx.isSideOut)[k]'(by wr_omega)
      cG.ports = cM.ports.map (toG ctx.I) ∧
      cG.verts = cM.verts.map (toG ctx.I) ∧
      cG.edges = cM.edges.map (toGEdgeIdx ctx.I) ∧
      (∃ h : cG.face < (LiftInputData.M_out_G ctx.D ctx.R_cap ctx.C_D ctx.isSideOut).F,
        (iso.equiv ⟨cG.face, h⟩).1 = cM.face) := by
    intro k hk
    have hlen_m : ordCells_M.length = keptCapCells.length := List.length_map mkOrdM
    have hk_o : k < ordCells_M.length := hk
    have hk_k : k < keptCapCells.length := hlen_m ▸ hk_o
    let c := keptCapCells[k]'hk_k
    obtain ⟨hc_mem, hcf, hs, hpos⟩ := (hkept_mem c).mp (List.getElem_mem hk_k)
    obtain ⟨_, _, _, hverts_cl, _⟩ := ctx.sideOut_cell_clean hc_mem hcf hs hpos
    have hcM_eq : R_new.cells[k]'(by have := hcells_len; wr_omega) = mkOrdM c := by
      rw [hget_ord k hk_o]; exact List.getElem_map mkOrdM
    have hcG_eq : (LiftInputData.ordCells_G ctx.D ctx.R_cap ctx.isSideOut)[k]'(by wr_omega) = mkOrdG c := by
      simp only [hordG_eq, List.getElem_map]; rfl
    rw [hcM_eq, hcG_eq]
    have htoG_v : ∀ v ∈ c.verts, ctx.D.toG v = toG ctx.I (ctx.D.psiFromAlgo ctx.hD v) := fun v hv => by
      obtain ⟨ha, hr, hc', hnj⟩ := hverts_cl v hv
      exact (ctx.good_vert_spec ha hr hc' hnj).2.2.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [mkOrdG, mkOrdM]; rw [List.map_map]
      exact List.map_congr_left fun v hv => htoG_v v ((ctx.hR_rend.2.2.2.2.1 c hc_mem).2.1 v hv)
    · dsimp only [mkOrdG, mkOrdM]; rw [List.map_map]
      exact List.map_congr_left fun v hv => htoG_v v hv
    · dsimp only [mkOrdG, mkOrdM]; rw [List.map_map]
      refine List.map_congr_left fun e he => ?_
      obtain ⟨he_c, hk_e⟩ := List.mem_filter.mp he
      simp only [decide_eq_true_eq] at hk_e
      have he_lt := (ctx.hR_rend.2.2.2.2.2.2.2.1 c hc_mem e he_c).1
      exact (heM_of_spec e he_lt hk_e).2.2.1.symm
    · dsimp only [mkOrdG, mkOrdM]
      simp only [hcf, hs, ↓reduceDIte]
      obtain ⟨h_idx, h_iso⟩ := hks_iso ⟨c.face, hcf⟩ (Or.inl hs)
      exact ⟨h_idx, congrArg Fin.val h_iso⟩
  -- `hc_new_G_edges_sub`:
  have hc_new_G_edges_sub : ∀ e ∈ (LiftInputData.c_new_G ctx.D ctx.R_cap ctx.C_D ctx.D_algo ctx.isSideOut).edges,
      (∃ eM : Fin ctx.I.M_graph.m,
        eM.1 ∈ (R_new.cells[R_new.center]'hR_new_cyl.1).edges ∧
        (∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i → ¬ isRemEdgeM ctx.I i eM.1) ∧
        toGEdgeIdx ctx.I eM.1 = e) ∨
      (∃ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i ∧ ∃ f : Fin (ctx.I.P_G i).graph.m,
        (ctx.I.A_G.pieceEdge i f).1 = e) := by
    intro e he
    simp only [LiftInputData.c_new_G, List.mem_filter, List.mem_range, Bool.not_eq_true',
      LiftInputData.inOutEdge, decide_eq_false_iff_not, not_exists, not_and] at he
    obtain ⟨heG_lt, he_not_ordG⟩ := he
    by_cases hrem : ∃ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i ∧
        ∃ f : Fin (ctx.I.P_G i).graph.m, ctx.I.A_G.pieceEdge i f = ⟨e, heG_lt⟩
    · obtain ⟨i, hri, f, hf⟩ := hrem
      exact Or.inr ⟨i, hri, f, congrArg Fin.val hf⟩
    · left
      have hnot_rem : ∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i → ∀ f : Fin (ctx.I.P_G i).graph.m,
          ctx.I.A_G.pieceEdge i f ≠ ⟨e, heG_lt⟩ := fun i hri f hf => hrem ⟨i, hri, f, hf⟩
      obtain ⟨eM, heM_nr, heM_eq⟩ := toGEdgeIdx_surj ctx.I ⟨e, heG_lt⟩ hnot_rem
      refine ⟨eM, ?_, heM_nr, heM_eq⟩
      rw [show R_new.cells[R_new.center]'hR_new_cyl.1 = c_new_M from hget_cen]
      simp only [c_new_M, List.mem_filter, List.mem_range, decide_eq_true_eq]
      refine ⟨eM.2, fun cM hcM heM_in => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hcM
      obtain ⟨_, _, hedges_eq, _⟩ := hord_match k hk
      have hk_ord : k < (LiftInputData.ordCells_G ctx.D ctx.R_cap ctx.isSideOut).length := by
        rw [← hord_len]; exact hk
      have he_in_G : e ∈ ((LiftInputData.ordCells_G ctx.D ctx.R_cap ctx.isSideOut)[k]'hk_ord).edges := by
        rw [hedges_eq, List.mem_map]
        exact ⟨eM.1, by rw [hget_ord k hk]; exact heM_in, heM_eq⟩
      exact he_not_ordG _ (List.getElem_mem _) he_in_G
  -- `hc_new_M_not_ord`:
  have hc_new_M_not_ord : ∀ eM : Fin ctx.I.M_graph.m,
      eM.1 ∈ (R_new.cells[R_new.center]'hR_new_cyl.1).edges →
      eM.1 ∉ ctx.I.cE_M →
      (∀ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i → ¬ isRemEdgeM ctx.I i eM.1) →
      ∃ e : Fin ctx.D.G_cap_algo.m,
        (ctx.D.capKind.getD e.1 0 = 0 ∨ ctx.D.capKind.getD e.1 0 = 2) ∧
        ctx.D.capOrig.getD e.1 0 = toGEdgeIdx ctx.I eM.1 ∧
        ctx.D.G_cap_algo.edge e =
          (ctx.D.psiToAlgo ctx.hD (ctx.I.M_graph.edge eM).1,
           ctx.D.psiToAlgo ctx.hD (ctx.I.M_graph.edge eM).2) ∧
        ∃ c ∈ ctx.R_cap.cells, e.1 ∈ c.edges ∧
          ∀ hcf : c.face < ctx.A.F, ¬ (ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out ⟨c.face, hcf⟩ ∧ 0 < c.ports.length) := by
    intro eM heM_in hnot_cE hnot_rem
    obtain ⟨e, hk_e, horig_e, hed_e⟩ := ctx.exists_capEdge_of_M_edge hnot_cE hnot_rem
    obtain ⟨c_idx, he_in, _⟩ := ctx.hR_rend.2.2.2.2.2.2.2.2.1 e.1 e.2
    refine ⟨e, hk_e, horig_e, hed_e, ctx.R_cap.cells[c_idx], List.getElem_mem c_idx.2, he_in, fun hcf ⟨hs, hpos⟩ => ?_⟩
    have hc_kept : ctx.R_cap.cells[c_idx] ∈ keptCapCells :=
      (hkept_mem _).mpr ⟨List.getElem_mem c_idx.2, hcf, hs, hpos⟩
    obtain ⟨hlt', hnrem', htoG', _⟩ := heM_of_spec e.1 e.2 hk_e
    have heM_eq : (⟨eM_of e.1, hlt'⟩ : Fin ctx.I.M_graph.m) = eM :=
      toGEdgeIdx_injOn ctx.I hnrem' hnot_rem (htoG'.trans horig_e)
    have hin_ord : eM.1 ∈ (mkOrdM ctx.R_cap.cells[c_idx]).edges := by
      rw [← congrArg Fin.val heM_eq]
      exact List.mem_map.mpr ⟨e.1, List.mem_filter.mpr ⟨he_in, decide_eq_true hk_e⟩, rfl⟩
    rw [show R_new.cells[R_new.center]'hR_new_cyl.1 = c_new_M from hget_cen] at heM_in
    simp only [c_new_M, List.mem_filter, List.mem_range, decide_eq_true_eq] at heM_in
    exact heM_in.2 (mkOrdM ctx.R_cap.cells[c_idx]) (List.mem_map.mpr ⟨_, hc_kept, rfl⟩) hin_ord
  exact ⟨hR_new_ord_clean, hrem_edges_in_vortex, hrem_verts_in_vortex, hdummy_isolated_new,
    hord_match, hc_new_G_edges_sub, hc_new_M_not_ord⟩

end RNewSplit

private theorem build_R_new (ctx : Phase4Ctx) : Nonempty (RNewData ctx) := by
  obtain ⟨M_out, e_o, f_D_o, iso, hMov, hMoχ, hMG_χ, _, _, hks_iso, he_o_lab, hMG_lab,
    hfl_fD, hiter_fD, hface_o⟩ := ctx.peel_M_out_spec
  let S : RNewCore ctx := ⟨M_out, e_o, f_D_o, hMov, hMoχ, he_o_lab, hfl_fD, hiter_fD, hface_o⟩
  obtain ⟨_, _, _, hV_out_sub, hMoutI_nodes, _, _, hD_I_nodup, hD_I_sub, hD_I_no_rem_priv,
    _, _, _, _, hordG_eq⟩ := S.basic_facts
  obtain ⟨hR_new_rend, hR_new_cyl, hD4⟩ := S.isRendition_and_cyl
  obtain ⟨hR_new_ord_clean, hrem_edges_in_vortex, hrem_verts_in_vortex, hdummy_isolated_new,
    hord_match, hc_new_G_edges_sub, hc_new_M_not_ord⟩ := S.final_facts iso hks_iso
  have hord_len : S.R_new.center = (LiftInputData.ordCells_G ctx.D ctx.R_cap ctx.isSideOut).length := by
    change S.ordCells_M.length = _; rw [hordG_eq]; simp [RNewCore.ordCells_M]
  exact ⟨⟨M_out, e_o, f_D_o, iso, hMov, hMoχ, hMG_χ, he_o_lab, hMG_lab, hks_iso, hfl_fD, hiter_fD,
    hface_o, S.D_I, rfl, hD_I_nodup, hD_I_sub, hD_I_no_rem_priv, hD4, S.V_out, hV_out_sub,
    S.R_new, rfl, rfl, hR_new_rend, hR_new_cyl, by rw [show S.R_new.cells[S.R_new.center]'hR_new_cyl.1 = S.c_new_M from S.get_cen],
    hMoutI_nodes, by rw [show S.R_new.cells[S.R_new.center]'hR_new_cyl.1 = S.c_new_M from S.get_cen],
    hR_new_ord_clean, hrem_edges_in_vortex, hrem_verts_in_vortex, hdummy_isolated_new,
    hord_len, S.cells_len, hord_match, hc_new_G_edges_sub, hc_new_M_not_ord⟩⟩

/-- From `RNewData ctx`, `R_G_algo` is a valid cylindrical rendition of `(D.G, D.Ω)` whose vortex
cell `c_new_G` has valid society and terminals `RN.D_I.map (toG ctx.I)`. -/
private theorem R_G_algo_isRendition_and_cyl (ctx : Phase4Ctx) (RN : RNewData ctx) :
    let R_G := LiftInputData.R_G_algo ctx.D ctx.R_cap ctx.C_D ctx.D_algo ctx.isSideOut
    R_G.IsRendition ⟨ctx.D.G, ctx.D.Ω⟩ ∧ R_G.IsCylindrical ∧
    ((LiftInputData.c_new_G ctx.D ctx.R_cap ctx.C_D ctx.D_algo ctx.isSideOut).toSociety ctx.I.G).IsValid ∧
    (LiftInputData.c_new_G ctx.D ctx.R_cap ctx.C_D ctx.D_algo ctx.isSideOut).ports = RN.D_I.map (toG ctx.I) := by
  classical
  intro R_G
  let M_G := LiftInputData.M_out_G ctx.D ctx.R_cap ctx.C_D ctx.isSideOut
  let M_I := RN.M_out.relabel (ctx.D.psiFromAlgo ctx.hD)
  let ordG := LiftInputData.ordCells_G ctx.D ctx.R_cap ctx.isSideOut
  let cG := LiftInputData.c_new_G ctx.D ctx.R_cap ctx.C_D ctx.D_algo ctx.isSideOut
  have htoG_inj : ∀ {x y : ℕ}, nonRemNonDummy ctx.I x → nonRemNonDummy ctx.I y →
      toG ctx.I x = toG ctx.I y → x = y := by
    intro x y hx hy hxy
    rcases hx with hxR | ⟨hx1, hx2⟩ <;> rcases hy with hyR | ⟨hy1, hy2⟩
    · rw [toG_of_mem_R ctx.I hxR, toG_of_mem_R ctx.I hyR] at hxy; exact hxy
    · exfalso
      let hA := assemble_assembly ctx.I.C_M_graph_isValid ctx.I.portsExt ctx.I.PGext ctx.I.portsExt_subset_M
      rcases hA.vert_cover y hy2 with hctx | ⟨j, z, hz, rfl⟩
      · change y ∈ Finset.range ctx.I.C_M_graph.n at hctx; rw [Finset.mem_range] at hctx; wr_omega
      · dsimp only [hA, assemble_assembly] at hxy hy1 ⊢
        rw [toG_of_mem_R ctx.I hxR, toG_assembleEmb ctx.I j hz] at hxy
        obtain ⟨p, hp, rfl⟩ := (ctx.I.A_G.emb_mem_R _ z hz).mp (hxy ▸ hxR)
        have hp' : p ∈ ctx.I.portsExt j := hp
        change ctx.I.C_M_graph.n ≤ assembleEmb ctx.I.C_M_graph ctx.I.portsExt ctx.I.PGext j ((ctx.I.PGext j).portVert p) at hy1
        rw [assembleEmb_port j hp'] at hy1
        have := ctx.I.A_J.R_lt p (ctx.I.A_G.ports_subset _ hp)
        change ctx.I.J.n + ctx.I.C.length ≤ p at hy1; wr_omega
    · exfalso
      let hA := assemble_assembly ctx.I.C_M_graph_isValid ctx.I.portsExt ctx.I.PGext ctx.I.portsExt_subset_M
      rcases hA.vert_cover x hx2 with hctx | ⟨j, z, hz, rfl⟩
      · change x ∈ Finset.range ctx.I.C_M_graph.n at hctx; rw [Finset.mem_range] at hctx; wr_omega
      · dsimp only [hA, assemble_assembly] at hxy hx1 ⊢
        rw [toG_of_mem_R ctx.I hyR, toG_assembleEmb ctx.I j hz] at hxy
        obtain ⟨p, hp, rfl⟩ := (ctx.I.A_G.emb_mem_R _ z hz).mp (hxy.symm ▸ hyR)
        have hp' : p ∈ ctx.I.portsExt j := hp
        change ctx.I.C_M_graph.n ≤ assembleEmb ctx.I.C_M_graph ctx.I.portsExt ctx.I.PGext j ((ctx.I.PGext j).portVert p) at hx1
        rw [assembleEmb_port j hp'] at hx1
        have := ctx.I.A_J.R_lt p (ctx.I.A_G.ports_subset _ hp)
        change ctx.I.J.n + ctx.I.C.length ≤ p at hx1; wr_omega
    · let hA := assemble_assembly ctx.I.C_M_graph_isValid ctx.I.portsExt ctx.I.PGext ctx.I.portsExt_subset_M
      rcases hA.vert_cover x hx2 with hctx | ⟨j1, z1, hz1, rfl⟩
      · change x ∈ Finset.range ctx.I.C_M_graph.n at hctx; rw [Finset.mem_range] at hctx; wr_omega
      · rcases hA.vert_cover y hy2 with hctx | ⟨j2, z2, hz2, rfl⟩
        · change y ∈ Finset.range ctx.I.C_M_graph.n at hctx; rw [Finset.mem_range] at hctx; wr_omega
        · dsimp only [hA, assemble_assembly] at hxy hx1 hy1 ⊢
          rw [toG_assembleEmb ctx.I j1 hz1, toG_assembleEmb ctx.I j2 hz2] at hxy
          have hnotR1 : ctx.I.A_G.emb ctx.I.extList[j1] z1 ∉ ctx.I.R := fun hR => by
            obtain ⟨p, hp, rfl⟩ := (ctx.I.A_G.emb_mem_R _ z1 hz1).mp hR
            have hp' : p ∈ ctx.I.portsExt j1 := hp
            change ctx.I.C_M_graph.n ≤ assembleEmb ctx.I.C_M_graph ctx.I.portsExt ctx.I.PGext j1 ((ctx.I.PGext j1).portVert p) at hx1
            rw [assembleEmb_port j1 hp'] at hx1
            have := ctx.I.A_J.R_lt p (ctx.I.A_G.ports_subset _ hp)
            change ctx.I.J.n + ctx.I.C.length ≤ p at hx1; wr_omega
          have hj12 : j1 = j2 := by
            by_contra hne
            exact hnotR1 (ctx.I.A_G.private_disjoint _ _ (fun h => hne (ctx.I.extList_inj h)) z1 hz1 z2 hz2 hxy)
          subst hj12
          rw [ctx.I.A_G.emb_inj _ hz1 hz2 hxy]
  have htoG_lt : ∀ {u : ℕ}, nonRemNonDummy ctx.I u → toG ctx.I u < ctx.D.G.n := by
    intro u hu
    rcases hu with huR | ⟨hu1, hu2⟩
    · rw [toG_of_mem_R ctx.I huR]; exact ctx.D.A_G.R_lt u huR
    · let hA := assemble_assembly ctx.I.C_M_graph_isValid ctx.I.portsExt ctx.I.PGext ctx.I.portsExt_subset_M
      rcases hA.vert_cover u hu2 with hctx | ⟨j, z, hz, rfl⟩
      · change u ∈ Finset.range ctx.I.C_M_graph.n at hctx; rw [Finset.mem_range] at hctx; wr_omega
      · dsimp only [hA, assemble_assembly]
        rw [toG_assembleEmb ctx.I j hz]; exact ctx.D.A_G.emb_lt _ z hz
  -- Every node `u` of `M_I` is `nonRemNonDummy`, and `M_G.lab x = (M_I.lab (iso.equiv x)).map (toG ctx.I)`:
  have hMout_flag_good : ∀ y : Fin RN.M_out.F,
      ∃ v, RN.M_out.lab y = some v ∧
        nonRemNonDummy ctx.I (ctx.D.psiFromAlgo ctx.hD v) ∧
        ctx.D.toG v = toG ctx.I (ctx.D.psiFromAlgo ctx.hD v) := by
    intro y
    let zy := RN.e_o.symm y
    have hy_eq : RN.e_o zy = y := RN.e_o.apply_symm_apply y
    have hlab_y : RN.M_out.lab y = ctx.A.lab zy.1 := by rw [← hy_eq]; exact RN.he_o_lab zy
    rcases zy.2 with hs | hs
    · have hgood := ctx.sideOut_flag_good hs
      exact ⟨LiftInputData.flagLab ctx.R_cap zy.1, hlab_y.trans (ctx.hlab_eq zy.1),
        hgood.2.2.2.2.2.2.2.1, hgood.2.2.2.2.2.2.2.2.1⟩
    · have hgood := ctx.sideOut_flag_good hs
      have hlab2 : ctx.A.lab zy.1 = ctx.A.lab (ctx.A.t2 zy.1) := (ctx.hAv.2.1 zy.1).2.symm
      exact ⟨LiftInputData.flagLab ctx.R_cap (ctx.A.t2 zy.1),
        hlab_y.trans (hlab2.trans (ctx.hlab_eq _)),
        hgood.2.2.2.2.2.2.2.1, hgood.2.2.2.2.2.2.2.2.1⟩
  have hMI_node_nrd : ∀ u, M_I.IsNode u → nonRemNonDummy ctx.I u := by
    rintro u ⟨y, hy⟩
    obtain ⟨v, hv_lab, hv_nrd, _⟩ := hMout_flag_good y
    simp only [M_I, hv_lab, Option.map_some, Option.some.injEq] at hy
    exact hy ▸ hv_nrd
  have hord_vert_nrd : ∀ (k : ℕ) (hk : k < RN.R_new.center) (u : ℕ),
      u ∈ (RN.R_new.cells[k]'(by have := RN.hcells_len; wr_omega)).verts → nonRemNonDummy ctx.I u := by
    intro k hk u hu
    have hk_lt : k < RN.R_new.cells.length := by have := RN.hcells_len; wr_omega
    have hclean := RN.hR_new_ord_clean ⟨k, hk_lt⟩ (by dsimp only; wr_omega)
    have hu_lt := (RN.hR_new_rend.2.2.2.2.1 _ (List.getElem_mem hk_lt)).2.2.1 u hu
    by_cases hge : ctx.I.C_M_graph.n ≤ u
    · exact Or.inr ⟨hge, hu_lt⟩
    · by_cases hJ : u < ctx.I.J.n
      · by_cases hR : u ∈ ctx.I.R
        · exact Or.inl hR
        · exfalso
          rcases ctx.I.A_J.vert_cover u hJ with hR' | ⟨i, x, hx, hxu⟩
          · exact hR hR'
          · by_cases hext : ctx.I.IsExteriorPiece i
            · obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp ((ctx.I.mem_extList_iff i).mpr hext)
              exact hclean.2.2.2 u hu (Or.inr ⟨hJ, ⟨j, hj⟩, x, by change x < (ctx.I.P_J ctx.I.extList[j]).graph.n; rw [hji]; exact hx,
                by change ctx.I.A_J.emb ctx.I.extList[j] x = u; rw [hji]; exact hxu, hR⟩)
            · exact hclean.1 u hu i hext ⟨x, hx, hxu⟩
      · exfalso
        have hlt_CM : u < ctx.I.J.n + ctx.I.C.length := by change u < ctx.I.C_M_graph.n; wr_omega
        exact hclean.2.2.2 u hu (Or.inl (ctx.I.mem_C'_iff.mpr ⟨by wr_omega, hlt_CM⟩))
  -- Exact lab transport across `RN.iso`:
  have hMG_lab_MI : ∀ x : Fin M_G.F, M_G.lab x = (M_I.lab (RN.iso.equiv x)).map (toG ctx.I) := by
    intro x
    rw [RN.hMG_lab x]
    obtain ⟨v, hv_lab, _, hv_toG⟩ := hMout_flag_good (RN.iso.equiv x)
    simp only [M_I, hv_lab, Option.map_some, hv_toG]
  -- `RN.iso` preserves `SameVertex`, `SameFace`, `faceStep`, `faceLength`, `AppearsAround`:
  have hiso_closed : M_G.toMap.IsClosed := by
    have hcl := RN.hMov.1
    refine ⟨?_, fun x => ⟨?_, ?_, ?_⟩, fun x => ⟨?_, ?_, ?_⟩, fun x => ⟨?_, ?_⟩, ?_⟩
    · have h0 := hcl.1
      by_contra hle; have hF0 : M_G.F = 0 := by wr_omega
      exact Fin.elim0 (hF0 ▸ RN.iso.equiv.symm ⟨0, h0⟩)
    · exact RN.iso.equiv.injective (by rw [RN.iso.map_t0, RN.iso.map_t0, hcl.t0_t0])
    · exact RN.iso.equiv.injective (by rw [RN.iso.map_t1, RN.iso.map_t1, hcl.t1_t1])
    · exact RN.iso.equiv.injective (by rw [RN.iso.map_t2, RN.iso.map_t2, hcl.t2_t2])
    · intro h; exact hcl.t0_ne _ (by rw [← RN.iso.map_t0, h])
    · intro h; exact hcl.t1_ne _ (by rw [← RN.iso.map_t1, h])
    · intro h; exact hcl.t2_ne _ (by rw [← RN.iso.map_t2, h])
    · exact RN.iso.equiv.injective (by rw [RN.iso.map_t0, RN.iso.map_t2, RN.iso.map_t2, RN.iso.map_t0, hcl.t0_t2])
    · intro h; exact hcl.t0_ne_t2 _ (by rw [← RN.iso.map_t0, ← RN.iso.map_t2, h])
    · intro x y
      have hconn := hcl.2.2.2.2 (RN.iso.equiv x) (RN.iso.equiv y)
      have hback : ∀ u v : Fin RN.M_out.F, Relation.EqvGen RN.M_out.step u v →
          Relation.EqvGen M_G.step (RN.iso.equiv.symm u) (RN.iso.equiv.symm v) := by
        intro u v huv
        induction huv with
        | refl _ => exact .refl _
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
        | rel a b hab =>
          have h0 : RN.iso.equiv.symm (RN.M_out.t0 a) = M_G.t0 (RN.iso.equiv.symm a) :=
            RN.iso.equiv.injective (by rw [Equiv.apply_symm_apply, RN.iso.map_t0, Equiv.apply_symm_apply])
          have h1 : RN.iso.equiv.symm (RN.M_out.t1 a) = M_G.t1 (RN.iso.equiv.symm a) :=
            RN.iso.equiv.injective (by rw [Equiv.apply_symm_apply, RN.iso.map_t1, Equiv.apply_symm_apply])
          have h2 : RN.iso.equiv.symm (RN.M_out.t2 a) = M_G.t2 (RN.iso.equiv.symm a) :=
            RN.iso.equiv.injective (by rw [Equiv.apply_symm_apply, RN.iso.map_t2, Equiv.apply_symm_apply])
          rcases hab with rfl | rfl | rfl
          · exact .rel _ _ (Or.inl h0)
          · exact .rel _ _ (Or.inr (Or.inl h1))
          · exact .rel _ _ (Or.inr (Or.inr h2))
      have := hback _ _ hconn
      rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
  have hiso_sv : ∀ a b : Fin M_G.F, M_G.SameVertex a b ↔ RN.M_out.SameVertex (RN.iso.equiv a) (RN.iso.equiv b) := by
    intro a b
    rw [Map.sameVertex_iff_eqvGen, Map.sameVertex_iff_eqvGen]
    constructor
    · intro h
      induction h with
      | refl _ => exact .refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      | rel x y hxy =>
        rcases hxy with rfl | rfl
        · exact .rel _ _ (Or.inl (RN.iso.map_t1 x))
        · exact .rel _ _ (Or.inr (RN.iso.map_t2 x))
    · intro h
      have h' : ∀ u v : Fin RN.M_out.F, Relation.EqvGen RN.M_out.vStep u v →
          Relation.EqvGen M_G.vStep (RN.iso.equiv.symm u) (RN.iso.equiv.symm v) := by
        intro u v huv
        induction huv with
        | refl _ => exact .refl _
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
        | rel x y hxy =>
          have h1 : RN.iso.equiv.symm (RN.M_out.t1 x) = M_G.t1 (RN.iso.equiv.symm x) :=
            RN.iso.equiv.injective (by rw [Equiv.apply_symm_apply, RN.iso.map_t1, Equiv.apply_symm_apply])
          have h2 : RN.iso.equiv.symm (RN.M_out.t2 x) = M_G.t2 (RN.iso.equiv.symm x) :=
            RN.iso.equiv.injective (by rw [Equiv.apply_symm_apply, RN.iso.map_t2, Equiv.apply_symm_apply])
          rcases hxy with rfl | rfl
          · exact .rel _ _ (Or.inl h1)
          · exact .rel _ _ (Or.inr h2)
      have := h' _ _ h
      rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
  have hiso_sf : ∀ a b : Fin M_G.F, M_G.SameFace a b ↔ RN.M_out.SameFace (RN.iso.equiv a) (RN.iso.equiv b) := by
    intro a b
    rw [Map.sameFace_iff_eqvGen, Map.sameFace_iff_eqvGen]
    constructor
    · intro h
      induction h with
      | refl _ => exact .refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      | rel x y hxy =>
        rcases hxy with rfl | rfl
        · exact .rel _ _ (Or.inl (RN.iso.map_t0 x))
        · exact .rel _ _ (Or.inr (RN.iso.map_t1 x))
    · intro h
      have h' : ∀ u v : Fin RN.M_out.F, Relation.EqvGen RN.M_out.fStep u v →
          Relation.EqvGen M_G.fStep (RN.iso.equiv.symm u) (RN.iso.equiv.symm v) := by
        intro u v huv
        induction huv with
        | refl _ => exact .refl _
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
        | rel x y hxy =>
          have h0 : RN.iso.equiv.symm (RN.M_out.t0 x) = M_G.t0 (RN.iso.equiv.symm x) :=
            RN.iso.equiv.injective (by rw [Equiv.apply_symm_apply, RN.iso.map_t0, Equiv.apply_symm_apply])
          have h1 : RN.iso.equiv.symm (RN.M_out.t1 x) = M_G.t1 (RN.iso.equiv.symm x) :=
            RN.iso.equiv.injective (by rw [Equiv.apply_symm_apply, RN.iso.map_t1, Equiv.apply_symm_apply])
          rcases hxy with rfl | rfl
          · exact .rel _ _ (Or.inl h0)
          · exact .rel _ _ (Or.inr h1)
      have := h' _ _ h
      rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
  have hiso_step : ∀ (x : Fin M_G.F) (n : ℕ), RN.iso.equiv (M_G.faceStep^[n] x) = RN.M_out.faceStep^[n] (RN.iso.equiv x) := by
    intro x n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply' M_G.faceStep, Function.iterate_succ_apply' RN.M_out.faceStep, ← ih]
      change RN.iso.equiv (M_G.t1 (M_G.t0 _)) = RN.M_out.t1 (RN.M_out.t0 _)
      rw [RN.iso.map_t1, RN.iso.map_t0]
  have hiso_fl : ∀ x : Fin M_G.F, M_G.faceLength x = RN.M_out.faceLength (RN.iso.equiv x) := fun x =>
    RN.iso.faceLength_eq x
  have hiso_app : ∀ (f : Fin M_G.F) (ω : List ℕ),
      M_I.AppearsAround (RN.iso.equiv f) ω → M_G.AppearsAround f (ω.map (toG ctx.I)) := by
    intro f ω ⟨r, hsf, pos, hsm, hlt, hlab⟩
    refine ⟨RN.iso.equiv.symm r, (hiso_sf _ _).mpr (by simpa using hsf),
      fun i => pos ⟨i.1, by simpa using i.2⟩, fun _ _ h => hsm h,
      fun i => by rw [hiso_fl, Equiv.apply_symm_apply]; exact hlt ⟨i.1, by simpa using i.2⟩,
      fun i => ?_⟩
    rw [hMG_lab_MI, hiso_step, Equiv.apply_symm_apply]
    have hl := hlab ⟨i.1, by simpa using i.2⟩
    rw [hl]; simp
  -- `M_G.IsValid`:
  have hMI_rend := RN.hR_new_rend
  have hMI_eq : RN.R_new.map = M_I := RN.hR_new_map
  have hMG_v : M_G.IsValid := by
    have hMI_v : M_I.IsValid := hMI_eq ▸ hMI_rend.1
    refine ⟨hiso_closed, fun x => ⟨?_, ?_⟩, ?_⟩
    · rw [hMG_lab_MI, hMG_lab_MI, RN.iso.map_t1]
      exact congrArg (Option.map (toG ctx.I)) (hMI_v.2.1 _).1
    · rw [hMG_lab_MI, hMG_lab_MI, RN.iso.map_t2]
      exact congrArg (Option.map (toG ctx.I)) (hMI_v.2.1 _).2
    · intro a b w ha hb
      rw [hMG_lab_MI] at ha hb
      cases hla : M_I.lab (RN.iso.equiv a) with
      | none => simp [hla] at ha
      | some ua =>
        cases hlb : M_I.lab (RN.iso.equiv b) with
        | none => simp [hlb] at hb
        | some ub =>
          simp only [hla, hlb, Option.map_some, Option.some.injEq] at ha hb
          have hu_eq : ua = ub := htoG_inj (hMI_node_nrd ua ⟨_, hla⟩) (hMI_node_nrd ub ⟨_, hlb⟩) (ha.trans hb.symm)
          exact (hiso_sv a b).mpr (hMI_v.2.2 _ _ ua hla (hu_eq ▸ hlb))
  have hMG_node_iff : ∀ w, M_G.IsNode w ↔ ∃ u, M_I.IsNode u ∧ toG ctx.I u = w := fun w => by
    constructor
    · rintro ⟨x, hx⟩
      rw [hMG_lab_MI] at hx
      cases hl : M_I.lab (RN.iso.equiv x) with
      | none => simp [hl] at hx
      | some u => simp only [hl, Option.map_some, Option.some.injEq] at hx; exact ⟨u, ⟨_, hl⟩, hx⟩
    · rintro ⟨u, ⟨y, hy⟩, rfl⟩
      refine ⟨RN.iso.equiv.symm y, ?_⟩
      rw [hMG_lab_MI, Equiv.apply_symm_apply, hy]; rfl
  have hMG_node_lt : ∀ w, M_G.IsNode w → w < ctx.D.G.n := by
    intro w hw; obtain ⟨u, huN, rfl⟩ := (hMG_node_iff w).mp hw
    exact htoG_lt (hMI_node_nrd u huN)
  -- `cG.ports = RN.D_I.map (toG ctx.I)`:
  have hcG_ports : cG.ports = RN.D_I.map (toG ctx.I) := by
    dsimp only [cG, LiftInputData.c_new_G]
    rw [RN.hD_I_eq, List.map_map]
    refine List.map_congr_left fun v hv => ?_
    rw [ctx.hACV.hD_eq, List.mem_map] at hv
    obtain ⟨c, hc, rfl⟩ := hv
    have hs := ctx.hCD_out' c hc
    have hfl : LiftInputData.flagLab ctx.R_cap (ctx.A.t2 c) = LiftInputData.flagLab ctx.R_cap c := by
      have h1 := (ctx.hAv.2.1 c).2
      rw [ctx.hlab_eq, ctx.hlab_eq] at h1; exact Option.some.inj h1
    exact hfl ▸ (ctx.sideOut_flag_good hs).2.2.2.2.2.2.2.2.1
  -- `inOutVert` characterizes `M_G.IsNode w ∨ ∃ c ∈ ordG, w ∈ c.verts`:
  have hinOutVert_iff : ∀ w, LiftInputData.inOutVert ctx.D ctx.R_cap ctx.isSideOut w = true ↔
      M_G.IsNode w ∨ ∃ c ∈ ordG, w ∈ c.verts := fun w => by
    simp only [LiftInputData.inOutVert, decide_eq_true_eq]
    refine or_congr ⟨?_, ?_⟩ Iff.rfl
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hz
      exact ⟨⟨k, hk⟩, by simp [M_G, LiftInputData.M_out_G, hget]⟩
    · rintro ⟨x, hx⟩
      dsimp only [M_G, LiftInputData.M_out_G] at hx
      exact ⟨_, List.getElem_mem x.2, Option.some.inj hx⟩
  -- `R_G.cells` lookup:
  have hRG_len : R_G.cells.length = ordG.length + 1 := by
    dsimp only [R_G, LiftInputData.R_G_algo, ordG]; simp
  have hRG_ord : ∀ (k : ℕ) (hk : k < ordG.length), R_G.cells[k]'(by wr_omega) = ordG[k]'hk := fun k hk => by
    dsimp only [R_G, LiftInputData.R_G_algo, ordG]; exact List.getElem_append_left hk
  have hRG_cen : R_G.cells[ordG.length]'(by wr_omega) = cG := by
    simp [R_G, LiftInputData.R_G_algo, ordG, cG]
  -- `R_G.outer` maps via `iso.equiv` to `RN.R_new.outer`:
  have hRG_outer : ∃ ho : R_G.outer < M_G.F, (RN.iso.equiv ⟨R_G.outer, ho⟩).1 = RN.R_new.outer := by
    have hfo : ctx.R_cap.outer < ctx.R_cap.map.F := ctx.f_out.2
    have houter_eq : R_G.outer = LiftInputData.newFlagOf ctx.A.toMap ctx.isSideOut ctx.f_out := by
      dsimp only [R_G, LiftInputData.R_G_algo]; exact dite_eq_left hfo
    obtain ⟨h_idx, h_iso⟩ := RN.hks_iso ctx.f_out (Or.inl (.refl _))
    have hho : R_G.outer < M_G.F := by rw [houter_eq]; exact h_idx
    refine ⟨hho, ?_⟩
    have hfin : (⟨R_G.outer, hho⟩ : Fin M_G.F) = ⟨(LiftInputData.keptOutFlags ctx.A.toMap ctx.isSideOut).idxOf ctx.f_out, h_idx⟩ :=
      Fin.ext houter_eq
    rw [hfin, h_iso]; exact RN.hR_new_outer.symm
  -- `cG.face` maps via `iso.equiv` to `RN.f_D_o`:
  have hcG_face : ∃ hf : cG.face < M_G.F, RN.iso.equiv ⟨cG.face, hf⟩ = RN.f_D_o := by
    obtain ⟨c0, cs, hCD⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos ctx.hACV.hCD_cyc.1)
    have hc0_in : c0 ∈ ctx.C_D := by rw [hCD]; exact List.mem_cons_self ..
    have hc0_keep : ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out c0 ∨
        ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out (ctx.A.t2 c0) := Or.inr (ctx.hCD_out' c0 hc0_in)
    obtain ⟨h_idx, h_iso⟩ := RN.hks_iso c0 hc0_keep
    have hfD0 := (RN.hiter_fD ⟨0, ctx.hACV.hCD_cyc.1⟩).1
    simp only [Function.iterate_zero_apply] at hfD0
    have hc0_eq : ctx.C_D[0]'ctx.hACV.hCD_cyc.1 = c0 := by simp [hCD]
    have hfD_eq : RN.e_o ⟨c0, hc0_keep⟩ = RN.f_D_o := by
      apply RN.e_o.symm.injective; apply Subtype.ext
      rw [Equiv.symm_apply_apply]; exact (hfD0.trans hc0_eq).symm
    have hface_eq : cG.face = (LiftInputData.keptOutFlags ctx.A.toMap ctx.isSideOut).idxOf c0 := by
      dsimp only [cG, LiftInputData.c_new_G, LiftInputData.newFlagOf]
      rw [hCD]
    have hfc : cG.face < M_G.F := by rw [hface_eq]; exact h_idx
    refine ⟨hfc, ?_⟩
    have hfin : (⟨cG.face, hfc⟩ : Fin M_G.F) = ⟨(LiftInputData.keptOutFlags ctx.A.toMap ctx.isSideOut).idxOf c0, h_idx⟩ :=
      Fin.ext hface_eq
    rw [hfin, h_iso, hfD_eq]
  -- `D.Ω.map (toG ctx.I) = D.Ω`:
  have hΩ_map_toG : ctx.I.Ω.map (toG ctx.I) = ctx.D.Ω := by
    change ctx.D.Ω.map (toG ctx.I) = ctx.D.Ω
    conv_rhs => rw [← List.map_id ctx.D.Ω]
    exact List.map_congr_left fun v hv => toG_of_mem_R ctx.I (ctx.hD.2.2.1 (List.mem_toFinset.mpr hv))
  have hMI_node_eq : ∀ u, RN.R_new.map.IsNode u ↔ M_I.IsNode u := fun u => by rw [hMI_eq]
  -- `cG.ports` nodup and `< D.G.n`:
  have hcG_ports_nd : cG.ports.Nodup := by
    rw [hcG_ports]
    refine List.Nodup.map_on ?_ RN.hD_I_nodup
    intro u₁ hu₁ u₂ hu₂ hEq
    have hu₁N : M_I.IsNode u₁ := (hMI_node_eq u₁).mp (by
      obtain ⟨_, happ⟩ := (RN.hR_new_rend.2.2.2.2.1 _ (List.getElem_mem RN.hR_new_cyl.1)).2.2.2
      rw [RN.hR_new_vortex_ports] at happ
      obtain ⟨r, _, pos, _, _, hlab⟩ := happ
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu₁
      exact ⟨_, hlab ⟨i, hi⟩⟩)
    have hu₂N : M_I.IsNode u₂ := (hMI_node_eq u₂).mp (by
      obtain ⟨_, happ⟩ := (RN.hR_new_rend.2.2.2.2.1 _ (List.getElem_mem RN.hR_new_cyl.1)).2.2.2
      rw [RN.hR_new_vortex_ports] at happ
      obtain ⟨r, _, pos, _, _, hlab⟩ := happ
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu₂
      exact ⟨_, hlab ⟨i, hi⟩⟩)
    exact htoG_inj (hMI_node_nrd u₁ hu₁N) (hMI_node_nrd u₂ hu₂N) hEq
  have hcG_ports_lt : ∀ w ∈ cG.ports, w < ctx.D.G.n := by
    rw [hcG_ports]; intro w hw; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    have huN : M_I.IsNode u := (hMI_node_eq u).mp (by
      obtain ⟨_, happ⟩ := (RN.hR_new_rend.2.2.2.2.1 _ (List.getElem_mem RN.hR_new_cyl.1)).2.2.2
      rw [RN.hR_new_vortex_ports] at happ
      obtain ⟨r, _, pos, _, _, hlab⟩ := happ
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      exact ⟨_, hlab ⟨i, hi⟩⟩)
    exact htoG_lt (hMI_node_nrd u huN)
  -- `cG` edge endpoints lie in `cG.verts`!
  have hcG_edges_spec : ∀ e ∈ cG.edges, ∃ h : e < ctx.D.G.m,
      (ctx.D.G.edge ⟨e, h⟩).1 ∈ cG.verts ∧ (ctx.D.G.edge ⟨e, h⟩).2 ∈ cG.verts := by
    intro e he
    have he_lt : e < ctx.D.G.m := by
      simp only [cG, LiftInputData.c_new_G, List.mem_filter, List.mem_range] at he; exact he.1
    -- Helper: any vertex `w < D.G.n` that is `toG I u` for some `u ∈ c_new_M.verts` with `nonRemNonDummy I u`,
    -- OR is `A_G.emb i x` for a remaining piece `i`, belongs to `cG.verts`!
    have hmem_cG_of_M : ∀ u, u ∈ (RN.R_new.cells[RN.R_new.center]'RN.hR_new_cyl.1).verts →
        nonRemNonDummy ctx.I u → toG ctx.I u ∈ cG.verts := by
      intro u hu hu_nrd
      by_cases huD : u ∈ RN.D_I
      · apply List.mem_append_left; change toG ctx.I u ∈ cG.ports; rw [hcG_ports]; exact List.mem_map_of_mem huD
      · apply List.mem_append_right
        simp only [List.mem_filter, List.mem_range, Bool.not_eq_true', Bool.eq_false_iff]
        refine ⟨htoG_lt hu_nrd, fun hbad => ?_⟩
        rw [hinOutVert_iff] at hbad
        rcases hbad with hN | ⟨c_g, hc_g, hw_cg⟩
        · obtain ⟨u', hu'N, hu'_eq⟩ := (hMG_node_iff _).mp hN
          have hu_eq : u' = u := htoG_inj (hMI_node_nrd u' hu'N) hu_nrd hu'_eq
          subst hu_eq
          have hport := RN.hR_new_rend.2.2.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem RN.hR_new_cyl.1) u' hu ((hMI_node_eq u').mpr hu'N)
          rw [RN.hR_new_vortex_ports] at hport; exact huD hport
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc_g
          have hk_M : k < RN.R_new.center := RN.hord_len ▸ hk
          obtain ⟨_, hverts_eq, _, _⟩ := RN.hord_match k hk_M
          rw [hverts_eq] at hw_cg
          obtain ⟨u', hu'_in, hu'_eq⟩ := List.mem_map.mp hw_cg
          have hu_eq : u' = u := htoG_inj (hord_vert_nrd k hk_M u' hu'_in) hu_nrd hu'_eq
          subst hu_eq
          have hk_lt : k < RN.R_new.cells.length := by have := RN.hcells_len; wr_omega
          have hk_ne : k ≠ RN.R_new.center := by wr_omega
          have huN := RN.hR_new_rend.2.2.2.2.2.2.2.2.2.2.2 ⟨k, hk_lt⟩ ⟨RN.R_new.center, RN.hR_new_cyl.1⟩
            (fun h => hk_ne (congrArg Fin.val h)) u' hu'_in hu
          have hport := RN.hR_new_rend.2.2.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem RN.hR_new_cyl.1) u' hu huN
          rw [RN.hR_new_vortex_ports] at hport; exact huD hport
    have hmem_cG_of_rem : ∀ (i : Fin ctx.I.k), ¬ ctx.I.IsExteriorPiece i →
        ∀ (x : ℕ) (hx : x < (ctx.I.P_G i).graph.n), ctx.I.A_G.emb i x ∈ cG.verts := by
      intro i hrem x hx
      by_cases hR : ctx.I.A_G.emb i x ∈ ctx.I.R
      · obtain ⟨p, hp, rfl⟩ := (ctx.I.A_G.emb_mem_R i x hx).mp hR
        rw [ctx.I.A_G.emb_port i p hp]
        have hp_rem : p ∈ remVerts ctx.I i := ⟨(ctx.I.P_J i).portVert p, (ctx.I.P_J i).portVert_lt p hp, ctx.I.A_J.emb_port i p hp⟩
        have hp_cnew := RN.hrem_verts_in_vortex i hrem p hp_rem
        have hp_R : p ∈ ctx.I.R := ctx.I.A_G.ports_subset i hp
        simpa [toG_of_mem_R ctx.I hp_R] using hmem_cG_of_M p hp_cnew (Or.inl hp_R)
      · apply List.mem_append_right
        simp only [List.mem_filter, List.mem_range, Bool.not_eq_true', Bool.eq_false_iff]
        refine ⟨ctx.I.A_G.emb_lt i x hx, fun hbad => ?_⟩
        rw [hinOutVert_iff] at hbad
        -- Any `toG I u` for `nonRemNonDummy I u` is either in `R` or in an exterior `P_G` piece, NEVER in a remaining `P_G` private vertex!
        have hnot_toG : ∀ u, nonRemNonDummy ctx.I u → toG ctx.I u ≠ ctx.I.A_G.emb i x := by
          intro u hu hEq
          rcases hu with huR | ⟨hu1, hu2⟩
          · rw [toG_of_mem_R ctx.I huR] at hEq; exact hR (hEq ▸ huR)
          · let hA := assemble_assembly ctx.I.C_M_graph_isValid ctx.I.portsExt ctx.I.PGext ctx.I.portsExt_subset_M
            rcases hA.vert_cover u hu2 with hctx | ⟨j, z, hz, rfl⟩
            · change u ∈ Finset.range ctx.I.C_M_graph.n at hctx; rw [Finset.mem_range] at hctx; wr_omega
            · dsimp only [hA, assemble_assembly] at hEq
              rw [toG_assembleEmb ctx.I j hz] at hEq
              have hne : ctx.I.extList[j] ≠ i := fun h => hrem (h ▸ (ctx.I.mem_extList_iff _).mp (List.getElem_mem j.2))
              exact hR (hEq ▸ ctx.I.A_G.private_disjoint _ _ hne z hz x hx hEq)
        rcases hbad with hN | ⟨c_g, hc_g, hw_cg⟩
        · obtain ⟨u, huN, hu_eq⟩ := (hMG_node_iff _).mp hN
          exact hnot_toG u (hMI_node_nrd u huN) hu_eq
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc_g
          have hk_M : k < RN.R_new.center := RN.hord_len ▸ hk
          obtain ⟨_, hverts_eq, _, _⟩ := RN.hord_match k hk_M
          rw [hverts_eq] at hw_cg
          obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp hw_cg
          exact hnot_toG u (hord_vert_nrd k hk_M u hu_in) hu_eq
    rcases RN.hc_new_G_edges_sub e he with ⟨eM, heM_in, heM_nr, rfl⟩ | ⟨i, hrem, f, rfl⟩
    · obtain ⟨hlt, h1_nrd, h2_nrd, hGe, _⟩ := toGEdgeIdx_spec ctx.I heM_nr
      obtain ⟨_, hv1, hv2⟩ := RN.hR_new_rend.2.2.2.2.2.2.2.1 _ (List.getElem_mem RN.hR_new_cyl.1) eM.1 heM_in
      refine ⟨hlt, ?_, ?_⟩
      · change (ctx.I.G.edge ⟨toGEdgeIdx ctx.I eM.1, hlt⟩).1 ∈ _; rw [hGe]; exact hmem_cG_of_M _ hv1 h1_nrd
      · change (ctx.I.G.edge ⟨toGEdgeIdx ctx.I eM.1, hlt⟩).2 ∈ _; rw [hGe]; exact hmem_cG_of_M _ hv2 h2_nrd
    · have hval := (ctx.I.P_G i).valid _ (List.getElem_mem f.2)
      refine ⟨(ctx.I.A_G.pieceEdge i f).2, ?_, ?_⟩
      · change (ctx.I.G.edge (ctx.I.A_G.pieceEdge i f)).1 ∈ _; rw [ctx.I.A_G.pieceEdge_eq]
        exact hmem_cG_of_rem i hrem _ hval.1
      · change (ctx.I.G.edge (ctx.I.A_G.pieceEdge i f)).2 ∈ _; rw [ctx.I.A_G.pieceEdge_eq]
        exact hmem_cG_of_rem i hrem _ hval.2
  have hMI_outer : ∃ hoM : RN.R_new.outer < M_I.F, M_I.AppearsAround ⟨RN.R_new.outer, hoM⟩ ctx.I.Ω := by
    rw [← hMI_eq]; exact RN.hR_new_rend.2.2.2.1
  have hMI_cell_app : ∀ c ∈ RN.R_new.cells, ∃ hfM : c.face < M_I.F, M_I.AppearsAround ⟨c.face, hfM⟩ c.ports := fun c hc => by
    rw [← hMI_eq]; exact (RN.hR_new_rend.2.2.2.2.1 c hc).2.2.2
  have hMI_cell_ne_out : ∀ c ∈ RN.R_new.cells, ∀ (h1 : c.face < M_I.F) (h2 : RN.R_new.outer < M_I.F),
      ¬ M_I.SameFace ⟨c.face, h1⟩ ⟨RN.R_new.outer, h2⟩ := by
    rw [← hMI_eq]; exact RN.hR_new_rend.2.2.2.2.2.1
  have hMI_cell_disj : ∀ (i j : Fin RN.R_new.cells.length), i ≠ j →
      ∀ (hi : RN.R_new.cells[i].face < M_I.F) (hj : RN.R_new.cells[j].face < M_I.F),
      ¬ M_I.SameFace ⟨RN.R_new.cells[i].face, hi⟩ ⟨RN.R_new.cells[j].face, hj⟩ := by
    rw [← hMI_eq]; exact RN.hR_new_rend.2.2.2.2.2.2.1
  -- Assemble all 12 conjuncts of `R_G.IsRendition ⟨D.G, D.Ω⟩`:
  have hRG_rend : R_G.IsRendition ⟨ctx.D.G, ctx.D.Ω⟩ := by
    refine ⟨hMG_v, RN.hMG_χ, hMG_node_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Outer face
      obtain ⟨ho, ho_eq⟩ := hRG_outer
      refine ⟨ho, ?_⟩
      obtain ⟨hoM, happM⟩ := hMI_outer
      have hfin : RN.iso.equiv ⟨R_G.outer, ho⟩ = ⟨RN.R_new.outer, hoM⟩ := Fin.ext ho_eq
      rw [← hΩ_map_toG]
      exact hiso_app ⟨R_G.outer, ho⟩ ctx.I.Ω (hfin ▸ happM)
    · -- Cell properties
      intro c hc
      dsimp only [R_G, LiftInputData.R_G_algo] at hc
      rcases List.mem_append.mp hc with hord | hcen
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hord
        have hk_M : k < RN.R_new.center := RN.hord_len ▸ hk
        have hk_lt : k < RN.R_new.cells.length := by have := RN.hcells_len; wr_omega
        obtain ⟨hp_eq, hv_eq, _, hfg, hfg_iso⟩ := RN.hord_match k hk_M
        obtain ⟨hp_nd, hp_sub, _, _, _⟩ := RN.hR_new_rend.2.2.2.2.1 _ (List.getElem_mem hk_lt)
        obtain ⟨hfM, happM⟩ := hMI_cell_app _ (List.getElem_mem hk_lt)
        refine ⟨?_, ?_, ?_, hfg, ?_⟩
        · rw [hp_eq]
          exact List.Nodup.map_on (fun a ha b hb hEq =>
            htoG_inj (hord_vert_nrd k hk_M a (hp_sub a ha)) (hord_vert_nrd k hk_M b (hp_sub b hb)) hEq) hp_nd
        · intro w hw; rw [hp_eq] at hw; rw [hv_eq]
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw; exact List.mem_map_of_mem (hp_sub u hu)
        · intro w hw; rw [hv_eq] at hw
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw; exact htoG_lt (hord_vert_nrd k hk_M u hu)
        · rw [hp_eq]
          have hfin : RN.iso.equiv ⟨ordG[k].face, hfg⟩ = ⟨(RN.R_new.cells[k]'hk_lt).face, hfM⟩ := Fin.ext hfg_iso
          exact hiso_app ⟨ordG[k].face, hfg⟩ _ (hfin ▸ happM)
      · rw [List.mem_singleton] at hcen; subst hcen
        obtain ⟨hfc, hfc_iso⟩ := hcG_face
        refine ⟨hcG_ports_nd, fun w hw => List.mem_append_left _ hw, fun w hw => ?_, hfc, ?_⟩
        · rcases List.mem_append.mp hw with h1 | h2
          · exact hcG_ports_lt w h1
          · exact List.mem_range.mp (List.mem_filter.mp h2).1
        · obtain ⟨hfM, happM⟩ := hMI_cell_app _ (List.getElem_mem RN.hR_new_cyl.1)
          rw [RN.hR_new_vortex_ports] at happM
          have hfin : RN.iso.equiv ⟨cG.face, hfc⟩ = ⟨(RN.R_new.cells[RN.R_new.center]'RN.hR_new_cyl.1).face, hfM⟩ :=
            Fin.ext ((congrArg Fin.val hfc_iso).trans RN.hR_new_center_face.symm)
          rw [hcG_ports]; exact hiso_app ⟨cG.face, hfc⟩ RN.D_I (hfin ▸ happM)
    · -- Cell faces ≠ outer face
      intro c hc hcf ho hsf
      obtain ⟨_, ho_eq⟩ := hRG_outer
      obtain ⟨hoM, _⟩ := hMI_outer
      have hsfM := (hiso_sf ⟨c.face, hcf⟩ ⟨R_G.outer, ho⟩).mp hsf
      have hfinO : RN.iso.equiv ⟨R_G.outer, ho⟩ = ⟨RN.R_new.outer, hoM⟩ := Fin.ext ho_eq
      dsimp only [R_G, LiftInputData.R_G_algo] at hc
      rcases List.mem_append.mp hc with hord | hcen
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hord
        have hk_M : k < RN.R_new.center := RN.hord_len ▸ hk
        have hk_lt : k < RN.R_new.cells.length := by have := RN.hcells_len; wr_omega
        obtain ⟨_, _, _, _, hfg_iso⟩ := RN.hord_match k hk_M
        obtain ⟨hfM, _⟩ := hMI_cell_app _ (List.getElem_mem hk_lt)
        have hfinC : RN.iso.equiv ⟨ordG[k].face, hcf⟩ = ⟨(RN.R_new.cells[k]'hk_lt).face, hfM⟩ := Fin.ext hfg_iso
        rw [hfinC, hfinO] at hsfM
        exact hMI_cell_ne_out _ (List.getElem_mem hk_lt) hfM hoM hsfM
      · rw [List.mem_singleton] at hcen; subst hcen
        obtain ⟨_, hfc_iso⟩ := hcG_face
        obtain ⟨hfM, _⟩ := hMI_cell_app _ (List.getElem_mem RN.hR_new_cyl.1)
        have hfinC : RN.iso.equiv ⟨cG.face, hcf⟩ = ⟨(RN.R_new.cells[RN.R_new.center]'RN.hR_new_cyl.1).face, hfM⟩ :=
          Fin.ext ((congrArg Fin.val hfc_iso).trans RN.hR_new_center_face.symm)
        rw [hfinC, hfinO] at hsfM
        exact hMI_cell_ne_out _ (List.getElem_mem RN.hR_new_cyl.1) hfM hoM hsfM
    · -- Pairwise distinct cell faces
      intro i j hij hi hj hsf
      have hsfM := (hiso_sf ⟨R_G.cells[i].face, hi⟩ ⟨R_G.cells[j].face, hj⟩).mp hsf
      have hlen_M : RN.R_new.cells.length = R_G.cells.length := by
        have h1 := RN.hcells_len
        have h2 : RN.R_new.center = ordG.length := RN.hord_len
        have h3 := hRG_len; wr_omega
      have hcell_face_iso : ∀ (idx : Fin R_G.cells.length) (h : R_G.cells[idx].face < M_G.F),
          ∃ hM : (RN.R_new.cells[idx.1]'(hlen_M.symm ▸ idx.2)).face < M_I.F,
            RN.iso.equiv ⟨R_G.cells[idx].face, h⟩ =
              ⟨(RN.R_new.cells[idx.1]'(hlen_M.symm ▸ idx.2)).face, hM⟩ := by
        intro idx h
        have hltM : idx.1 < RN.R_new.cells.length := hlen_M.symm ▸ idx.2
        obtain ⟨hfM, _⟩ := hMI_cell_app _ (List.getElem_mem hltM)
        refine ⟨hfM, Fin.ext ?_⟩
        by_cases ho : idx.1 < ordG.length
        · have h1 : R_G.cells[idx] = ordG[idx.1]'ho := hRG_ord idx.1 ho
          have hk_M : idx.1 < RN.R_new.center := RN.hord_len ▸ ho
          obtain ⟨_, _, _, _, hfg_iso⟩ := RN.hord_match idx.1 hk_M
          simpa [h1] using hfg_iso
        · have hc : idx.1 = ordG.length := by have := idx.2; wr_omega
          have h1 : R_G.cells[idx] = cG := by rw [Fin.getElem_fin]; simpa [hc] using hRG_cen
          obtain ⟨_, hfc_iso⟩ := hcG_face
          have hcM : idx.1 = RN.R_new.center := hc.trans RN.hord_len.symm
          have h2 : (RN.R_new.cells[idx.1]'hltM).face = RN.f_D_o.1 := by simpa [hcM] using RN.hR_new_center_face
          have h3 : (R_G.cells[idx]).face = cG.face := congrArg Cell.face h1
          have hfin_eq : (⟨(R_G.cells[idx]).face, h⟩ : Fin M_G.F) = ⟨cG.face, by rw [← h3]; exact h⟩ := Fin.ext h3
          exact ((congrArg (fun x => (RN.iso.equiv x).1) hfin_eq).trans (congrArg Fin.val hfc_iso)).trans h2.symm
      obtain ⟨hiM, hfi⟩ := hcell_face_iso i hi
      obtain ⟨hjM, hfj⟩ := hcell_face_iso j hj
      rw [hfi, hfj] at hsfM
      exact hMI_cell_disj ⟨i.1, hlen_M.symm ▸ i.2⟩ ⟨j.1, hlen_M.symm ▸ j.2⟩
        (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))) hiM hjM hsfM
    · -- Edge endpoints in cells
      intro c hc e he
      dsimp only [R_G, LiftInputData.R_G_algo] at hc
      rcases List.mem_append.mp hc with hord | hcen
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hord
        have hk_M : k < RN.R_new.center := RN.hord_len ▸ hk
        have hk_lt : k < RN.R_new.cells.length := by have := RN.hcells_len; wr_omega
        obtain ⟨_, hv_eq, he_eq, _, _⟩ := RN.hord_match k hk_M
        rw [he_eq] at he; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
        obtain ⟨hjm, hv1, hv2⟩ := RN.hR_new_rend.2.2.2.2.2.2.2.1 _ (List.getElem_mem hk_lt) j hj
        have hnr := (RN.hR_new_ord_clean ⟨k, hk_lt⟩ (by dsimp only; wr_omega)).2.1 j hj
        obtain ⟨hlt, _, _, hGe, _⟩ := toGEdgeIdx_spec ctx.I (e := ⟨j, hjm⟩) hnr
        refine ⟨hlt, ?_, ?_⟩
        · change (ctx.I.G.edge ⟨toGEdgeIdx ctx.I j, hlt⟩).1 ∈ _; rw [hGe, hv_eq]; exact List.mem_map_of_mem hv1
        · change (ctx.I.G.edge ⟨toGEdgeIdx ctx.I j, hlt⟩).2 ∈ _; rw [hGe, hv_eq]; exact List.mem_map_of_mem hv2
      · rw [List.mem_singleton] at hcen; subst hcen
        exact hcG_edges_spec e he
    · -- Unique edge ownership
      intro e he
      by_cases hex : ∃ c ∈ ordG, e ∈ c.edges
      · obtain ⟨c, hc, hec⟩ := hex
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
        refine ⟨⟨k, by wr_omega⟩, by rw [Fin.getElem_fin, hRG_ord k hk]; exact hec, ?_⟩
        intro i' hi'
        by_cases hi'_o : i'.1 < ordG.length
        · rw [Fin.getElem_fin, hRG_ord i'.1 hi'_o] at hi'
          have hk_M : k < RN.R_new.center := RN.hord_len ▸ hk
          have hi_M : i'.1 < RN.R_new.center := RN.hord_len ▸ hi'_o
          have hk_lt : k < RN.R_new.cells.length := by have := RN.hcells_len; wr_omega
          have hi_lt : i'.1 < RN.R_new.cells.length := by have := RN.hcells_len; wr_omega
          obtain ⟨_, _, he_eq1, _, _⟩ := RN.hord_match i'.1 hi_M
          obtain ⟨_, _, he_eq2, _, _⟩ := RN.hord_match k hk_M
          rw [he_eq1] at hi'; rw [he_eq2] at hec
          obtain ⟨j1, hj1, hj1_eq⟩ := List.mem_map.mp hi'
          obtain ⟨j2, hj2, hj2_eq⟩ := List.mem_map.mp hec
          have hj1_m := (RN.hR_new_rend.2.2.2.2.2.2.2.1 _ (List.getElem_mem hi_lt) j1 hj1).1
          have hj2_m := (RN.hR_new_rend.2.2.2.2.2.2.2.1 _ (List.getElem_mem hk_lt) j2 hj2).1
          have hnr1 := (RN.hR_new_ord_clean ⟨i'.1, hi_lt⟩ (by dsimp only; wr_omega)).2.1 j1 hj1
          have hnr2 := (RN.hR_new_ord_clean ⟨k, hk_lt⟩ (by dsimp only; wr_omega)).2.1 j2 hj2
          have hj_eq : (⟨j1, hj1_m⟩ : Fin ctx.I.M_graph.m) = ⟨j2, hj2_m⟩ :=
            toGEdgeIdx_injOn ctx.I hnr1 hnr2 (hj1_eq.trans hj2_eq.symm)
          obtain ⟨_, _, huniq⟩ := RN.hR_new_rend.2.2.2.2.2.2.2.2.1 j1 hj1_m
          have hj_val : j1 = j2 := congrArg Fin.val hj_eq
          have hidx_eq := (huniq ⟨i'.1, hi_lt⟩ hj1).trans (huniq ⟨k, hk_lt⟩ (hj_val ▸ hj2)).symm
          exact Fin.ext (by simpa using congrArg Fin.val hidx_eq)
        · have hi'_c : i'.1 = ordG.length := by have := i'.2; wr_omega
          rw [Fin.getElem_fin] at hi'
          have hcen : R_G.cells[i'.1]'i'.2 = cG := by simpa [hi'_c] using hRG_cen
          rw [hcen] at hi'
          simp only [cG, LiftInputData.c_new_G, List.mem_filter, List.mem_range, Bool.not_eq_true',
            LiftInputData.inOutEdge, decide_eq_false_iff_not, not_exists, not_and] at hi'
          exact (hi'.2 (ordG[k]'hk) (List.getElem_mem hk) hec).elim
      · push Not at hex
        refine ⟨⟨ordG.length, by wr_omega⟩, ?_, ?_⟩
        · rw [Fin.getElem_fin, hRG_cen]
          simp only [cG, LiftInputData.c_new_G, List.mem_filter, List.mem_range, Bool.not_eq_true',
            LiftInputData.inOutEdge, decide_eq_false_iff_not, not_exists, not_and]
          exact ⟨he, hex⟩
        · intro i' hi'
          by_cases hi'_o : i'.1 < ordG.length
          · rw [Fin.getElem_fin, hRG_ord i'.1 hi'_o] at hi'
            exact (hex _ (List.getElem_mem hi'_o) hi').elim
          · exact Fin.ext (by dsimp only; have := i'.2; wr_omega)
    · -- Vertex coverage
      intro w hw
      by_cases hN : M_G.IsNode w
      · exact Or.inl hN
      · by_cases hO : ∃ c ∈ ordG, w ∈ c.verts
        · obtain ⟨c, hc, hwc⟩ := hO
          exact Or.inr ⟨c, List.mem_append_left _ hc, hwc⟩
        · right; refine ⟨cG, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
          apply List.mem_append_right
          simp only [List.mem_filter, List.mem_range, Bool.not_eq_true', Bool.eq_false_iff]
          exact ⟨hw, fun h => ((hinOutVert_iff w).mp h).elim hN hO⟩
    · -- Node in cell is a terminal
      intro c hc w hw hwN
      obtain ⟨u, huN, rfl⟩ := (hMG_node_iff w).mp hwN
      dsimp only [R_G, LiftInputData.R_G_algo] at hc
      rcases List.mem_append.mp hc with hord | hcen
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hord
        have hk_M : k < RN.R_new.center := RN.hord_len ▸ hk
        have hk_lt : k < RN.R_new.cells.length := by have := RN.hcells_len; wr_omega
        obtain ⟨hp_eq, hv_eq, _, _, _⟩ := RN.hord_match k hk_M
        rw [hv_eq] at hw; obtain ⟨u', hu', hu'_eq⟩ := List.mem_map.mp hw
        have hu_eq : u' = u := htoG_inj (hord_vert_nrd k hk_M u' hu') (hMI_node_nrd u huN) hu'_eq
        subst hu_eq
        rw [hp_eq]
        exact List.mem_map_of_mem (RN.hR_new_rend.2.2.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem hk_lt) u' hu' ((hMI_node_eq u').mpr huN))
      · rw [List.mem_singleton] at hcen; subst hcen
        rcases List.mem_append.mp hw with h1 | h2
        · exact h1
        · simp only [List.mem_filter, List.mem_range, Bool.not_eq_true', Bool.eq_false_iff] at h2
          exact (h2.2 ((hinOutVert_iff _).mpr (Or.inl hwN))).elim
    · -- Distinct cells only meet at nodes
      intro i j hij w hwi hwj
      by_cases hi_o : i.1 < ordG.length <;> by_cases hj_o : j.1 < ordG.length
      · rw [Fin.getElem_fin, hRG_ord i.1 hi_o] at hwi
        rw [Fin.getElem_fin, hRG_ord j.1 hj_o] at hwj
        have hi_M : i.1 < RN.R_new.center := RN.hord_len ▸ hi_o
        have hj_M : j.1 < RN.R_new.center := RN.hord_len ▸ hj_o
        have hi_lt : i.1 < RN.R_new.cells.length := by have := RN.hcells_len; wr_omega
        have hj_lt : j.1 < RN.R_new.cells.length := by have := RN.hcells_len; wr_omega
        obtain ⟨_, hv_i, _, _, _⟩ := RN.hord_match i.1 hi_M
        obtain ⟨_, hv_j, _, _, _⟩ := RN.hord_match j.1 hj_M
        rw [hv_i] at hwi; rw [hv_j] at hwj
        obtain ⟨ui, hui, rfl⟩ := List.mem_map.mp hwi
        obtain ⟨uj, huj, huj_eq⟩ := List.mem_map.mp hwj
        have hu_eq : ui = uj := htoG_inj (hord_vert_nrd i.1 hi_M ui hui) (hord_vert_nrd j.1 hj_M uj huj) huj_eq.symm
        subst hu_eq
        have huN := RN.hR_new_rend.2.2.2.2.2.2.2.2.2.2.2 ⟨i.1, hi_lt⟩ ⟨j.1, hj_lt⟩
          (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))) ui hui huj
        exact (hMG_node_iff _).mpr ⟨ui, (hMI_node_eq ui).mp huN, rfl⟩
      · have hj_c : j.1 = ordG.length := by have := j.2; wr_omega
        rw [Fin.getElem_fin, hRG_ord i.1 hi_o] at hwi
        rw [Fin.getElem_fin] at hwj
        have hcen : R_G.cells[j.1]'j.2 = cG := by simpa [hj_c] using hRG_cen
        rw [hcen] at hwj
        rcases List.mem_append.mp hwj with h1 | h2
        · change w ∈ cG.ports at h1; rw [hcG_ports] at h1
          obtain ⟨u, huD, rfl⟩ := List.mem_map.mp h1
          obtain ⟨_, happ⟩ := (RN.hR_new_rend.2.2.2.2.1 _ (List.getElem_mem RN.hR_new_cyl.1)).2.2.2
          rw [RN.hR_new_vortex_ports] at happ
          obtain ⟨r, _, pos, _, _, hlab⟩ := happ
          obtain ⟨idxD, hidxD, rfl⟩ := List.mem_iff_getElem.mp huD
          exact (hMG_node_iff _).mpr ⟨_, (hMI_node_eq _).mp ⟨_, hlab ⟨idxD, hidxD⟩⟩, rfl⟩
        · simp only [List.mem_filter, List.mem_range, Bool.not_eq_true', Bool.eq_false_iff] at h2
          exact (h2.2 ((hinOutVert_iff _).mpr (Or.inr ⟨_, List.getElem_mem hi_o, hwi⟩))).elim
      · have hi_c : i.1 = ordG.length := by have := i.2; wr_omega
        rw [Fin.getElem_fin, hRG_ord j.1 hj_o] at hwj
        rw [Fin.getElem_fin] at hwi
        have hcen : R_G.cells[i.1]'i.2 = cG := by simpa [hi_c] using hRG_cen
        rw [hcen] at hwi
        rcases List.mem_append.mp hwi with h1 | h2
        · change w ∈ cG.ports at h1; rw [hcG_ports] at h1
          obtain ⟨u, huD, rfl⟩ := List.mem_map.mp h1
          obtain ⟨_, happ⟩ := (RN.hR_new_rend.2.2.2.2.1 _ (List.getElem_mem RN.hR_new_cyl.1)).2.2.2
          rw [RN.hR_new_vortex_ports] at happ
          obtain ⟨r, _, pos, _, _, hlab⟩ := happ
          obtain ⟨idxD, hidxD, rfl⟩ := List.mem_iff_getElem.mp huD
          exact (hMG_node_iff _).mpr ⟨_, (hMI_node_eq _).mp ⟨_, hlab ⟨idxD, hidxD⟩⟩, rfl⟩
        · simp only [List.mem_filter, List.mem_range, Bool.not_eq_true', Bool.eq_false_iff] at h2
          exact (h2.2 ((hinOutVert_iff _).mpr (Or.inr ⟨_, List.getElem_mem hj_o, hwj⟩))).elim
      · have hi_c : i.1 = ordG.length := by have := i.2; wr_omega
        have hj_c : j.1 = ordG.length := by have := j.2; wr_omega
        exact (hij (Fin.ext (hi_c.trans hj_c.symm))).elim
  have hRG_cyl : R_G.IsCylindrical := by
    refine ⟨by change ordG.length < R_G.cells.length; wr_omega, fun i hi => ?_⟩
    have hi_o : i.1 < ordG.length := by have := i.2; change i.1 ≠ ordG.length at hi; wr_omega
    have hi_M : i.1 < RN.R_new.center := RN.hord_len ▸ hi_o
    have hi_lt : i.1 < RN.R_new.cells.length := by have := RN.hcells_len; wr_omega
    obtain ⟨hp_eq, _, _, _, _⟩ := RN.hord_match i.1 hi_M
    rw [Fin.getElem_fin, hRG_ord i.1 hi_o, hp_eq, List.length_map]
    exact RN.hR_new_cyl.2 ⟨i.1, hi_lt⟩ (by dsimp only; wr_omega)
  have hcG_valid : (cG.toSociety ctx.I.G).IsValid := by
    refine ⟨fun ed hed => ?_, hcG_ports_nd, hcG_ports_lt⟩
    simp only [Cell.toSociety, List.mem_map] at hed
    obtain ⟨e, he, rfl⟩ := hed
    obtain ⟨he_lt, _, _⟩ := hcG_edges_spec e he
    have he_lt' : e < ctx.I.G.edges.length := he_lt
    rw [List.getD_eq_getElem _ _ he_lt']
    exact ctx.I.hSG.1 _ (List.getElem_mem he_lt')
  exact ⟨hRG_rend, hRG_cyl, hcG_valid, hcG_ports⟩

/-! ## Section 4: Inner annulus `(M_ann, P_ann)`, `AnnulusSplit I M`, and depth bound -/

/-- Generic helper for peeling a sphere `NodeMap` via `peelToConnectedSubgraph_rot_sf` while
keeping every edge of a simple cycle `C`: `C` remains a simple cycle in `M'`, and `SameFaceSide`
across `C` is preserved as an exact `iff`. -/
private theorem peel_sameFaceSide_iff {M M' : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    (hM' : M'.IsValid) (hχ' : M'.eulerChar = 2)
    {keep : Fin M.F → Prop} (hkeep_se : ∀ a b, M.SameEdge a b → (keep a ↔ keep b))
    (e : {z : Fin M.F // keep z} ≃ Fin M'.F)
    (ht0 : ∀ z, (e.symm (M'.t0 (e z))).1 = M.t0 z.1)
    (ht2 : ∀ z, (e.symm (M'.t2 (e z))).1 = M.t2 z.1)
    (hsv : ∀ a b, M'.SameVertex (e a) (e b) ↔ M.SameVertex a.1 b.1)
    (hse : ∀ a b, M'.SameEdge (e a) (e b) ↔ M.SameEdge a.1 b.1)
    (hrot : ∀ (z : {z : Fin M.F // keep z}) (k : ℕ),
      (∀ i < k, ¬ keep ((M.t1 ∘ M.t2)^[i] (M.t1 z.1))) →
      keep ((M.t1 ∘ M.t2)^[k] (M.t1 z.1)) →
      (e.symm (M'.t1 (e z))).1 = (M.t1 ∘ M.t2)^[k] (M.t1 z.1))
    {C : List (Fin M.F)} (hC : M.toMap.IsCycle C)
    (hC_keep : ∀ c ∈ C, keep c) :
    let C' : List (Fin M'.F) := C.pmap (fun c hc => e ⟨c, hC_keep c hc⟩) (fun _ h => h)
    M'.toMap.IsCycle C' ∧
    (∀ z : Fin M'.F, M'.toMap.OnCycle C' z ↔ M.toMap.OnCycle C (e.symm z).1) ∧
    (∀ x y : Fin M'.F, M'.toMap.SameFaceSide C' x y ↔
      M.toMap.SameFaceSide C (e.symm x).1 (e.symm y).1) := by
  classical
  intro C'
  have hlen : C'.length = C.length := List.length_pmap
  have hget : ∀ (i : ℕ) (hi : i < C'.length), C'[i]'hi = e ⟨C[i]'(hlen ▸ hi), hC_keep _ (List.getElem_mem _)⟩ := fun i hi =>
    List.getElem_pmap ..
  have ht0_symm : ∀ x : Fin M'.F, (e.symm (M'.t0 x)).1 = M.t0 (e.symm x).1 := fun x => by
    have h1 := ht0 (e.symm x); rwa [Equiv.apply_symm_apply] at h1
  have ht2_symm : ∀ x : Fin M'.F, (e.symm (M'.t2 x)).1 = M.t2 (e.symm x).1 := fun x => by
    have h1 := ht2 (e.symm x); rwa [Equiv.apply_symm_apply] at h1
  have hC'_cyc : M'.toMap.IsCycle C' := by
    refine ⟨by rw [hlen]; exact hC.1, ?_, ?_, ?_⟩
    · intro i j hij
      rw [Fin.getElem_fin, Fin.getElem_fin, hget i.1 i.2, hget j.1 j.2, hsv]
      exact hC.2.1 ⟨i.1, hlen ▸ i.2⟩ ⟨j.1, hlen ▸ j.2⟩ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
    · intro i j hij
      rw [Fin.getElem_fin, Fin.getElem_fin, hget i.1 i.2, hget j.1 j.2, hse]
      exact hC.2.2.1 ⟨i.1, hlen ▸ i.2⟩ ⟨j.1, hlen ▸ j.2⟩ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
    · intro i
      have hi' : i.1 < C.length := hlen ▸ i.2
      have hnxt : (i.1 + 1) % C'.length = (i.1 + 1) % C.length := congrArg ((i.1 + 1) % ·) hlen
      have h1 : M'.t0 C'[i] = e (e.symm (M'.t0 C'[i])) := (e.apply_symm_apply _).symm
      rw [h1, hget ((i.1 + 1) % C'.length) (Nat.mod_lt _ (by rw [hlen]; exact hC.1)), hsv, ht0_symm]
      have h2 : (e.symm C'[i]).1 = C[i.1]'hi' := by rw [Fin.getElem_fin, hget i.1 i.2, Equiv.symm_apply_apply]
      rw [h2]
      simpa [Fin.getElem_fin, hnxt] using hC.2.2.2 ⟨i.1, hi'⟩
  have hon_iff : ∀ z : Fin M'.F, M'.toMap.OnCycle C' z ↔ M.toMap.OnCycle C (e.symm z).1 := fun z => by
    constructor
    · rintro ⟨c', hc', hsec⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc'
      rw [hget i hi, ← e.apply_symm_apply z, hse] at hsec
      exact ⟨C[i]'(hlen ▸ hi), List.getElem_mem _, hsec⟩
    · rintro ⟨c, hc, hsec⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      refine ⟨C'[i]'(hlen.symm ▸ hi), List.getElem_mem _, ?_⟩
      rw [hget i (hlen.symm ▸ hi), ← e.apply_symm_apply z, hse]
      exact hsec
  -- Key step: `M'.t1 x` is reached from `x` in `M` by `t1` then `(t2 ∘ t1)^[k]` crossing only `¬ keep` (hence `¬ OnCycle C`) edges!
  have ht1_side : ∀ x : Fin M'.F, M.toMap.SameFaceSide C (e.symm x).1 (e.symm (M'.t1 x)).1 := by
    intro x
    let z := e.symm x
    have hex : ∃ k : ℕ, keep ((M.t1 ∘ M.t2)^[k] (M.t1 z.1)) := by
      -- Since `keep z.1` and `(M.t1 ∘ M.t2)` is a permutation of `Fin M.F`, some positive iterate returns to `z.1`!
      let rot : Equiv.Perm (Fin M.F) :=
        { toFun := M.t1 ∘ M.t2
          invFun := M.t2 ∘ M.t1
          left_inv := fun w => by dsimp only [Function.comp_def]; rw [hM.1.t1_t1, hM.1.t2_t2]
          right_inv := fun w => by dsimp only [Function.comp_def]; rw [hM.1.t2_t2, hM.1.t1_t1] }
      obtain ⟨p, hp_pos, hp_eq⟩ : ∃ p > 0, (rot : Fin M.F → Fin M.F)^[p] (M.t1 z.1) = M.t1 z.1 := by
        exact ⟨orderOf rot, orderOf_pos rot, by
          change (rot ^ orderOf rot) (M.t1 z.1) = M.t1 z.1; rw [pow_orderOf_eq_one]; rfl⟩
      refine ⟨p - 1, ?_⟩
      have hback : (M.t1 ∘ M.t2)^[p - 1] (M.t1 z.1) = M.t2 z.1 := by
        have h1 : (M.t1 ∘ M.t2) ((M.t1 ∘ M.t2)^[p - 1] (M.t1 z.1)) = M.t1 z.1 := by
          rw [← Function.iterate_succ_apply' (M.t1 ∘ M.t2), show (p - 1).succ = p by wr_omega]; exact hp_eq
        have h2 := congrArg (M.t2 ∘ M.t1) h1
        dsimp only [Function.comp_def] at h2
        rwa [hM.1.t1_t1, hM.1.t2_t2, hM.1.t1_t1] at h2
      rw [hback]; exact (hkeep_se z.1 (M.t2 z.1) (M.sameEdge_t2 z.1)).mp z.2
    let k := Nat.find hex
    have hk_keep : keep ((M.t1 ∘ M.t2)^[k] (M.t1 z.1)) := Nat.find_spec hex
    have hk_min : ∀ i < k, ¬ keep ((M.t1 ∘ M.t2)^[i] (M.t1 z.1)) := fun i hi => Nat.find_min hex hi
    have hrot_eq : (e.symm (M'.t1 x)).1 = (M.t1 ∘ M.t2)^[k] (M.t1 z.1) := by
      have h1 := hrot z k hk_min hk_keep
      rwa [Equiv.apply_symm_apply] at h1
    rw [hrot_eq]
    have hstep0 : M.toMap.SameFaceSide C z.1 (M.t1 z.1) := .rel _ _ (Or.inl (Or.inr rfl))
    suffices hwalk : ∀ m ≤ k, M.toMap.SameFaceSide C (M.t1 z.1) ((M.t1 ∘ M.t2)^[m] (M.t1 z.1)) by
      exact .trans _ _ _ hstep0 (hwalk k (le_refl k))
    intro m hm; induction m with
    | zero => exact .refl _
    | succ m ih =>
      have hm_lt : m < k := by wr_omega
      have hnk : ¬ keep ((M.t1 ∘ M.t2)^[m] (M.t1 z.1)) := hk_min m hm_lt
      have hnon : ¬ M.toMap.OnCycle C ((M.t1 ∘ M.t2)^[m] (M.t1 z.1)) := fun ⟨c, hc, hsec⟩ =>
        hnk ((hkeep_se c _ hsec).mp (hC_keep c hc))
      rw [Function.iterate_succ_apply' (M.t1 ∘ M.t2)]
      exact .trans _ _ _ (ih (by wr_omega))
        (.trans _ _ _ (.rel _ _ (Or.inr ⟨rfl, hnon⟩)) (.rel _ _ (Or.inl (Or.inr rfl))))
  have hfwd : ∀ x y : Fin M'.F, M'.toMap.SameFaceSide C' x y →
      M.toMap.SameFaceSide C (e.symm x).1 (e.symm y).1 := by
    intro x y h
    induction h with
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    | rel a b hab =>
      rcases hab with (rfl | rfl) | ⟨rfl, hnon⟩
      · rw [ht0_symm]; exact .rel _ _ (Or.inl (Or.inl rfl))
      · exact ht1_side a
      · rw [ht2_symm]; exact .rel _ _ (Or.inr ⟨rfl, fun hon => hnon ((hon_iff a).mpr hon)⟩)
  refine ⟨hC'_cyc, hon_iff, fun x y => ⟨hfwd x y, fun hM_xy => ?_⟩⟩
  -- Converse via `cycle_two_sides`: both `M` and `M'` have exactly 2 sides of `C` / `C'`, separated by `c₀` and `t2 c₀`!
  have hc0_M : C[0]'hC.1 ∈ C := List.getElem_mem hC.1
  have hc0_M' : C'[0]'(by rw [hlen]; exact hC.1) ∈ C' := List.getElem_mem _
  have hget0 : (e.symm (C'[0]'(by rw [hlen]; exact hC.1))).1 = C[0]'hC.1 := by
    rw [hget 0 (by rw [hlen]; exact hC.1), Equiv.symm_apply_apply]
  have hget0_t2 : (e.symm (M'.t2 (C'[0]'(by rw [hlen]; exact hC.1)))).1 = M.t2 (C[0]'hC.1) := by
    rw [ht2_symm, hget0]
  have hsep_M := (M.toMap.cycle_two_sides hM.1 hχ hC).2.1 _ hc0_M
  have htwo_M' := (M'.toMap.cycle_two_sides hM'.1 hχ' hC'_cyc).2.2 _ hc0_M'
  rcases htwo_M' x with hx1 | hx2 <;> rcases htwo_M' y with hy1 | hy2
  · exact Relation.EqvGen.trans _ _ _ hx1 hy1.symm
  · exfalso
    have hbad : M.toMap.SameFaceSide C (e.symm (C'[0]'(by rw [hlen]; exact hC.1))).1
        (e.symm (M'.t2 (C'[0]'(by rw [hlen]; exact hC.1)))).1 :=
      Relation.EqvGen.trans _ _ _ (hfwd _ _ hx1).symm (Relation.EqvGen.trans _ _ _ hM_xy (hfwd _ _ hy2))
    rw [hget0, hget0_t2] at hbad; exact hsep_M hbad
  · exfalso
    have hbad : M.toMap.SameFaceSide C (e.symm (C'[0]'(by rw [hlen]; exact hC.1))).1
        (e.symm (M'.t2 (C'[0]'(by rw [hlen]; exact hC.1)))).1 :=
      Relation.EqvGen.trans _ _ _ (hfwd _ _ hy1).symm (Relation.EqvGen.trans _ _ _ hM_xy.symm (hfwd _ _ hx2))
    rw [hget0, hget0_t2] at hbad; exact hsep_M hbad
  · exact Relation.EqvGen.trans _ _ _ hx2 hy2.symm

/-- Rotation-based face-mark preservation across `peelToConnectedSubgraph_rot_sf`: if `a` is kept,
`M.SameFace a w`, and `w`'s vertex has at least one kept flag, then there is a kept flag `w'` at the
same vertex as `w` (hence `M.lab w' = M.lab w`) with `M'.SameFace (e ⟨a, ha⟩) (e ⟨w', hw'⟩)`. -/
private theorem peel_sameFace_of_rot {M M' : NodeMap} (hM : M.IsValid)
    {keep : Fin M.F → Prop} (hkeep_se : ∀ a b, M.SameEdge a b → (keep a ↔ keep b))
    (e : {z : Fin M.F // keep z} ≃ Fin M'.F)
    (hsf_off : ∀ a b : {z : Fin M.F // keep z},
      Relation.EqvGen (M.toMap.faceStepOff keep) a.1 b.1 → M'.SameFace (e a) (e b))
    {a w : Fin M.F} (ha : keep a) (hsf : M.SameFace a w)
    (hvert_keep : ∃ u : Fin M.F, M.SameVertex w u ∧ keep u) :
    ∃ w' : Fin M.F, ∃ hw' : keep w', M.SameVertex w w' ∧ M'.SameFace (e ⟨a, ha⟩) (e ⟨w', hw'⟩) := by
  classical
  -- Every vertex `u` with `M.SameVertex w u` is `(M.t1 ∘ M.t2)^[k] w` or `M.t2 ((M.t1 ∘ M.t2)^[k] w)`!
  have hex : ∃ k : ℕ, keep ((M.t1 ∘ M.t2)^[k] w) := by
    obtain ⟨u, hwu, hku⟩ := hvert_keep
    let rot : Equiv.Perm (Fin M.F) :=
      { toFun := M.t1 ∘ M.t2
        invFun := M.t2 ∘ M.t1
        left_inv := fun z => by dsimp only [Function.comp_def]; rw [hM.1.t1_t1, hM.1.t2_t2]
        right_inv := fun z => by dsimp only [Function.comp_def]; rw [hM.1.t2_t2, hM.1.t1_t1] }
    let ord := orderOf rot
    have hord_pos : 0 < ord := orderOf_pos rot
    have hper : ∀ z : Fin M.F, (M.t1 ∘ M.t2)^[ord] z = z := fun z => by
      change (rot ^ ord) z = z; rw [pow_orderOf_eq_one]; rfl
    let S : Fin M.F → Prop := fun x => ∃ k : ℕ, x = (M.t1 ∘ M.t2)^[k] w ∨ x = M.t2 ((M.t1 ∘ M.t2)^[k] w)
    have hS_t2 : ∀ x, S x → S (M.t2 x) := by
      rintro x ⟨k, rfl | rfl⟩
      · exact ⟨k, Or.inr rfl⟩
      · exact ⟨k, Or.inl (hM.1.t2_t2 _)⟩
    have hS_t1 : ∀ x, S x → S (M.t1 x) := by
      rintro x ⟨k, rfl | rfl⟩
      · refine ⟨k + ord - 1, Or.inr ?_⟩
        have hstep : (M.t1 ∘ M.t2) ((M.t1 ∘ M.t2)^[k + ord - 1] w) = (M.t1 ∘ M.t2)^[k] w := by
          rw [← Function.iterate_succ_apply' (M.t1 ∘ M.t2), show (k + ord - 1).succ = ord + k by wr_omega,
            Function.iterate_add_apply, hper]
        have := congrArg M.t1 hstep
        dsimp only [Function.comp_def] at this
        rw [hM.1.t1_t1] at this; exact this.symm
      · exact ⟨k + 1, Or.inl (Function.iterate_succ_apply' (M.t1 ∘ M.t2) k w).symm⟩
    have hS_closed : ∀ a b, Relation.EqvGen M.vStep a b → (S a ↔ S b) := by
      intro a b h
      induction h with
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      | rel x y hxy =>
        rcases hxy with rfl | rfl
        · exact ⟨hS_t1 x, fun h => hM.1.t1_t1 x ▸ hS_t1 (M.t1 x) h⟩
        · exact ⟨hS_t2 x, fun h => hM.1.t2_t2 x ▸ hS_t2 (M.t2 x) h⟩
    have huS : S u := (hS_closed w u (Map.sameVertex_iff_eqvGen.mp hwu)).mp ⟨0, Or.inl rfl⟩
    obtain ⟨k, rfl | rfl⟩ := huS
    · exact ⟨k, hku⟩
    · exact ⟨k, (hkeep_se _ _ (M.sameEdge_t2 _)).mpr hku⟩
  let k := Nat.find hex
  have hk : keep ((M.t1 ∘ M.t2)^[k] w) := Nat.find_spec hex
  have hmin : ∀ i < k, ¬ keep ((M.t1 ∘ M.t2)^[i] w) := fun i hi => Nat.find_min hex hi
  have hsv_walk : ∀ m, M.SameVertex w ((M.t1 ∘ M.t2)^[m] w) := fun m => by
    induction m with
    | zero => exact M.sameVertex_refl w
    | succ m ih =>
      rw [Function.iterate_succ_apply' (M.t1 ∘ M.t2)]
      exact ih.trans ((M.sameVertex_t2 _).trans (M.sameVertex_t1 _))
  have hstep_walk : ∀ m ≤ k, Relation.EqvGen (M.toMap.faceStepOff keep) w ((M.t1 ∘ M.t2)^[m] w) := fun m hm => by
    induction m with
    | zero => exact .refl _
    | succ m ih =>
      rw [Function.iterate_succ_apply' (M.t1 ∘ M.t2)]
      exact .trans _ _ _ (ih (by wr_omega))
        (.trans _ _ _ (.rel _ _ (Or.inr ⟨rfl, hmin m (by wr_omega)⟩)) (.rel _ _ (Or.inl (Or.inr rfl))))
  have hoff_aw : Relation.EqvGen (M.toMap.faceStepOff keep) a w :=
    (Map.sameFace_iff_eqvGen.mp hsf).mono fun _ _ h => Or.inl h
  exact ⟨(M.t1 ∘ M.t2)^[k] w, hk, hsv_walk k,
    hsf_off ⟨a, ha⟩ ⟨_, hk⟩ (Relation.EqvGen.trans _ _ _ hoff_aw (hstep_walk k (le_refl k)))⟩

/-- Every `(setTorso I.G_cap B_I)`-adjacency is realized by a non-`f_out` edge of `M_cap_I`. -/
private theorem torso_adj_nonFOut_in_Rcap (ctx : Phase4Ctx) {u v : ℕ}
    (hadj : (setTorso ctx.I.G_cap ctx.B_I).Adj u v) :
    ∃ z : Fin ctx.A.F,
      ctx.A.lab z = some (ctx.D.psiToAlgo ctx.hD u) ∧
      ctx.A.lab (ctx.A.t0 z) = some (ctx.D.psiToAlgo ctx.hD v) ∧
      ∀ i : Fin ctx.D.Ω.length, ¬ ctx.A.SameEdge z (ctx.A.faceStep^[i.1] ctx.f_out) := by
  classical
  have huB : u ∈ ctx.B_I := hadj.2.1
  have hvB : v ∈ ctx.B_I := hadj.2.2.1
  let ua := ctx.D.psiToAlgo ctx.hD u
  let va := ctx.D.psiToAlgo ctx.hD v
  have huaB : ua ∈ ctx.B_cap := (ctx.hinv_BI u huB).1
  have hvaB : va ∈ ctx.B_cap := (ctx.hinv_BI v hvB).1
  have htor_a : (setTorso ctx.D.G_cap_algo ctx.B_cap).Adj ua va :=
    (ctx.htorso_iff u huB v hvB).mpr hadj
  obtain ⟨hfo, hfo_len, hfo_lab⟩ := ctx.hDM.2.1
  have hfo_t0 : ∀ i : Fin ctx.D.Ω.length,
      ctx.A.lab (ctx.A.t0 (ctx.A.faceStep^[i.1] ctx.f_out)) =
        some (ctx.D.Ω[(i.1 + 1) % ctx.D.Ω.length]'(Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega))) := fun i => by
    have hmod := ctx.A.toMap.faceStep_iterate_mod_faceLength ctx.f_out (i.1 + 1)
    rw [show ctx.A.faceLength ctx.f_out = ctx.D.Ω.length from hfo_len] at hmod
    have h1 : ctx.A.lab (ctx.A.faceStep^[(i.1 + 1) % ctx.D.Ω.length] ctx.f_out) =
        some (ctx.D.Ω[(i.1 + 1) % ctx.D.Ω.length]'(Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega))) :=
      hfo_lab ⟨(i.1 + 1) % ctx.D.Ω.length, Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega)⟩
    rw [hmod, Function.iterate_succ_apply' ctx.A.faceStep] at h1
    exact ((ctx.hAv.2.1 _).1).symm.trans h1
  by_cases hcons : ConsecutiveOnSites ctx.D.Ω ua va
  · -- `ua, va` are consecutive on `Ω`, so `ΩRimEdges` puts an explicit edge `(ua, va)` (or `(va, ua)`) in `G_cap_algo`!
    -- That edge sits in a `2`-terminal digon cell `c` of `R_cap`, whose two distinct edges cannot
    -- both lie on `f_out`!
    obtain ⟨t, ht⟩ := hcons
    let nxt := ctx.D.Ω[(t.1 + 1) % ctx.D.Ω.length]'(Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega))
    have hed_mem : (ctx.D.Ω[t], nxt) ∈ ctx.D.G_cap_algo.edges := by
      change (ctx.D.Ω[t], nxt) ∈ ctx.D.capEdgesTagged.map Prod.fst
      rw [List.mem_map]
      refine ⟨((ctx.D.Ω[t], nxt), 3, 0), List.mem_append_right _ (List.mem_map.mpr ⟨(ctx.D.Ω[t], nxt), ?_, rfl⟩), rfl⟩
      unfold LiftInputData.capAuxEdges
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      rw [List.mem_map]
      refine ⟨t.1, List.mem_range.mpr t.2, ?_⟩
      rw [List.getD_eq_getElem _ _ t.2, List.getD_eq_getElem _ _ (Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega))]; rfl
    obtain ⟨e, he_lt, hget_e⟩ := List.mem_iff_getElem.mp hed_mem
    obtain ⟨c_idx, he_in, _⟩ := ctx.hR_rend.2.2.2.2.2.2.2.2.1 e he_lt
    have hc_mem := List.getElem_mem c_idx.2
    let c := ctx.R_cap.cells[c_idx]
    obtain ⟨_, hv1, hv2⟩ := ctx.hR_rend.2.2.2.2.2.2.2.1 c hc_mem e he_in
    have h1_c : ctx.D.Ω[t] ∈ c.verts := by change (ctx.D.G_cap_algo.edges[e]'he_lt).1 ∈ _ at hv1; rwa [hget_e] at hv1
    have h2_c : nxt ∈ c.verts := by change (ctx.D.G_cap_algo.edges[e]'he_lt).2 ∈ _ at hv2; rwa [hget_e] at hv2
    have hua_p : ua ∈ c.ports := by
      rcases ht with ⟨h1', _⟩ | ⟨h1', _⟩
      · exact ctx.hR_rend.2.2.2.2.2.2.2.2.2.2.1 c hc_mem _ (h1'.symm ▸ h1_c) ((ctx.hDCS.1 _).mpr huaB)
      · exact ctx.hR_rend.2.2.2.2.2.2.2.2.2.2.1 c hc_mem _ (h1'.symm ▸ h2_c) ((ctx.hDCS.1 _).mpr huaB)
    have hva_p : va ∈ c.ports := by
      rcases ht with ⟨_, h2'⟩ | ⟨_, h2'⟩
      · exact ctx.hR_rend.2.2.2.2.2.2.2.2.2.2.1 c hc_mem _ (h2'.symm ▸ h2_c) ((ctx.hDCS.1 _).mpr hvaB)
      · exact ctx.hR_rend.2.2.2.2.2.2.2.2.2.2.1 c hc_mem _ (h2'.symm ▸ h1_c) ((ctx.hDCS.1 _).mpr hvaB)
    have hlen2 : c.ports.length = 2 := by
      -- `c` owns a `B_cap`-`B_cap` edge, so by `DiskCellStructure`, `c` is `IsTrueAdjCell` with `ports = {ua, va}`!
      rcases ctx.hDCS.2.1 c hc_mem with ⟨N, _, hc_grp⟩ | ⟨e0, _, hc_adj⟩
      · exfalso
        have hnot1 : ¬ (ctx.D.G_cap_algo.edge ⟨e, he_lt⟩).1 ∉ ctx.B_cap := by
          intro h; apply h; change (ctx.D.G_cap_algo.edges[e]'he_lt).1 ∈ _; rw [hget_e]
          rcases ht with ⟨h1', _⟩ | ⟨_, h2'⟩
          · exact h1' ▸ huaB
          · exact h2' ▸ hvaB
        have hnot2 : ¬ (ctx.D.G_cap_algo.edge ⟨e, he_lt⟩).2 ∉ ctx.B_cap := by
          intro h; apply h; change (ctx.D.G_cap_algo.edges[e]'he_lt).2 ∈ _; rw [hget_e]
          dsimp only [nxt]
          rcases ht with ⟨_, h2'⟩ | ⟨h1', _⟩
          · rw [← h2']; exact hvaB
          · rw [← h1']; exact huaB
        obtain ⟨_, hmem_g⟩ := (hc_grp.2.2 e).mp he_in
        rcases hmem_g with h | h
        · exact hnot1 h.1
        · exact hnot2 h.1
      · have hsub : c.ports.toFinset ⊆ {ua, va} := by
          have he0_eq : e0 = s(ua, va) := by
            obtain ⟨_, hmem_e⟩ := (hc_adj.2.2 e).mp he_in
            change s((ctx.D.G_cap_algo.edges[e]'he_lt).1, (ctx.D.G_cap_algo.edges[e]'he_lt).2) = e0 at hmem_e
            rw [hget_e] at hmem_e
            rcases ht with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · rw [h1', h2']; exact hmem_e.symm
            · rw [h1', h2']; exact hmem_e.symm.trans Sym2.eq_swap
          intro x hx; rw [List.mem_toFinset] at hx
          have := (hc_adj.1 x).mp hx; rw [he0_eq, Sym2.mem_iff] at this; simpa using this
        have hsup : ({ua, va} : Finset ℕ) ⊆ c.ports.toFinset := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [List.mem_toFinset]; rcases hx with rfl | rfl; exact hua_p; exact hva_p
        have hnd := (ctx.hR_rend.2.2.2.2.1 c hc_mem).1
        rw [← List.toFinset_card_of_nodup hnd, Finset.Subset.antisymm hsub hsup, Finset.card_pair htor_a.ne]
    obtain ⟨hcf, r, hsf, pos, hsm, hlt, hlab⟩ := (ctx.hR_rend.2.2.2.2.1 c hc_mem).2.2.2
    have hfl2 : ctx.A.faceLength ⟨c.face, hcf⟩ = 2 := (ctx.hDM.2.2.2 c hc_mem hcf).2 hlen2
    have hfl_r : ctx.A.faceLength r = 2 := (ctx.hAv.1.faceLength_eq_of_sameFace hsf).trans hfl2
    have hp0 : pos ⟨0, by wr_omega⟩ = 0 := by
      have h01 := hsm (show (⟨0, by wr_omega⟩ : Fin c.ports.length) < ⟨1, by wr_omega⟩ from Nat.zero_lt_one)
      have h1 := hlt ⟨1, by wr_omega⟩; rw [hfl_r] at h1; wr_omega
    have hp1 : pos ⟨1, by wr_omega⟩ = 1 := by
      have h01 := hsm (show (⟨0, by wr_omega⟩ : Fin c.ports.length) < ⟨1, by wr_omega⟩ from Nat.zero_lt_one)
      have h1 := hlt ⟨1, by wr_omega⟩; rw [hfl_r] at h1; wr_omega
    have hlab0 : ctx.A.lab r = some (c.ports[0]'(by wr_omega)) := by simpa [hp0] using hlab ⟨0, by wr_omega⟩
    have hlab1 : ctx.A.lab (ctx.A.faceStep r) = some (c.ports[1]'(by wr_omega)) := by simpa [hp1] using hlab ⟨1, by wr_omega⟩
    have ht0_r : ctx.A.lab (ctx.A.t0 r) = some (c.ports[1]'(by wr_omega)) := ((ctx.hAv.2.1 _).1).symm.trans hlab1
    have ht0_t1r : ctx.A.lab (ctx.A.t0 (ctx.A.t1 r)) = some (c.ports[1]'(by wr_omega)) := by
      have hper : ctx.A.faceStep (ctx.A.faceStep r) = r := by
        have := ctx.A.faceStep_iterate_faceLength r; rw [hfl_r] at this; exact this
      have hEq : ctx.A.t0 (ctx.A.t1 r) = ctx.A.faceStep r := by
        have h1 : ctx.A.t1 (ctx.A.t0 (ctx.A.faceStep r)) = r := hper
        have h2 := congrArg ctx.A.t1 h1; rw [ctx.hAv.1.t1_t1] at h2
        have h3 := congrArg ctx.A.t0 h2; rw [ctx.hAv.1.t0_t0] at h3; exact h3.symm
      rw [hEq]; exact hlab1
    -- Pick oriented flag `x` with `lab x = some ua`, `lab (t0 x) = some va`, `lab (t1 x) = some ua`, `lab (t0 (t1 x)) = some va`!
    have hex_pair : ∃ x : Fin ctx.A.F,
        ctx.A.SameFace ⟨c.face, hcf⟩ x ∧
        ctx.A.lab x = some ua ∧ ctx.A.lab (ctx.A.t0 x) = some va ∧
        ctx.A.lab (ctx.A.t1 x) = some ua ∧ ctx.A.lab (ctx.A.t0 (ctx.A.t1 x)) = some va := by
      have hc01 : (c.ports[0]'(by wr_omega) = ua ∧ c.ports[1]'(by wr_omega) = va) ∨
          (c.ports[0]'(by wr_omega) = va ∧ c.ports[1]'(by wr_omega) = ua) := by
        obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen2
        rw [hab] at hua_p hva_p
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hua_p hva_p
        have h0 : c.ports[0]'(by wr_omega) = a := by simp [hab]
        have h1 : c.ports[1]'(by wr_omega) = b := by simp [hab]
        rw [h0, h1]
        rcases hua_p with h1' | h1' <;> rcases hva_p with h2' | h2'
        · exact (htor_a.ne (h1'.trans h2'.symm)).elim
        · exact Or.inl ⟨h1'.symm, h2'.symm⟩
        · exact Or.inr ⟨h2'.symm, h1'.symm⟩
        · exact (htor_a.ne (h1'.trans h2'.symm)).elim
      rcases hc01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact ⟨r, hsf, hlab0.trans (congrArg some h0), ht0_r.trans (congrArg some h1),
          ((ctx.hAv.2.1 r).1).trans (hlab0.trans (congrArg some h0)), ht0_t1r.trans (congrArg some h1)⟩
      · refine ⟨ctx.A.t0 r, hsf.trans (ctx.A.sameFace_t0 r), ht0_r.trans (congrArg some h1),
          by rw [ctx.hAv.1.t0_t0]; exact hlab0.trans (congrArg some h0),
          ((ctx.hAv.2.1 _).1).trans (ht0_r.trans (congrArg some h1)), ?_⟩
        -- `t0 (t1 (t0 r)) = t0 (faceStep r) = t1 r`!
        have hper : ctx.A.faceStep (ctx.A.faceStep r) = r := by
          have := ctx.A.faceStep_iterate_faceLength r; rw [hfl_r] at this; exact this
        have hEq : ctx.A.t0 (ctx.A.t1 (ctx.A.t0 r)) = ctx.A.t1 r := by
          have h1' : ctx.A.t1 (ctx.A.t0 (ctx.A.faceStep r)) = r := hper
          have h2' := congrArg ctx.A.t1 h1'; rwa [ctx.hAv.1.t1_t1] at h2'
        rw [hEq]; exact ((ctx.hAv.2.1 r).1).trans (hlab0.trans (congrArg some h0))
    obtain ⟨x, hsf_cx, hx_u, hx_v, ht1_u, ht1_v⟩ := hex_pair
    -- At most one of `x, t1 x` can be `SameEdge` to an edge of `f_out` (since `4 ≤ |Ω|` and `Ω.Nodup`)!
    by_cases hx_out : ∃ i : Fin ctx.D.Ω.length, ctx.A.SameEdge x (ctx.A.faceStep^[i.1] ctx.f_out)
    · refine ⟨ctx.A.t1 x, ht1_u, ht1_v, fun j hj => ?_⟩
      obtain ⟨i, hi⟩ := hx_out
      have hne_se : ¬ ctx.A.SameEdge x (ctx.A.t1 x) := by
        intro hse
        rcases (ctx.A.sameEdge_iff ctx.hAv.1).mp hse with h | h | h | h
        · exact ctx.hAv.1.t1_ne x h
        · exact htor_a.ne (Option.some.inj ((ht1_u.symm.trans (congrArg ctx.A.lab h)).trans hx_v))
        · -- `t1 x = t2 x` means `SameFace x (t2 x)`, so ALL flags of `x`'s edge lie in `c.face`, contradicting `hi`!
          have hsf_t2 : ctx.A.SameFace x (ctx.A.t2 x) := h.symm ▸ ctx.A.sameFace_t1 x
          have hsf_out : ctx.A.SameFace ⟨c.face, hcf⟩ ctx.f_out := by
            have hsf_i : ctx.A.SameFace ctx.f_out (ctx.A.faceStep^[i.1] ctx.f_out) :=
              ctx.A.sameFace_faceStep_iterate ctx.f_out i.1
            have hsf_xi : ctx.A.SameFace x (ctx.A.faceStep^[i.1] ctx.f_out) := by
              rcases (ctx.A.sameEdge_iff ctx.hAv.1).mp hi with h1 | h1 | h1 | h1
              · rw [h1]; exact ctx.A.sameFace_refl x
              · rw [h1]; exact ctx.A.sameFace_t0 x
              · rw [h1]; exact hsf_t2
              · rw [h1]; exact hsf_t2.trans (ctx.A.sameFace_t0 _)
            exact hsf_cx.trans (hsf_xi.trans hsf_i.symm)
          exact ctx.hR_rend.2.2.2.2.2.1 c hc_mem hcf ctx.f_out.2 hsf_out
        · have hEq : ctx.A.t2 (ctx.A.t1 x) = ctx.A.t0 x := by
            rw [h, ctx.hAv.1.t0_t2, ctx.hAv.1.t2_t2]
          have hlu : ctx.A.lab (ctx.A.t0 x) = some ua := by
            rw [← hEq, (ctx.hAv.2.1 _).2]; exact ht1_u
          exact htor_a.ne (Option.some.inj (hlu.symm.trans hx_v))
      have hend_same : ∀ (y : Fin ctx.A.F) (k : Fin ctx.D.Ω.length),
          ctx.A.lab y = some ua → ctx.A.lab (ctx.A.t0 y) = some va →
          ctx.A.SameEdge y (ctx.A.faceStep^[k.1] ctx.f_out) →
          (ctx.D.Ω[k] = ua ∧ ctx.D.Ω[(k.1 + 1) % ctx.D.Ω.length]'(Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega)) = va) ∨
          (ctx.D.Ω[k] = va ∧ ctx.D.Ω[(k.1 + 1) % ctx.D.Ω.length]'(Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega)) = ua) := by
        intro y k hyu hyv hse
        have hlk : ctx.A.lab (ctx.A.faceStep^[k.1] ctx.f_out) = some ctx.D.Ω[k] := hfo_lab k
        have hln : ctx.A.lab (ctx.A.t0 (ctx.A.faceStep^[k.1] ctx.f_out)) =
            some (ctx.D.Ω[(k.1 + 1) % ctx.D.Ω.length]'(Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega))) := hfo_t0 k
        rcases (ctx.A.sameEdge_iff ctx.hAv.1).mp hse with h | h | h | h
        · left; rw [h] at hlk hln; exact ⟨Option.some.inj (hlk.symm.trans hyu), Option.some.inj (hln.symm.trans hyv)⟩
        · right; rw [h] at hlk hln; rw [ctx.hAv.1.t0_t0] at hln
          exact ⟨Option.some.inj (hlk.symm.trans hyv), Option.some.inj (hln.symm.trans hyu)⟩
        · left; rw [h, (ctx.hAv.2.1 _).2] at hlk
          rw [h, ctx.hAv.1.t0_t2, (ctx.hAv.2.1 _).2] at hln
          exact ⟨Option.some.inj (hlk.symm.trans hyu), Option.some.inj (hln.symm.trans hyv)⟩
        · right; rw [h, ctx.hAv.1.t0_t2, (ctx.hAv.2.1 _).2] at hlk
          rw [h, ctx.hAv.1.t0_t0, (ctx.hAv.2.1 _).2] at hln
          exact ⟨Option.some.inj (hlk.symm.trans hyv), Option.some.inj (hln.symm.trans hyu)⟩
      have hΩ_nd := ctx.hD.1.2.1; have hΩ4 := ctx.hΩ4
      have hij : i = j := by
        rcases hend_same x i hx_u hx_v hi with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩ <;>
          rcases hend_same (ctx.A.t1 x) j ht1_u ht1_v hj with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
        · exact Fin.ext ((List.Nodup.getElem_inj_iff hΩ_nd).mp (hi1.trans hj1.symm))
        · have h1 := (List.Nodup.getElem_inj_iff hΩ_nd).mp (hi1.trans hj2.symm)
          have h2 := (List.Nodup.getElem_inj_iff hΩ_nd).mp (hi2.trans hj1.symm)
          -- `(j + 1) % L = i` and `(i + 1) % L = j` contradicts `4 ≤ L`!
          have hmod : (i.1 + 2) % ctx.D.Ω.length = i.1 := by
            have := congrArg (fun m => (m + 1) % ctx.D.Ω.length) h2
            rw [Nat.mod_add_mod] at this
            exact (by simpa [Nat.add_assoc] using this.trans h1.symm)
          have : i.1 < ctx.D.Ω.length := i.2
          by_cases hlt2 : i.1 + 2 < ctx.D.Ω.length
          · rw [Nat.mod_eq_of_lt hlt2] at hmod; wr_omega
          · rw [show i.1 + 2 = (i.1 + 2 - ctx.D.Ω.length) + ctx.D.Ω.length by wr_omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)] at hmod; wr_omega
        · have h1 := (List.Nodup.getElem_inj_iff hΩ_nd).mp (hi1.trans hj2.symm)
          have h2 := (List.Nodup.getElem_inj_iff hΩ_nd).mp (hi2.trans hj1.symm)
          have hmod : (i.1 + 2) % ctx.D.Ω.length = i.1 := by
            have := congrArg (fun m => (m + 1) % ctx.D.Ω.length) h2
            rw [Nat.mod_add_mod] at this
            exact (by simpa [Nat.add_assoc] using this.trans h1.symm)
          have : i.1 < ctx.D.Ω.length := i.2
          by_cases hlt2 : i.1 + 2 < ctx.D.Ω.length
          · rw [Nat.mod_eq_of_lt hlt2] at hmod; wr_omega
          · rw [show i.1 + 2 = (i.1 + 2 - ctx.D.Ω.length) + ctx.D.Ω.length by wr_omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)] at hmod; wr_omega
        · exact Fin.ext ((List.Nodup.getElem_inj_iff hΩ_nd).mp (hi1.trans hj1.symm))
      exact hne_se (hi.trans (hij ▸ hj.symm))
    · push Not at hx_out
      exact ⟨x, hx_u, hx_v, hx_out⟩
  · -- `¬ ConsecutiveOnSites D.Ω ua va`: ANY edge joining `ua` and `va` in `R_cap.map` cannot lie on `f_out`!
    obtain ⟨z, hzu, hzv⟩ := ctx.D.edge_of_torso_in_Rcap ctx.hD ctx.hBG ctx.hR_rend ctx.hDCS ctx.hDM htor_a
    refine ⟨z, hzu, hzv, fun i hse => hcons ⟨i, ?_⟩⟩
    have hli : ctx.A.lab (ctx.A.faceStep^[i.1] ctx.f_out) = some ctx.D.Ω[i] := hfo_lab i
    have hln : ctx.A.lab (ctx.A.t0 (ctx.A.faceStep^[i.1] ctx.f_out)) =
        some (ctx.D.Ω[(i.1 + 1) % ctx.D.Ω.length]'(Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega))) := hfo_t0 i
    rcases (ctx.A.sameEdge_iff ctx.hAv.1).mp hse with h | h | h | h
    · left; rw [h] at hli hln; exact ⟨Option.some.inj (hzu.symm.trans hli), Option.some.inj (hzv.symm.trans hln)⟩
    · right; rw [h] at hli hln; rw [ctx.hAv.1.t0_t0] at hln
      exact ⟨Option.some.inj (hzu.symm.trans hln), Option.some.inj (hzv.symm.trans hli)⟩
    · left; rw [h, (ctx.hAv.2.1 _).2] at hli
      rw [h, ctx.hAv.1.t0_t2, (ctx.hAv.2.1 _).2] at hln
      exact ⟨Option.some.inj (hzu.symm.trans hli), Option.some.inj (hzv.symm.trans hln)⟩
    · right; rw [h, ctx.hAv.1.t0_t2, (ctx.hAv.2.1 _).2] at hli
      rw [h, ctx.hAv.1.t0_t0, (ctx.hAv.2.1 _).2] at hln
      exact ⟨Option.some.inj (hzu.symm.trans hln), Option.some.inj (hzv.symm.trans hli)⟩

private noncomputable abbrev M_cap (ctx : Phase4Ctx) : NodeMap :=
  ctx.A.relabel (ctx.D.psiFromAlgo ctx.hD)

private abbrev onFOut (ctx : Phase4Ctx) (z : Fin ctx.M_cap.F) : Prop :=
  ∃ i : Fin ctx.I.Ω.length, ctx.M_cap.SameEdge z (ctx.M_cap.faceStep^[i.1] ctx.f_out)

private noncomputable abbrev endsOf (ctx : Phase4Ctx) (z : Fin ctx.M_cap.F) : Sym2 ℕ :=
  s(ctx.D.psiFromAlgo ctx.hD (LiftInputData.flagLab ctx.R_cap z),
    ctx.D.psiFromAlgo ctx.hD (LiftInputData.flagLab ctx.R_cap (ctx.M_cap.t0 z)))

private abbrev isNonLoop (ctx : Phase4Ctx) (z : Fin ctx.M_cap.F) : Prop :=
  ctx.D.psiFromAlgo ctx.hD (LiftInputData.flagLab ctx.R_cap z) ≠
  ctx.D.psiFromAlgo ctx.hD (LiftInputData.flagLab ctx.R_cap (ctx.M_cap.t0 z))

private abbrev sideInEdge (ctx : Phase4Ctx) (z : Fin ctx.M_cap.F) : Prop :=
  ctx.M_cap.toMap.SameFaceSide ctx.C_D ctx.f_in z ∨
  ctx.M_cap.toMap.SameFaceSide ctx.C_D ctx.f_in (ctx.M_cap.t2 z)

private abbrev keepC' (ctx : Phase4Ctx) (M : NodeMap) (z : Fin M.F) : Prop :=
  (∀ v ∈ ctx.I.C', M.lab z ≠ some v) ∧ (∀ v ∈ ctx.I.C', M.lab (M.t0 z) ≠ some v)

private lemma mem_C'D (ctx : Phase4Ctx) (v : ℕ) :
    v ∈ ctx.D.C' ↔ ctx.D.J.n ≤ v ∧ v < ctx.D.J.n + ctx.D.mC := by
  simp only [LiftInputData.C', List.mem_map, List.mem_range]
  constructor
  · rintro ⟨r, hr, rfl⟩; wr_omega
  · rintro ⟨h1, h2⟩; exact ⟨v - ctx.D.J.n, by wr_omega, by wr_omega⟩

private lemma mark_algo_of_mark (ctx : Phase4Ctx) (m : ℕ) (hmV : m ∈ ctx.M_cyl.V_ext)
    (hm : IsMark ctx.I ctx.M_cyl m) :
    ctx.D.isMarkAlgo ctx.R_cap (ctx.D.psiToAlgo ctx.hD m) = true := by
  have hmB : m ∈ ctx.B_I := ctx.hM_cyl_B ▸ (Finset.mem_sdiff.mp hmV).1
  have hmaB := (ctx.hinv_BI m hmB).1
  have hma_notC' : ctx.D.psiToAlgo ctx.hD m ∉ ctx.D.C' := fun hC' => by
    have hlt : ctx.D.psiToAlgo ctx.hD m < ctx.D.baseG := by
      rw [ctx.mem_C'D] at hC'; unfold LiftInputData.baseG; wr_omega
    have hmeq : m = ctx.D.psiToAlgo ctx.hD m :=
      (ctx.hinv_BI m hmB).2.symm.trans (ctx.D.psiFromAlgo_of_lt_baseG ctx.hD hlt)
    exact (ctx.M_cyl.hV_ext_non_dummy m hmV).1 (by rw [hmeq, ← ctx.D.C'_eq ctx.hD]; exact hC')
  exact (ctx.D.isMarkAlgo_iff ctx.hD ctx.hBG ctx.hR_rend ctx.hDCS ctx.M_cyl ctx.hM_cyl_B ctx.hM_cyl_cells hmaB hma_notC').mpr
    (by rw [(ctx.hinv_BI m hmB).2]; exact hm)

private lemma mark_of_mark_algo (ctx : Phase4Ctx) (v : ℕ) (hvB : v ∈ ctx.B_cap)
    (hm : ctx.D.isMarkAlgo ctx.R_cap v = true) :
    ctx.D.psiFromAlgo ctx.hD v ∈ ctx.M_cyl.V_ext ∧ IsMark ctx.I ctx.M_cyl (ctx.D.psiFromAlgo ctx.hD v) := by
  classical
  obtain ⟨_, hC4⟩ := ctx.I.four_le_Ω_and_C
  have hC_sub : ∀ u ∈ ctx.I.C, u ∈ ctx.B_I := fun u hu => ctx.hM_cyl_B ▸ ctx.M_cyl.hC_sub u hu
  have hC'_sub : ∀ u ∈ ctx.I.C', u ∈ ctx.B_I := fun u hu => ctx.hM_cyl_B ▸ ctx.M_cyl.hC'_sub u hu
  have hmem_C'D := ctx.mem_C'D
  have hv_notC' : v ∉ ctx.D.C' := by
    intro hvC'
    have hv_rng := (hmem_C'D v).mp hvC'
    have hC'_nbr_B : ∀ w, ctx.D.G_cap_algo.adj.Adj v w → w ∈ ctx.B_cap := by
      intro w hvw
      have hw_act := (ctx.D.G_cap_algo_adj_active ctx.hD hvw).2
      have hIadj := ctx.D.G_cap_algo_adj_psiFromAlgo ctx.hD hvw
      have hv_psi : ctx.D.psiFromAlgo ctx.hD v = v :=
        ctx.D.psiFromAlgo_of_lt_baseG ctx.hD (by unfold LiftInputData.baseG; wr_omega)
      rw [hv_psi] at hIadj
      obtain ⟨_, ed, hed, hj⟩ := hIadj
      have hw_BI : ctx.D.psiFromAlgo ctx.hD w ∈ ctx.B_I := by
        unfold LiftInput.G_cap assemble at hed
        rcases List.mem_append.mp hed with hC | hP
        · simp only [LiftInput.C_cap_graph, List.mem_append] at hC
          rcases hC with ((((h | h) | h) | h) | h) | h
          · simp only [LiftInput.capKeepEdges, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at h
            obtain ⟨eJ, _, rfl⟩ := h
            have hvJ := ctx.hD.2.1.1 _ (List.getElem_mem eJ.2)
            dsimp only [Graph.edge] at hj; dsimp only at hvJ
            rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩ <;> wr_omega
          · simp only [LiftInput.ΩRimEdges, List.mem_map, List.mem_finRange, true_and] at h
            obtain ⟨t, rfl⟩ := h
            have h1 : ctx.I.Ω[t] < ctx.D.J.n := ctx.I.hSJ.2.2 _ (List.getElem_mem t.2)
            have h2 : ctx.I.Ω[(t.1 + 1) % ctx.I.Ω.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le t.1) t.2)) < ctx.D.J.n :=
              ctx.I.hSJ.2.2 _ (List.getElem_mem (Nat.mod_lt (t.1 + 1) (Nat.lt_of_le_of_lt (Nat.zero_le t.1) t.2)))
            dsimp only [Phase4Ctx.I] at h1 h2
            rcases hj with ⟨h', _⟩ | ⟨_, h'⟩ <;> wr_omega
          · simp only [LiftInput.CRimEdges, List.mem_map, List.mem_finRange, true_and] at h
            obtain ⟨r, rfl⟩ := h
            have h1 : ctx.I.C[r] < ctx.D.J.n :=
              (ctx.I.hRJ_rend.2.2.2.2.1 _ ctx.I.cH_mem).2.2.1 _ ((ctx.I.hRJ_rend.2.2.2.2.1 _ ctx.I.cH_mem).2.1 _ (List.getElem_mem r.2))
            have h2 : ctx.I.C[(r.1 + 1) % ctx.I.C.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le r.1) r.2)) < ctx.D.J.n :=
              (ctx.I.hRJ_rend.2.2.2.2.1 _ ctx.I.cH_mem).2.2.1 _ ((ctx.I.hRJ_rend.2.2.2.2.1 _ ctx.I.cH_mem).2.1 _ (List.getElem_mem (Nat.mod_lt (r.1 + 1) (Nat.lt_of_le_of_lt (Nat.zero_le r.1) r.2))))
            dsimp only [Phase4Ctx.I] at h1 h2
            rcases hj with ⟨h', _⟩ | ⟨_, h'⟩ <;> wr_omega
          · simp only [LiftInput.C'RimEdges, List.mem_map, List.mem_finRange, true_and] at h
            obtain ⟨r, rfl⟩ := h
            rcases hj with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hC'_sub _ (h2 ▸ List.mem_map.mpr ⟨_, List.mem_range.mpr (Nat.mod_lt _ (by wr_omega)), rfl⟩)
            · exact hC'_sub _ (h1 ▸ List.mem_map.mpr ⟨r.1, List.mem_range.mpr r.2, rfl⟩)
          · simp only [LiftInput.spoke1Edges, List.mem_map, List.mem_finRange, true_and] at h
            obtain ⟨r, rfl⟩ := h
            rcases hj with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hC_sub _ (h2 ▸ List.getElem_mem _)
            · exact hC'_sub _ (h1 ▸ List.mem_map.mpr ⟨r.1, List.mem_range.mpr r.2, rfl⟩)
          · simp only [LiftInput.spoke2Edges, List.mem_map, List.mem_finRange, true_and] at h
            obtain ⟨r, rfl⟩ := h
            rcases hj with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hC_sub _ (h2 ▸ List.getElem_mem _)
            · exact hC'_sub _ (h1 ▸ List.mem_map.mpr ⟨r.1, List.mem_range.mpr r.2, rfl⟩)
        · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hP
          obtain ⟨j0, ep, hep, rfl⟩ := hP
          have hval := (ctx.I.PGext j0).valid ep hep
          have hex : ∃ x < (ctx.I.PGext j0).graph.n,
              assembleEmb ctx.I.C_cap_graph ctx.I.portsExt ctx.I.PGext j0 x = v := by
            rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact ⟨ep.1, hval.1, h1⟩
            · exact ⟨ep.2, hval.2, h2⟩
          obtain ⟨x, hx, hxv⟩ := hex
          by_cases hp : ∃ p ∈ ctx.I.portsExt j0, (ctx.I.PGext j0).portVert p = x
          · obtain ⟨p, hpm, rfl⟩ := hp
            rw [assembleEmb_port j0 hpm] at hxv
            have hlt : p < ctx.D.J.n := ctx.I.A_J.R_lt p (ctx.I.A_G.ports_subset _ hpm); wr_omega
          · unfold assembleEmb at hxv
            rw [dite_eq_right hp] at hxv
            have hge : ctx.I.C_cap_graph.n ≤ assembleOffset ctx.I.C_cap_graph ctx.I.portsExt ctx.I.PGext j0 :=
              Nat.le_add_right _ _
            have hCn : ctx.I.C_cap_graph.n = ctx.D.J.n + ctx.D.mC := by
              change ctx.I.J.n + ctx.I.C.length = ctx.D.J.n + ctx.D.mC
              rw [← ctx.D.C_eq ctx.hD]; rfl
            wr_omega
      rw [← ctx.D.psiToAlgo_psiFromAlgo ctx.hD hw_act]
      exact (ctx.hinv_BI _ hw_BI).1
    simp only [LiftInputData.isMarkAlgo, decide_eq_true_eq] at hm
    rcases hm with hC | hrem | ⟨c, hc_mem, hcmr, hvp⟩
    · have hv_cH : v ∈ ctx.I.cH.ports := by change v ∈ ctx.I.C; rw [← ctx.D.C_eq ctx.hD]; exact hC
      have hlt : v < ctx.D.J.n :=
        (ctx.I.hRJ_rend.2.2.2.2.1 _ ctx.I.cH_mem).2.2.1 v
          ((ctx.I.hRJ_rend.2.2.2.2.1 _ ctx.I.cH_mem).2.1 v hv_cH)
      wr_omega
    · simp only [LiftInputData.isRemVAlgo, decide_eq_true_eq] at hrem; wr_omega
    · rcases ctx.hDCS.2.1 c hc_mem with ⟨N, ⟨w, _, _, hw_nbrs⟩, hc_grp⟩ | ⟨e0, _, hc_adj⟩
      · have hvN : v ∈ omittedCompNbrs ctx.D.G_cap_algo ctx.B_cap w := by
          dsimp only [LiftInputData.S_cap_algo] at hw_nbrs
          rw [hw_nbrs, ← hc_grp.1, List.mem_toFinset]; exact hvp
        obtain ⟨_, _, w0, hw0_notB, _, hw0_adj⟩ := Finset.mem_filter.mp hvN
        exact hw0_notB.2 (hC'_nbr_B w0 hw0_adj.symm)
      · simp only [LiftInputData.cellMeetsRemAlgo, decide_eq_true_eq] at hcmr
        rcases hcmr with ⟨e, he_c, hk1⟩ | ⟨u, hu_c, _, hu_notp⟩
        · obtain ⟨he_lt, he0⟩ := (hc_adj.2.2 e).mp he_c
          have hv_end : v = (ctx.D.G_cap_algo.edge ⟨e, he_lt⟩).1 ∨ v = (ctx.D.G_cap_algo.edge ⟨e, he_lt⟩).2 := by
            have h1 := (hc_adj.1 v).mp hvp; rw [← he0, Sym2.mem_iff] at h1; exact h1
          have hlen_t : ctx.D.capEdgesTagged.length = ctx.D.G_cap_algo.m := by
            change ctx.D.capEdgesTagged.length = (ctx.D.capEdgesTagged.map Prod.fst).length; rw [List.length_map]
          have htag_mem : ctx.D.capEdgesTagged[e]'(hlen_t.symm ▸ he_lt) ∈ ctx.D.capEdgesTagged := List.getElem_mem _
          have hfst_eq : (ctx.D.capEdgesTagged[e]'(hlen_t.symm ▸ he_lt)).1 = ctx.D.G_cap_algo.edge ⟨e, he_lt⟩ := by
            simp only [Graph.edge, LiftInputData.G_cap_algo, List.getElem_map]
          have hk_eq : (ctx.D.capEdgesTagged[e]'(hlen_t.symm ▸ he_lt)).2.1 = 1 := by
            rw [← hk1]; unfold LiftInputData.capKind
            rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlen_t.symm ▸ he_lt), List.getElem_map]
          unfold LiftInputData.capEdgesTagged at htag_mem hk_eq
          rcases List.mem_append.mp htag_mem with h12 | haux
          · rcases List.mem_append.mp h12 with hJ | hG
            · obtain ⟨eJ, heJ_r, heJ_eq⟩ := List.mem_filterMap.mp hJ
              rw [List.mem_range] at heJ_r; dsimp only at heJ_eq
              split_ifs at heJ_eq <;>
              · simp only [Option.some.injEq] at heJ_eq
                have hJ_val := ctx.hD.2.1.1 _ (List.getElem_mem heJ_r)
                dsimp only at hJ_val
                rw [← List.getD_eq_getElem _ (0, 0) heJ_r] at hJ_val
                have he_eq : ctx.D.G_cap_algo.edge ⟨e, he_lt⟩ = ctx.D.J.edges.getD eJ (0, 0) :=
                  hfst_eq.symm.trans (congrArg Prod.fst heJ_eq.symm)
                rw [he_eq] at hv_end; rcases hv_end with rfl | rfl <;> wr_omega
            · obtain ⟨eG, _, heG_eq⟩ := List.mem_filterMap.mp hG
              dsimp only at heG_eq; split_ifs at heG_eq
              simp only [Option.some.injEq] at heG_eq
              have h21 := congrArg (fun x => x.2.1) heG_eq; dsimp only at h21; rw [hk_eq] at h21; wr_omega
          · obtain ⟨ed, _, hed_eq⟩ := List.mem_map.mp haux
            have h21 := congrArg (fun x => x.2.1) hed_eq; dsimp only at h21; rw [hk_eq] at h21; wr_omega
        · exact hu_notp ((hc_adj.1 u).mpr ((hc_adj.2.1 u).mp hu_c))
  have hv_Vext : ctx.D.psiFromAlgo ctx.hD v ∈ ctx.M_cyl.V_ext := by
    refine Finset.mem_sdiff.mpr ⟨ctx.hM_cyl_B ▸ Finset.mem_image_of_mem _ hvB, fun hC' => hv_notC' ?_⟩
    rw [List.mem_toFinset] at hC'
    have hlt : ctx.D.psiFromAlgo ctx.hD v < ctx.D.baseG := by
      rw [← ctx.D.C'_eq ctx.hD, hmem_C'D] at hC'; unfold LiftInputData.baseG; wr_omega
    have hveq : v = ctx.D.psiFromAlgo ctx.hD v :=
      (ctx.hinv_B v hvB).symm.trans (ctx.D.psiToAlgo_of_lt_baseG ctx.hD hlt)
    rw [hveq, ctx.D.C'_eq ctx.hD]; exact hC'
  exact ⟨hv_Vext, (ctx.D.isMarkAlgo_iff ctx.hD ctx.hBG ctx.hR_rend ctx.hDCS ctx.M_cyl ctx.hM_cyl_B ctx.hM_cyl_cells hvB hv_notC').mp hm⟩

private lemma digon_triangle_face_edge {A : NodeMap} (hAv : A.IsValid)
    {c : Cell} {hcf : c.face < A.F} {r_c : Fin A.F} (hsf_c : A.SameFace ⟨c.face, hcf⟩ r_c)
    {pos_c : Fin c.ports.length → ℕ} (hsm_c : StrictMono pos_c)
    (hlt_c : ∀ i, pos_c i < A.faceLength r_c)
    (hlab_c : ∀ i, A.lab (A.faceStep^[pos_c i] r_c) = some c.ports[i])
    (hfl_r : A.faceLength r_c = c.ports.length)
    (hlen_23 : c.ports.length = 2 ∨ c.ports.length = 3)
    {pu pv : ℕ} (hpu : pu ∈ c.ports) (hpv : pv ∈ c.ports) (hne_p : pu ≠ pv) :
    ∃ z : Fin A.F, A.SameFace ⟨c.face, hcf⟩ z ∧
      ((A.lab z = some pu ∧ A.lab (A.t0 z) = some pv) ∨
       (A.lab z = some pv ∧ A.lab (A.t0 z) = some pu)) := by
  have hpos_c : 0 < c.ports.length := List.length_pos_of_mem hpu
  have hpos_id : ∀ i : Fin c.ports.length, pos_c i = i.1 := fun i => by
    have hge : ∀ k : Fin c.ports.length, k.1 ≤ pos_c k := fun ⟨k, hk⟩ => by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ihk =>
        have hlt_k : (⟨k, by wr_omega⟩ : Fin c.ports.length) < ⟨k + 1, hk⟩ := Fin.mk_lt_mk.mpr (by wr_omega)
        have h1 := hsm_c hlt_k
        have h2 := ihk (by wr_omega)
        dsimp only at h1 h2 ⊢; wr_omega
    have hle : ∀ d, ∀ k : Fin c.ports.length, c.ports.length - 1 - k.1 = d → pos_c k ≤ k.1 := by
      intro d; induction d with
      | zero =>
        intro k hk; have h1 := hlt_c k; have h2 := k.2; rw [hfl_r] at h1; wr_omega
      | succ d ihd =>
        intro k hk
        have h2 := k.2
        have hk1 : k.1 + 1 < c.ports.length := by wr_omega
        have hlt_s := hsm_c (show k < ⟨k.1 + 1, hk1⟩ from Fin.mk_lt_mk.mpr (by wr_omega))
        have hup := ihd ⟨k.1 + 1, hk1⟩ (by dsimp only; wr_omega)
        dsimp only at hup; wr_omega
    exact le_antisymm (hle _ i rfl) (hge i)
  have hlab_step : ∀ k : Fin c.ports.length,
      A.lab (A.faceStep^[k.1] r_c) = some c.ports[k] := fun k => by
    have := hlab_c k; rwa [hpos_id k] at this
  have hlab_t0 : ∀ k : Fin c.ports.length,
      A.lab (A.t0 (A.faceStep^[k.1] r_c)) =
        some (c.ports[(k.1 + 1) % c.ports.length]'(Nat.mod_lt _ hpos_c)) := fun k => by
    have hmod := A.toMap.faceStep_iterate_mod_faceLength r_c (k.1 + 1)
    rw [hfl_r] at hmod
    have h1 := hlab_step ⟨(k.1 + 1) % c.ports.length, Nat.mod_lt _ hpos_c⟩
    rw [hmod, Function.iterate_succ_apply' A.faceStep] at h1
    exact ((hAv.2.1 _).1).symm.trans h1
  obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp hpu
  obtain ⟨iv, hiv, rfl⟩ := List.mem_iff_getElem.mp hpv
  have hne_i : iu ≠ iv := fun h => hne_p (by subst h; rfl)
  have hstep_adj : (iu + 1) % c.ports.length = iv ∨ (iv + 1) % c.ports.length = iu := by
    have hiu' : iu < c.ports.length := hiu
    have hiv' : iv < c.ports.length := hiv
    rcases hlen_23 with h2 | h3
    · rw [h2] at hiu' hiv' ⊢; wr_omega
    · rw [h3] at hiu' hiv' ⊢; wr_omega
  rcases hstep_adj with h1 | h2
  · refine ⟨A.faceStep^[iu] r_c, hsf_c.trans (A.sameFace_faceStep_iterate r_c iu),
      Or.inl ⟨hlab_step ⟨iu, hiu⟩, by simpa [h1] using hlab_t0 ⟨iu, hiu⟩⟩⟩
  · refine ⟨A.faceStep^[iv] r_c, hsf_c.trans (A.sameFace_faceStep_iterate r_c iv),
      Or.inr ⟨hlab_step ⟨iv, hiv⟩, by simpa [h2] using hlab_t0 ⟨iv, hiv⟩⟩⟩

private structure AnnulusStage1Data (ctx : Phase4Ctx) (RN : RNewData ctx) where
  hMcap_v : ctx.M_cap.IsValid
  hMcap_lab : ∀ z : Fin ctx.M_cap.F,
    ctx.M_cap.lab z = some (ctx.D.psiFromAlgo ctx.hD (LiftInputData.flagLab ctx.R_cap z))
  keepSimple : Fin ctx.M_cap.F → Prop
  hks_se : ∀ a b, ctx.M_cap.SameEdge a b → (keepSimple a ↔ keepSimple b)
  hks_CD : ∀ c ∈ ctx.C_D, keepSimple c
  hks_of_onFOut : ∀ z, ctx.onFOut z → keepSimple z
  hks_nonRim_of_pair : ∀ (z : Fin ctx.M_cap.F), ¬ ctx.onFOut z → ctx.isNonLoop z →
    ∃ w : Fin ctx.M_cap.F, keepSimple w ∧ ¬ ctx.onFOut w ∧ ctx.endsOf w = ctx.endsOf z ∧
      (ctx.sideInEdge z → ctx.sideInEdge w)
  D_cap : ExteriorDiskDrawing (setTorso ctx.I.G_cap ctx.B_I) ctx.B_I ctx.I.Ω
    ctx.B_I (setTorso ctx.I.G_cap ctx.B_I) none
  e_s : {z : Fin ctx.M_cap.F // keepSimple z} ≃ Fin D_cap.map.F
  hlab_s : ∀ z, D_cap.map.lab (e_s z) = ctx.M_cap.lab z.1
  ht0_s : ∀ z, (e_s.symm (D_cap.map.t0 (e_s z))).1 = ctx.M_cap.t0 z.1
  ht2_s : ∀ z, (e_s.symm (D_cap.map.t2 (e_s z))).1 = ctx.M_cap.t2 z.1
  hsf_s : ∀ a b : {z : Fin ctx.M_cap.F // keepSimple z},
    Relation.EqvGen (ctx.M_cap.toMap.faceStepOff keepSimple) a.1 b.1 → D_cap.map.SameFace (e_s a) (e_s b)
  hfout_s_sf : ∀ z : {z : Fin ctx.M_cap.F // keepSimple z},
    D_cap.map.SameFace D_cap.f_out (e_s z) ↔ ctx.M_cap.SameFace ctx.f_out z.1
  hCD_s_props :
    let C_D_s : List (Fin D_cap.map.F) := ctx.C_D.pmap (fun c hc => e_s ⟨c, hks_CD c hc⟩) (fun _ h => h)
    D_cap.map.toMap.IsCycle C_D_s ∧
    (∀ z, D_cap.map.toMap.OnCycle C_D_s z ↔ ctx.M_cap.toMap.OnCycle ctx.C_D (e_s.symm z).1) ∧
    (∀ a b, D_cap.map.toMap.SameFaceSide C_D_s a b ↔
      ctx.M_cap.toMap.SameFaceSide ctx.C_D (e_s.symm a).1 (e_s.symm b).1)

private theorem build_annulus_stage1 (ctx : Phase4Ctx) (RN : RNewData ctx) :
    Nonempty (AnnulusStage1Data ctx RN) := by
  classical
  let M_cap : NodeMap := ctx.M_cap
  have hMcap_v : M_cap.IsValid := relabel_isValid_of_injOn ctx.hAv fun a b ha hb hEq => by
    have haB := (ctx.hDCS.1 a).mp ha; have hbB := (ctx.hDCS.1 b).mp hb
    rw [← ctx.hinv_B a haB, ← ctx.hinv_B b hbB, hEq]
  have hMcap_χ : M_cap.eulerChar = 2 := ctx.hAχ
  have hMcap_lab : ∀ z : Fin M_cap.F, M_cap.lab z = some (ctx.D.psiFromAlgo ctx.hD (LiftInputData.flagLab ctx.R_cap z)) :=
    fun z => by simp [M_cap, ctx.hlab_eq z]
  have hMcap_all : ∀ z : Fin M_cap.F, ∃ u ∈ ctx.B_I, M_cap.lab z = some u := fun z =>
    ⟨ctx.D.psiFromAlgo ctx.hD (LiftInputData.flagLab ctx.R_cap z),
      Finset.mem_image_of_mem _ ((ctx.hDCS.1 _).mp ⟨z, ctx.hlab_eq z⟩), hMcap_lab z⟩
  have hMcap_nodes : ∀ u, M_cap.IsNode u ↔ u ∈ ctx.B_I := fun u => by
    constructor
    · rintro ⟨z, hz⟩; obtain ⟨u', hu', hl'⟩ := hMcap_all z; exact Option.some.inj (hz.symm.trans hl') ▸ hu'
    · intro huB
      obtain ⟨z, hz⟩ := (ctx.hDCS.1 _).mpr (ctx.hinv_BI u huB).1
      exact ⟨z, by simp [M_cap, hz, (ctx.hinv_BI u huB).2]⟩
  obtain ⟨hfo, hfo_len, hfo_lab⟩ := ctx.hDM.2.1
  have hΩ_psi : ∀ v ∈ ctx.D.Ω, ctx.D.psiFromAlgo ctx.hD v = v := fun v hv =>
    ctx.D.psiFromAlgo_of_lt_baseG ctx.hD (by
      have := ctx.D.A_J.R_lt v (ctx.hD.2.2.1 (List.mem_toFinset.mpr hv))
      unfold LiftInputData.baseG; wr_omega)
  have hMcap_fout_len : M_cap.faceLength ctx.f_out = ctx.I.Ω.length := hfo_len
  have hMcap_fout_lab : ∀ i : Fin ctx.I.Ω.length,
      M_cap.lab (M_cap.faceStep^[i.1] ctx.f_out) = some ctx.I.Ω[i] := fun i => by
    dsimp only [M_cap, NodeMap.relabel]
    have h1 : ctx.A.lab (ctx.A.faceStep^[i.1] ctx.f_out) = some ctx.D.Ω[i] := hfo_lab i
    have hΩ_psi' : ctx.D.psiFromAlgo ctx.hD ctx.D.Ω[i] = ctx.I.Ω[i] := hΩ_psi _ (List.getElem_mem i.2)
    rw [h1, Option.map_some, hΩ_psi']
  -- Non-loop edges of `M_cap` lie in `setTorso I.G_cap B_I`:
  have hMcap_adj_torso : ∀ z : Fin M_cap.F, ∀ u v : ℕ,
      M_cap.lab z = some u → M_cap.lab (M_cap.t0 z) = some v → u ≠ v →
      (setTorso ctx.I.G_cap ctx.B_I).Adj u v := by
    intro z u v hzu hzv huv
    let ua := LiftInputData.flagLab ctx.R_cap z
    let va := LiftInputData.flagLab ctx.R_cap (ctx.A.t0 z)
    have hu_eq : ctx.D.psiFromAlgo ctx.hD ua = u := Option.some.inj ((hMcap_lab z).symm.trans hzu)
    have hv_eq : ctx.D.psiFromAlgo ctx.hD va = v := Option.some.inj ((hMcap_lab (ctx.A.t0 z)).symm.trans hzv)
    have huaB : ua ∈ ctx.B_cap := (ctx.hDCS.1 ua).mp ⟨z, ctx.hlab_eq z⟩
    have hvaB : va ∈ ctx.B_cap := (ctx.hDCS.1 va).mp ⟨ctx.A.t0 z, ctx.hlab_eq _⟩
    have hne_a : ua ≠ va := fun h => huv (by rw [← hu_eq, ← hv_eq, h])
    have htor_or := ctx.hDM.2.2.1 z ua va (ctx.hlab_eq z) (ctx.hlab_eq _) hne_a
    have htor_a : (setTorso ctx.D.G_cap_algo ctx.B_cap).Adj ua va := by
      rcases htor_or with htor | hcons
      · exact htor
      · -- `ConsecutiveOnSites D.Ω ua va` → direct edge in `ΩRimEdges` of `G_cap_algo`!
        obtain ⟨t, ht⟩ := hcons
        let nxt := ctx.D.Ω[(t.1 + 1) % ctx.D.Ω.length]'(Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega))
        have hed : (ctx.D.Ω[t], nxt) ∈ ctx.D.G_cap_algo.edges := by
          change _ ∈ ctx.D.capEdgesTagged.map Prod.fst; rw [List.mem_map]
          refine ⟨((_, _), 3, 0), List.mem_append_right _ (List.mem_map.mpr ⟨_, ?_, rfl⟩), rfl⟩
          unfold LiftInputData.capAuxEdges
          apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
          rw [List.mem_map]
          exact ⟨t.1, List.mem_range.mpr t.2, by
            rw [List.getD_eq_getElem ctx.D.Ω 0 t.2, List.getD_eq_getElem ctx.D.Ω 0 (Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega))]; rfl⟩
        refine ⟨hne_a, huaB, hvaB, Or.inl ⟨hne_a, (ctx.D.Ω[t], nxt), hed, ?_⟩⟩
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr ⟨h2.symm, h1.symm⟩
    have huI : ctx.D.psiFromAlgo ctx.hD ua ∈ ctx.B_I := Finset.mem_image_of_mem _ huaB
    have hvI : ctx.D.psiFromAlgo ctx.hD va ∈ ctx.B_I := Finset.mem_image_of_mem _ hvaB
    rw [← hu_eq, ← hv_eq]
    exact (ctx.htorso_iff _ huI _ hvI).mp (by rwa [ctx.hinv_B ua huaB, ctx.hinv_B va hvaB])
  -- Step 4a: Define `keepSimple` on `M_cap` (preserving `f_out`, all of `C_D`, and preferring `Side_in` edges on parallel pairs)!
  let onFOut : Fin M_cap.F → Prop := ctx.onFOut
  let endsOf : Fin M_cap.F → Sym2 ℕ := ctx.endsOf
  let isNonLoop : Fin M_cap.F → Prop := ctx.isNonLoop
  let sideInEdge : Fin M_cap.F → Prop := ctx.sideInEdge
  have hends_se : ∀ a b : Fin M_cap.F, M_cap.SameEdge a b → endsOf a = endsOf b := fun a b hse => by
    have ht2_l : ∀ z : Fin M_cap.F, LiftInputData.flagLab ctx.R_cap (M_cap.t2 z) = LiftInputData.flagLab ctx.R_cap z := fun z => by
      have h1 := (ctx.hAv.2.1 z).2; rw [ctx.hlab_eq, ctx.hlab_eq] at h1; exact Option.some.inj h1
    rcases (M_cap.sameEdge_iff hMcap_v.1).mp hse with rfl | rfl | rfl | rfl
    · rfl
    · dsimp only [endsOf, Phase4Ctx.endsOf]; change s(_, _) = s(_, _); rw [hMcap_v.1.t0_t0]; exact Sym2.eq_swap
    · dsimp only [endsOf, Phase4Ctx.endsOf]; change s(_, _) = s(_, _); rw [hMcap_v.1.t0_t2, ht2_l, ht2_l]
    · dsimp only [endsOf, Phase4Ctx.endsOf]; change s(_, _) = s(_, _); rw [hMcap_v.1.t0_t0, ht2_l, hMcap_v.1.t0_t2, ht2_l]; exact Sym2.eq_swap
  have hnl_se : ∀ a b : Fin M_cap.F, M_cap.SameEdge a b → (isNonLoop a ↔ isNonLoop b) := fun a b hse => by
    have hEq := hends_se a b hse
    change ¬ Sym2.IsDiag (endsOf a) ↔ ¬ Sym2.IsDiag (endsOf b)
    rw [hEq]
  have hCD_nl : ∀ c ∈ ctx.C_D, isNonLoop c := by
    intro c hc heq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    let inxt : Fin ctx.C_D.length := ⟨(i + 1) % ctx.C_D.length, Nat.mod_lt _ ctx.hACV.hCD_cyc.1⟩
    have hsv := ctx.hACV.hCD_cyc.2.2.2 ⟨i, hi⟩
    have hlab_nxt : LiftInputData.flagLab ctx.R_cap (ctx.A.t0 (ctx.C_D[i]'hi)) =
        LiftInputData.flagLab ctx.R_cap ctx.C_D[inxt] := by
      have h1 := ctx.hAv.lab_eq_of_sameVertex hsv; rw [ctx.hlab_eq, ctx.hlab_eq] at h1; exact Option.some.inj h1
    rw [hlab_nxt] at heq
    have hne_i : (⟨i, hi⟩ : Fin ctx.C_D.length) ≠ inxt := by
      intro h; have hv := congrArg Fin.val h; dsimp only [inxt] at hv
      have h4 := RN.hD4; rw [ctx.hACV.hD_eq, List.length_map] at h4
      by_cases hlt : i + 1 < ctx.C_D.length
      · rw [Nat.mod_eq_of_lt hlt] at hv; wr_omega
      · rw [show i + 1 = ctx.C_D.length by wr_omega, Nat.mod_self] at hv; wr_omega
    have hlen : RN.D_I.length = ctx.C_D.length := by rw [RN.hD_I_eq, ctx.hACV.hD_eq]; simp
    have hD_eq : RN.D_I[i]'(hlen.symm ▸ hi) = RN.D_I[inxt.1]'(hlen.symm ▸ inxt.2) := by
      simp only [RN.hD_I_eq, ctx.hACV.hD_eq, List.getElem_map]; exact heq
    have hD_inj := (List.Nodup.getElem_inj_iff RN.hD_I_nodup).mp hD_eq
    exact hne_i (Fin.ext hD_inj)
  -- Since `4 ≤ D_algo.length` and `D_I.Nodup`, distinct edges of `C_D` have DISTINCT `endsOf`!
  have hCD_ends_inj : ∀ i j : Fin ctx.C_D.length, endsOf ctx.C_D[i] = endsOf ctx.C_D[j] → i = j := by
    intro i j hEq
    have h4 := RN.hD4; rw [ctx.hACV.hD_eq, List.length_map] at h4
    have hlen : RN.D_I.length = ctx.C_D.length := by rw [RN.hD_I_eq, ctx.hACV.hD_eq]; simp
    have hstep_l : ∀ r : Fin ctx.C_D.length,
        ctx.D.psiFromAlgo ctx.hD (LiftInputData.flagLab ctx.R_cap (M_cap.t0 ctx.C_D[r])) =
        RN.D_I[(r.1 + 1) % ctx.C_D.length]'(hlen.symm ▸ Nat.mod_lt _ ctx.hACV.hCD_cyc.1) := fun r => by
      have hsv := ctx.hACV.hCD_cyc.2.2.2 r
      have h1 := ctx.hAv.lab_eq_of_sameVertex hsv
      rw [ctx.hlab_eq, ctx.hlab_eq] at h1
      simp only [RN.hD_I_eq, ctx.hACV.hD_eq, List.getElem_map]
      exact congrArg (ctx.D.psiFromAlgo ctx.hD) (Option.some.inj h1)
    have hcur_l : ∀ r : Fin ctx.C_D.length,
        ctx.D.psiFromAlgo ctx.hD (LiftInputData.flagLab ctx.R_cap ctx.C_D[r]) =
        RN.D_I[r.1]'(hlen.symm ▸ r.2) := fun r => by
      simp only [RN.hD_I_eq, ctx.hACV.hD_eq, List.getElem_map]; rfl
    dsimp only [endsOf, Phase4Ctx.endsOf] at hEq
    rw [hcur_l i, hstep_l i, hcur_l j, hstep_l j, Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext ((List.Nodup.getElem_inj_iff RN.hD_I_nodup).mp h1)
    · have hi_eq := (List.Nodup.getElem_inj_iff RN.hD_I_nodup).mp h1
      have hj_eq := (List.Nodup.getElem_inj_iff RN.hD_I_nodup).mp h2
      have hmod : (i.1 + 2) % ctx.C_D.length = i.1 := by
        have := congrArg (fun m => (m + 1) % ctx.C_D.length) hj_eq
        rw [Nat.mod_add_mod] at this
        exact (by simpa [Nat.add_assoc] using this.trans hi_eq.symm)
      have : i.1 < ctx.C_D.length := i.2
      by_cases hlt2 : i.1 + 2 < ctx.C_D.length
      · rw [Nat.mod_eq_of_lt hlt2] at hmod; wr_omega
      · rw [show i.1 + 2 = (i.1 + 2 - ctx.C_D.length) + ctx.C_D.length by wr_omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)] at hmod; wr_omega
  let hasCDNonRim : Sym2 ℕ → Prop := fun p => ∃ c ∈ ctx.C_D, ¬ onFOut c ∧ endsOf c = p
  let hasInNonRim : Sym2 ℕ → Prop := fun p => ∃ w : Fin M_cap.F, ¬ onFOut w ∧ isNonLoop w ∧ endsOf w = p ∧ sideInEdge w
  let hasAnyNonRim : Sym2 ℕ → Prop := fun p => ∃ w : Fin M_cap.F, ¬ onFOut w ∧ isNonLoop w ∧ endsOf w = p
  let keepSimple : Fin M_cap.F → Prop := fun z =>
    onFOut z ∨
    (¬ onFOut z ∧ isNonLoop z ∧
      if h1 : hasCDNonRim (endsOf z) then M_cap.SameEdge z h1.choose
      else if h2 : hasInNonRim (endsOf z) then M_cap.SameEdge z h2.choose
      else if h3 : hasAnyNonRim (endsOf z) then M_cap.SameEdge z h3.choose
      else False)
  have hks_se : ∀ a b, M_cap.SameEdge a b → (keepSimple a ↔ keepSimple b) := by
    have hon_se : ∀ a b, M_cap.SameEdge a b → (onFOut a ↔ onFOut b) := fun a b h =>
      ⟨fun ⟨i, hi⟩ => ⟨i, h.symm.trans hi⟩, fun ⟨i, hi⟩ => ⟨i, h.trans hi⟩⟩
    intro a b hse
    dsimp only [keepSimple]
    rw [hon_se a b hse, hnl_se a b hse, hends_se a b hse]
    refine or_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
    split_ifs with h1 h2 h3
    · exact ⟨fun h => hse.symm.trans h, fun h => hse.trans h⟩
    · exact ⟨fun h => hse.symm.trans h, fun h => hse.trans h⟩
    · exact ⟨fun h => hse.symm.trans h, fun h => hse.trans h⟩
    · exact Iff.rfl
  have hks_CD : ∀ c ∈ ctx.C_D, keepSimple c := by
    intro c hc
    by_cases ho : onFOut c
    · exact Or.inl ho
    · right
      have h1 : hasCDNonRim (endsOf c) := ⟨c, hc, ho, rfl⟩
      refine ⟨ho, hCD_nl c hc, ?_⟩
      rw [dite_eq_left h1]
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      obtain ⟨j, hj, hgetj⟩ := List.mem_iff_getElem.mp h1.choose_spec.1
      have hij : (⟨i, hi⟩ : Fin ctx.C_D.length) = ⟨j, hj⟩ :=
        hCD_ends_inj ⟨i, hi⟩ ⟨j, hj⟩ (by
          simp only [Fin.getElem_fin]
          exact h1.choose_spec.2.2.symm.trans (congrArg endsOf hgetj.symm))
      have hEq : ctx.C_D[i]'hi = h1.choose := (by simpa [Fin.ext_iff] using congrArg Fin.val hij : i = j) ▸ hgetj
      exact hEq ▸ M_cap.sameEdge_refl _
  have hks_nonRim_of_pair : ∀ (z : Fin M_cap.F), ¬ onFOut z → isNonLoop z →
      ∃ w : Fin M_cap.F, keepSimple w ∧ ¬ onFOut w ∧ endsOf w = endsOf z ∧
        (sideInEdge z → sideInEdge w) := by
    intro z hno hnl
    by_cases h1 : hasCDNonRim (endsOf z)
    · refine ⟨h1.choose, hks_CD _ h1.choose_spec.1, h1.choose_spec.2.1, h1.choose_spec.2.2,
        fun _ => Or.inl (ctx.hACV.hCD_in _ h1.choose_spec.1)⟩
    · by_cases h2 : hasInNonRim (endsOf z)
      · refine ⟨h2.choose, Or.inr ⟨h2.choose_spec.1, h2.choose_spec.2.1, ?_⟩,
          h2.choose_spec.1, h2.choose_spec.2.2.1, fun _ => h2.choose_spec.2.2.2⟩
        rw [h2.choose_spec.2.2.1, dite_eq_right h1, dite_eq_left h2]; exact M_cap.sameEdge_refl _
      · have h3 : hasAnyNonRim (endsOf z) := ⟨z, hno, hnl, rfl⟩
        refine ⟨h3.choose, Or.inr ⟨h3.choose_spec.1, h3.choose_spec.2.1, ?_⟩,
          h3.choose_spec.1, h3.choose_spec.2.2, fun hsin => (h2 ⟨z, hno, hnl, rfl, hsin⟩).elim⟩
        rw [h3.choose_spec.2.2, dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]; exact M_cap.sameEdge_refl _
  have hΩ4_I : 4 ≤ ctx.I.Ω.length := ctx.hΩ4
  have hks_ne : ∃ z, keepSimple z := ⟨ctx.f_out, Or.inl ⟨⟨0, by wr_omega⟩, M_cap.sameEdge_refl _⟩⟩
  have hks_fout : ∀ w, M_cap.SameFace ctx.f_out w → keepSimple w := fun w hsf => by
    left
    rcases (hMcap_v.1.sameFace_iff_orbits (x := ctx.f_out) (y := w)).mp hsf with ⟨k, rfl⟩ | h2
    · refine ⟨⟨k % ctx.I.Ω.length, Nat.mod_lt _ (by wr_omega)⟩, ?_⟩
      have hmod := M_cap.toMap.faceStep_iterate_mod_faceLength ctx.f_out k
      rw [hMcap_fout_len] at hmod; rw [hmod]; exact M_cap.sameEdge_refl _
    · obtain ⟨k, hk⟩ := hMcap_v.1.sameFaceOrbit_t0_iff.mp h2
      refine ⟨⟨k % ctx.I.Ω.length, Nat.mod_lt _ (by wr_omega)⟩, ?_⟩
      have hmod := M_cap.toMap.faceStep_iterate_mod_faceLength ctx.f_out k
      rw [hMcap_fout_len] at hmod; rw [hmod, hk]; exact M_cap.sameEdge_t0 w
  -- Connectedness of `keepSimple` edges in `M_cap.toMap.graph`: every `u ∈ B_I` connects to `Ω` via `hBI_link`!
  have hks_conn : ∀ a b : Fin M_cap.F, keepSimple a → keepSimple b →
      ∃ w : M_cap.toMap.graph.Walk (Quot.mk M_cap.vStep a) (Quot.mk M_cap.vStep b),
        ∀ x y, s(x, y) ∈ w.edges → ∃ z : Fin M_cap.F, keepSimple z ∧
          ((Quot.mk M_cap.vStep z = x ∧ Quot.mk M_cap.vStep (M_cap.t0 z) = y) ∨
           (Quot.mk M_cap.vStep z = y ∧ Quot.mk M_cap.vStep (M_cap.t0 z) = x)) := by
    -- Helper: any `(setTorso I.G_cap B_I).Adj u v` gives a `keepSimple` edge in `M_cap.toMap.graph`!
    have hstep_torso : ∀ {u v : ℕ}, (setTorso ctx.I.G_cap ctx.B_I).Adj u v →
        ∀ (za zb : Fin M_cap.F), M_cap.lab za = some u → M_cap.lab zb = some v →
        ∃ z : Fin M_cap.F, keepSimple z ∧
          M_cap.toMap.graph.Adj (Quot.mk M_cap.vStep za) (Quot.mk M_cap.vStep zb) ∧
          ((Quot.mk M_cap.vStep z = Quot.mk M_cap.vStep za ∧ Quot.mk M_cap.vStep (M_cap.t0 z) = Quot.mk M_cap.vStep zb) ∨
           (Quot.mk M_cap.vStep z = Quot.mk M_cap.vStep zb ∧ Quot.mk M_cap.vStep (M_cap.t0 z) = Quot.mk M_cap.vStep za)) := by
      intro u v hadj za zb hza hzb
      obtain ⟨z0, hz0_u, hz0_v, hz0_no⟩ := ctx.torso_adj_nonFOut_in_Rcap hadj
      have hz0_u' : M_cap.lab z0 = some u := by
        simp [M_cap, hz0_u, (ctx.hinv_BI u hadj.2.1).2]
      have hz0_v' : M_cap.lab (M_cap.t0 z0) = some v := by
        simp [M_cap, hz0_v, (ctx.hinv_BI v hadj.2.2.1).2]
      have hz0_nl : isNonLoop z0 := by
        dsimp only [isNonLoop, Phase4Ctx.isNonLoop]
        have hu1 := Option.some.inj ((hMcap_lab z0).symm.trans hz0_u')
        have hv1 := Option.some.inj ((hMcap_lab (M_cap.t0 z0)).symm.trans hz0_v')
        rw [hu1, hv1]; exact hadj.ne
      obtain ⟨w, hw_k, _, hw_ends, _⟩ := hks_nonRim_of_pair z0 (fun ⟨i, hi⟩ => hz0_no i hi) hz0_nl
      have hu1 := Option.some.inj ((hMcap_lab z0).symm.trans hz0_u')
      have hv1 := Option.some.inj ((hMcap_lab (M_cap.t0 z0)).symm.trans hz0_v')
      dsimp only [endsOf, Phase4Ctx.endsOf] at hw_ends
      rw [hu1, hv1, Sym2.eq_iff] at hw_ends
      have hne_q : Quot.mk M_cap.vStep za ≠ Quot.mk M_cap.vStep zb := fun h =>
        hadj.ne (Option.some.inj (hza.symm.trans ((hMcap_v.lab_eq_of_sameVertex h).trans hzb)))
      rcases hw_ends with ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩
      · have hwu : M_cap.lab w = some u := (hMcap_lab w).trans (congrArg some hw1)
        have hwv : M_cap.lab (M_cap.t0 w) = some v := (hMcap_lab (M_cap.t0 w)).trans (congrArg some hw2)
        have h1 := hMcap_v.2.2 w za u hwu hza
        have h2 := hMcap_v.2.2 (M_cap.t0 w) zb v hwv hzb
        exact ⟨w, hw_k, ⟨hne_q, w, Or.inl ⟨h1, h2⟩⟩, Or.inl ⟨h1, h2⟩⟩
      · have hwu : M_cap.lab w = some v := (hMcap_lab w).trans (congrArg some hw1)
        have hwv : M_cap.lab (M_cap.t0 w) = some u := (hMcap_lab (M_cap.t0 w)).trans (congrArg some hw2)
        have h1 := hMcap_v.2.2 w zb v hwu hzb
        have h2 := hMcap_v.2.2 (M_cap.t0 w) za u hwv hza
        exact ⟨w, hw_k, ⟨hne_q, w, Or.inr ⟨h1, h2⟩⟩, Or.inr ⟨h1, h2⟩⟩
    -- Every flag `a` connects to `f_out` in `keepSimple`:
    have hreach_fout : ∀ a : Fin M_cap.F,
        ∃ w : M_cap.toMap.graph.Walk (Quot.mk M_cap.vStep a) (Quot.mk M_cap.vStep ctx.f_out),
          ∀ x y, s(x, y) ∈ w.edges → ∃ z : Fin M_cap.F, keepSimple z ∧
            ((Quot.mk M_cap.vStep z = x ∧ Quot.mk M_cap.vStep (M_cap.t0 z) = y) ∨
             (Quot.mk M_cap.vStep z = y ∧ Quot.mk M_cap.vStep (M_cap.t0 z) = x)) := by
      intro a
      obtain ⟨u, huB, hau⟩ := hMcap_all a
      -- Every `u ∈ B_I` is reachable from `I.Ω` in `setTorso I.G_cap B_I` via `hBI_link`!
      have hreach_torso : ∀ u ∈ ctx.B_I, ∃ w₀ ∈ ctx.I.Ω, (setTorso ctx.I.G_cap ctx.B_I).Reachable u w₀ := by
        intro u huB
        obtain ⟨P, _⟩ := ctx.hBI_link.2.2.2 {u} (Finset.singleton_subset_iff.mpr huB) (by simp)
        let p0 := P ⟨0, by simp⟩
        have hP_start : p0.start = u := Finset.mem_singleton.mp p0.start_mem
        have hP_end : p0.finish ∈ ctx.I.Ω.toFinset := p0.finish_mem
        -- Extract a walk in `setTorso I.G_cap B_I` from `u` to `p0.finish` by induction on `L.length`!
        suffices hjump : ∀ (n : ℕ) (L : List ℕ), L.length = n → L ≠ [] → (∀ x ∈ L, x < ctx.I.G_cap.n) →
            (∀ k (hk : k + 1 < L.length), ctx.I.G_cap.adj.Adj (L[k]'(by wr_omega)) (L[k + 1]'hk)) →
            L.headD 0 ∈ ctx.B_I → L.getLastD 0 ∈ ctx.B_I →
            (setTorso ctx.I.G_cap ctx.B_I).Reachable (L.headD 0) (L.getLastD 0) by
          refine ⟨p0.finish, List.mem_toFinset.mp hP_end, ?_⟩
          have hwalk_props : ∀ {a b : ℕ} (q : ctx.I.G_cap.adj.Walk a b), a < ctx.I.G_cap.n →
              q.support ≠ [] ∧ (∀ x ∈ q.support, x < ctx.I.G_cap.n) ∧
              (∀ k (hk : k + 1 < q.support.length),
                ctx.I.G_cap.adj.Adj (q.support[k]'(by wr_omega)) (q.support[k + 1]'hk)) ∧
              q.support.headD 0 = a ∧ q.support.getLastD 0 = b := by
            intro a b q; induction q with
            | nil =>
              intro ha; refine ⟨by simp, by simp [ha], fun k hk => by simp at hk, rfl, rfl⟩
            | @cons x y z hxy q' ih =>
              intro hx
              have hy : y < ctx.I.G_cap.n := by
                obtain ⟨_, ed, hed, hj⟩ := hxy
                have hv := ctx.I.G_cap_isValid ed hed
                rcases hj with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact hv.2; exact hv.1
              obtain ⟨hne', hlt', hadj', hhd', hlast'⟩ := ih hy
              refine ⟨by simp, ?_, ?_, rfl, ?_⟩
              · intro w hw; simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
                rcases hw with rfl | hw'; exact hx; exact hlt' w hw'
              · intro k hk
                cases k with
                | zero =>
                  cases hsup : q'.support with
                  | nil => exact (hne' hsup).elim
                  | cons hd tl =>
                    have : hd = y := by rw [hsup] at hhd'; exact hhd'
                    simpa [SimpleGraph.Walk.support_cons, hsup, this] using hxy
                | succ k' =>
                  have hk' : k' + 1 < q'.support.length := by
                    simp only [SimpleGraph.Walk.support_cons, List.length_cons] at hk; wr_omega
                  simpa [SimpleGraph.Walk.support_cons] using hadj' k' hk'
              · cases hsup : q'.support with
                | nil => exact (hne' hsup).elim
                | cons hd tl =>
                  rw [SimpleGraph.Walk.support_cons, hsup]
                  simpa [hsup] using hlast'
          have hu_lt : p0.start < ctx.I.G_cap.n :=
            Finset.mem_range.mp (ctx.hBI_link.2.1 (hP_start.symm ▸ huB))
          obtain ⟨hne, hlt, hadj, hhd, hlast⟩ := hwalk_props p0.walk hu_lt
          have h1 := hjump p0.walk.support.length p0.walk.support rfl hne hlt hadj
            (hhd.symm ▸ hP_start.symm ▸ huB) (hlast.symm ▸ ctx.hBI_link.1 hP_end)
          have ha : p0.walk.support.headD 0 = u := hhd.trans hP_start
          rw [ha, hlast] at h1; exact h1
        have hgetLastD_eq : ∀ (L : List ℕ) (h : L ≠ []), L.getLastD 0 = L.getLast h := by
          intro L; induction L with
          | nil => intro h; exact (h rfl).elim
          | cons a tl ih =>
            intro _
            cases tl with
            | nil => rfl
            | cons b cs => exact ih (List.cons_ne_nil _ _)
        intro n; induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro L hlenL hne hlt hadjL hhd hlast
          match L with
          | [] => exact (hne rfl).elim
          | [x] => simp [List.headD, List.getLastD]
          | x :: y :: rest =>
            simp only [List.headD_cons] at hhd ⊢
            have hlast_y : (y :: rest).getLastD 0 = (x :: y :: rest).getLastD 0 := rfl
            by_cases hyB : y ∈ ctx.B_I
            · have hxy : ctx.I.G_cap.adj.Adj x y := hadjL 0 (by simp)
              have hstep : (setTorso ctx.I.G_cap ctx.B_I).Adj x y := ⟨hxy.ne, hhd, hyB, Or.inl hxy⟩
              have hlen_y : (y :: rest).length < n := by rw [← hlenL]; simp
              have hrest : (setTorso ctx.I.G_cap ctx.B_I).Reachable y ((y :: rest).getLastD 0) :=
                ih (y :: rest).length hlen_y (y :: rest) rfl (List.cons_ne_nil _ _)
                  (fun z hz => hlt z (List.mem_cons_of_mem x hz))
                  (fun k hk => hadjL (k + 1) (by simpa using Nat.succ_lt_succ hk)) hyB
                  (hlast_y.symm ▸ hlast)
              exact hstep.reachable.trans (hlast_y ▸ hrest)
            · -- Find the FIRST index `m ≥ 1` in `(y :: rest)` that lies in `B_I`!
              have hex_m : ∃ m : ℕ, ∃ hm : m < (y :: rest).length, (y :: rest)[m]'hm ∈ ctx.B_I := by
                refine ⟨(y :: rest).length - 1, by simp, ?_⟩
                have hgl : (y :: rest)[(y :: rest).length - 1]'(by simp) = (y :: rest).getLastD 0 := by
                  rw [hgetLastD_eq (y :: rest) (List.cons_ne_nil _ _), List.getLast_eq_getElem]
                rw [hgl, hlast_y]; exact hlast
              let m := Nat.find hex_m
              have hm_spec := Nat.find_spec hex_m
              have hm_lt : m < (y :: rest).length := hm_spec.1
              have hm_B : (y :: rest)[m]'hm_lt ∈ ctx.B_I := hm_spec.2
              have hm_pos : 0 < m := by
                by_contra h0; have hm0 : m = 0 := by wr_omega
                simp only [hm0] at hm_B; exact hyB hm_B
              have hm_min : ∀ (k : ℕ) (hk : k < m), (y :: rest)[k]'(lt_trans hk hm_lt) ∉ ctx.B_I := fun k hk => by
                intro hB
                have hkm : k < Nat.find hex_m := hk
                exact Nat.find_min hex_m hkm ⟨lt_trans hk hm_lt, hB⟩
              -- `y` and `(y :: rest)[m - 1]` are connected off `B_I`!
              have hreach_off : (ctx.I.G_cap.adj.induce {w | w < ctx.I.G_cap.n ∧ w ∉ ctx.B_I}).Reachable
                  ⟨y, hlt y (by simp), hyB⟩ ⟨(y :: rest)[m - 1]'(by wr_omega), hlt _ (List.mem_cons_of_mem x (List.getElem_mem _)), hm_min (m - 1) (by wr_omega)⟩ := by
                suffices hgo : ∀ k (hk : k ≤ m - 1),
                    (ctx.I.G_cap.adj.induce {w | w < ctx.I.G_cap.n ∧ w ∉ ctx.B_I}).Reachable
                      ⟨y, hlt y (by simp), hyB⟩
                      ⟨(y :: rest)[k]'(by wr_omega), hlt _ (List.mem_cons_of_mem x (List.getElem_mem _)), hm_min k (by wr_omega)⟩ from
                  hgo (m - 1) (le_refl _)
                intro k; induction k with
                | zero => intro _; exact .refl _
                | succ k ihk =>
                  intro hk
                  refine (ihk (by wr_omega)).trans (SimpleGraph.Adj.reachable ?_)
                  exact hadjL (k + 1) (by simp only [List.length_cons] at hm_lt ⊢; wr_omega)
              have hstep : (setTorso ctx.I.G_cap ctx.B_I).Reachable x ((y :: rest)[m]'hm_lt) := by
                by_cases hxm : x = (y :: rest)[m]'hm_lt
                · rw [hxm]
                · exact SimpleGraph.Adj.reachable ⟨hxm, hhd, hm_B, Or.inr
                    ⟨y, ⟨hlt y (by simp), hyB⟩, (y :: rest)[m - 1]'(by wr_omega),
                      ⟨hlt _ (List.mem_cons_of_mem x (List.getElem_mem _)), hm_min (m - 1) (by wr_omega)⟩,
                      hreach_off, (hadjL 0 (by simp)).symm,
                      by obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by wr_omega : m ≠ 0)
                         have h1 := hadjL (m' + 1) (by simp only [List.length_cons] at hm_lt ⊢; wr_omega)
                         simpa [hm', Nat.add_sub_cancel] using h1⟩⟩
              let L' := (y :: rest).drop m
              have hL'_ne : L' ≠ [] := by simp only [L', ne_eq, List.drop_eq_nil_iff]; wr_omega
              have hL'_hd : L'.headD 0 = (y :: rest)[m]'hm_lt := by
                rw [show L' = (y :: rest)[m]'hm_lt :: (y :: rest).drop (m + 1) from List.drop_eq_getElem_cons hm_lt]
                rfl
              have hL'_last : L'.getLastD 0 = (x :: y :: rest).getLastD 0 := by
                rw [hgetLastD_eq L' hL'_ne, ← hlast_y, hgetLastD_eq (y :: rest) (List.cons_ne_nil _ _)]
                exact List.getLast_drop hL'_ne
              have htail := ih L'.length (by rw [← hlenL]; simp only [L', List.length_drop, List.length_cons]; wr_omega)
                L' rfl hL'_ne
                (fun z hz => hlt z (List.mem_cons_of_mem x (List.mem_of_mem_drop hz)))
                (fun k hk => by
                  have h1 := hadjL (m + k + 1) (by simp only [L', List.length_drop, List.length_cons] at hk ⊢; wr_omega)
                  have hget1 : (x :: y :: rest)[m + k + 1]'(by simp only [L', List.length_drop, List.length_cons] at hk ⊢; wr_omega) =
                      L'[k]'(by wr_omega) := by simp [L', List.getElem_drop]
                  have hget2 : (x :: y :: rest)[m + k + 1 + 1]'(by simp only [L', List.length_drop, List.length_cons] at hk ⊢; wr_omega) =
                      L'[k + 1]'hk := by
                    simp only [L', List.getElem_drop, show m + k + 1 + 1 = (m + (k + 1)) + 1 by wr_omega,
                      List.getElem_cons_succ]
                  rwa [hget1, hget2] at h1)
                (hL'_hd.symm ▸ hm_B) (hL'_last.symm ▸ hlast)
              exact hstep.trans (by rwa [hL'_hd, hL'_last] at htail)
      obtain ⟨w₀, hw₀Ω, ⟨p⟩⟩ := hreach_torso u huB
      -- Walk along `p` using `hstep_torso`, then along `f_out` to `ctx.f_out`:
      have hwalk_p : ∀ {u1 u2 : ℕ} (q : (setTorso ctx.I.G_cap ctx.B_I).Walk u1 u2)
          (z1 z2 : Fin M_cap.F), M_cap.lab z1 = some u1 → M_cap.lab z2 = some u2 →
          ∃ w : M_cap.toMap.graph.Walk (Quot.mk M_cap.vStep z1) (Quot.mk M_cap.vStep z2),
            ∀ x y, s(x, y) ∈ w.edges → ∃ z : Fin M_cap.F, keepSimple z ∧
              ((Quot.mk M_cap.vStep z = x ∧ Quot.mk M_cap.vStep (M_cap.t0 z) = y) ∨
               (Quot.mk M_cap.vStep z = y ∧ Quot.mk M_cap.vStep (M_cap.t0 z) = x)) := by
        intro u1 u2 q; induction q with
        | nil =>
          intro z1 z2 hz1 hz2
          have hsv : Quot.mk M_cap.vStep z1 = Quot.mk M_cap.vStep z2 := hMcap_v.2.2 z1 z2 _ hz1 hz2
          exact ⟨SimpleGraph.Walk.nil.copy rfl hsv, fun _ _ h => by simp at h⟩
        | @cons a0 b0 c0 hab rest ih =>
          intro z1 z2 hz1 hz2
          obtain ⟨zb, hzb⟩ := (hMcap_nodes b0).mpr hab.2.2.1
          obtain ⟨ze, hze_k, hadj_q, hze_ends⟩ := hstep_torso hab z1 zb hz1 hzb
          obtain ⟨w_rest, hw_rest⟩ := ih zb z2 hzb hz2
          refine ⟨SimpleGraph.Walk.cons hadj_q w_rest, fun x y hxy => ?_⟩
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hxy
          rcases hxy with hhead | htail
          · rw [Sym2.eq_iff] at hhead
            rcases hhead with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨ze, hze_k, hze_ends⟩
            · exact ⟨ze, hze_k, hze_ends.symm⟩
          · exact hw_rest x y htail
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw₀Ω
      obtain ⟨w1, hw1⟩ := hwalk_p p a (M_cap.faceStep^[j] ctx.f_out) hau (hMcap_fout_lab ⟨j, hj⟩)
      -- Walk backward from `faceStep^[j] f_out` to `f_out` along `f_out` edges (all `keepSimple`!):
      have hwalk_out : ∀ k, ∃ w : M_cap.toMap.graph.Walk (Quot.mk M_cap.vStep (M_cap.faceStep^[k] ctx.f_out))
            (Quot.mk M_cap.vStep ctx.f_out),
          ∀ x y, s(x, y) ∈ w.edges → ∃ z : Fin M_cap.F, keepSimple z ∧
            ((Quot.mk M_cap.vStep z = x ∧ Quot.mk M_cap.vStep (M_cap.t0 z) = y) ∨
             (Quot.mk M_cap.vStep z = y ∧ Quot.mk M_cap.vStep (M_cap.t0 z) = x)) := by
        intro k; induction k with
        | zero => exact ⟨.nil, fun _ _ h => by simp at h⟩
        | succ k ih =>
          obtain ⟨w_k, hw_k⟩ := ih
          let zk := M_cap.faceStep^[k] ctx.f_out
          have hzk_k : keepSimple zk := hks_fout zk (M_cap.sameFace_faceStep_iterate ctx.f_out k)
          have hlab_k := hMcap_fout_lab ⟨k % ctx.I.Ω.length, Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega)⟩
          have hlab_k1 := hMcap_fout_lab ⟨(k + 1) % ctx.I.Ω.length, Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega)⟩
          have hmod_k : M_cap.faceStep^[k % ctx.I.Ω.length] ctx.f_out = zk := by
            have := M_cap.toMap.faceStep_iterate_mod_faceLength ctx.f_out k; rwa [hMcap_fout_len] at this
          have hmod_k1 : M_cap.faceStep^[(k + 1) % ctx.I.Ω.length] ctx.f_out = M_cap.faceStep zk := by
            have := M_cap.toMap.faceStep_iterate_mod_faceLength ctx.f_out (k + 1)
            rw [hMcap_fout_len, Function.iterate_succ_apply' M_cap.faceStep] at this; exact this
          rw [hmod_k] at hlab_k; rw [hmod_k1] at hlab_k1
          have hne_q : Quot.mk M_cap.vStep (M_cap.faceStep zk) ≠ Quot.mk M_cap.vStep zk := fun h => by
            have hEq := Option.some.inj (hlab_k1.symm.trans ((hMcap_v.lab_eq_of_sameVertex h).trans hlab_k))
            have hmod_eq : (k + 1) % ctx.I.Ω.length = k % ctx.I.Ω.length :=
              (List.Nodup.getElem_inj_iff ctx.hD.1.2.1).mp hEq
            have h4 := ctx.hΩ4
            have hlt : k % ctx.I.Ω.length < ctx.I.Ω.length := Nat.mod_lt _ (by wr_omega)
            rw [show (k + 1) % ctx.I.Ω.length = (k % ctx.I.Ω.length + 1) % ctx.I.Ω.length from (Nat.mod_add_mod k _ 1).symm] at hmod_eq
            by_cases hl : k % ctx.I.Ω.length + 1 < ctx.I.Ω.length
            · rw [Nat.mod_eq_of_lt hl] at hmod_eq; wr_omega
            · rw [show k % ctx.I.Ω.length + 1 = ctx.I.Ω.length by wr_omega, Nat.mod_self] at hmod_eq; wr_omega
          have hsv_t0 : Quot.mk M_cap.vStep (M_cap.t0 zk) = Quot.mk M_cap.vStep (M_cap.faceStep zk) :=
            M_cap.sameVertex_t1 (M_cap.t0 zk)
          have hadj_q : M_cap.toMap.graph.Adj (Quot.mk M_cap.vStep (M_cap.faceStep zk)) (Quot.mk M_cap.vStep zk) :=
            ⟨hne_q, zk, Or.inr ⟨rfl, hsv_t0⟩⟩
          rw [Function.iterate_succ_apply' M_cap.faceStep k ctx.f_out]
          refine ⟨SimpleGraph.Walk.cons hadj_q w_k, fun x y hxy => ?_⟩
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hxy
          rcases hxy with hhead | htail
          · rw [Sym2.eq_iff] at hhead
            rcases hhead with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨zk, hzk_k, Or.inr ⟨rfl, hsv_t0⟩⟩
            · exact ⟨zk, hzk_k, Or.inl ⟨rfl, hsv_t0⟩⟩
          · exact hw_k x y htail
      obtain ⟨w2, hw2⟩ := hwalk_out j
      refine ⟨w1.append w2, fun x y hxy => ?_⟩
      rw [SimpleGraph.Walk.edges_append, List.mem_append] at hxy
      rcases hxy with h | h; exact hw1 x y h; exact hw2 x y h
    intro a b _ _
    obtain ⟨wa, hwa⟩ := hreach_fout a
    obtain ⟨wb, hwb⟩ := hreach_fout b
    refine ⟨wa.append wb.reverse, fun x y hxy => ?_⟩
    rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse, List.mem_append, List.mem_reverse] at hxy
    rcases hxy with h | h; exact hwa x y h; exact hwb x y h
  -- Peel `M_cap` down to `M_simp` via `peelToConnectedSubgraph_rot_sf`!
  obtain ⟨M_simp, e_s, hMsimp_v, hMsimp_χ, hlab_s, ht0_s, ht2_s, hsv_s, hse_s, hface_s, hrot_s, hsf_s⟩ :=
    M_cap.peelToConnectedSubgraph_rot_sf hMcap_v hMcap_χ hks_se hks_ne hks_conn
  let f_out_s : Fin M_simp.F := e_s ⟨ctx.f_out, hks_fout ctx.f_out (M_cap.sameFace_refl _)⟩
  obtain ⟨hfout_s_iter, hfout_s_fl, hfout_s_sf, _⟩ :=
    hface_s ⟨ctx.f_out, hks_fout ctx.f_out (M_cap.sameFace_refl _)⟩ hks_fout
  have hCD_s_props := peel_sameFaceSide_iff hMcap_v hMcap_χ hMsimp_v hMsimp_χ hks_se e_s ht0_s ht2_s hsv_s hse_s hrot_s
    ctx.hACV.hCD_cyc hks_CD
  let C_D_s : List (Fin M_simp.F) := ctx.C_D.pmap (fun c hc => e_s ⟨c, hks_CD c hc⟩) (fun _ h => h)
  -- Helper: `onFOut` in `M_simp` matches `onFOut` in `M_cap`:
  have honFOut_s_iff : ∀ z : {z : Fin M_cap.F // keepSimple z},
      (∃ i : Fin ctx.I.Ω.length, M_simp.SameEdge (e_s z) (M_simp.faceStep^[i.1] f_out_s)) ↔ onFOut z.1 := by
    intro z
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have h1 : M_simp.faceStep^[i.1] f_out_s = e_s (e_s.symm (M_simp.faceStep^[i.1] f_out_s)) := (e_s.apply_symm_apply _).symm
      rw [h1, hse_s, hfout_s_iter i.1] at hi; exact hi
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have h1 : M_simp.faceStep^[i.1] f_out_s = e_s (e_s.symm (M_simp.faceStep^[i.1] f_out_s)) := (e_s.apply_symm_apply _).symm
      rw [h1, hse_s, hfout_s_iter i.1]; exact hi
  -- Build `D_cap : ExteriorDiskDrawing (setTorso I.G_cap B_I) B_I I.Ω B_I (setTorso I.G_cap B_I) none` on `M_simp`!
  have hMsimp_all : ∀ z : Fin M_simp.F, ∃ u ∈ ctx.B_I, M_simp.lab z = some u := fun z => by
    obtain ⟨u, hu, hl⟩ := hMcap_all (e_s.symm z).1
    exact ⟨u, hu, by rw [← e_s.apply_symm_apply z, hlab_s]; exact hl⟩
  have hMsimp_nodes : ∀ u, M_simp.IsNode u ↔ u ∈ ctx.B_I := fun u => by
    constructor
    · rintro ⟨z, hz⟩; obtain ⟨u', hu', hl'⟩ := hMsimp_all z; exact Option.some.inj (hz.symm.trans hl') ▸ hu'
    · intro huB
      by_cases huΩ : u ∈ ctx.I.Ω
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp huΩ
        refine ⟨M_simp.faceStep^[i] f_out_s, ?_⟩
        rw [← e_s.apply_symm_apply (M_simp.faceStep^[i] f_out_s), hlab_s, hfout_s_iter i]
        exact hMcap_fout_lab ⟨i, hi⟩
      · have h4 := ctx.hBI_4 {u} (Finset.singleton_nonempty u) (Finset.singleton_subset_iff.mpr huB)
          (Finset.disjoint_singleton_left.mpr (by simpa using huΩ))
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by wr_omega : 0 < (torsoNbrs ctx.I.G_cap ctx.B_I {u}).card)
        simp only [torsoNbrs, Finset.mem_filter, Finset.mem_singleton] at hv
        obtain ⟨hvB, hne, w0, hw0_eq, hadj⟩ := hv
        rw [hw0_eq] at hadj
        obtain ⟨z0, hz0_u, hz0_v, hz0_no⟩ := ctx.torso_adj_nonFOut_in_Rcap hadj
        have hz0_u' : M_cap.lab z0 = some u := by simp [M_cap, hz0_u, (ctx.hinv_BI u huB).2]
        have hz0_v' : M_cap.lab (M_cap.t0 z0) = some v := by simp [M_cap, hz0_v, (ctx.hinv_BI v hvB).2]
        have hz0_nl : isNonLoop z0 := by
          dsimp only [isNonLoop, Phase4Ctx.isNonLoop]
          rw [Option.some.inj ((hMcap_lab z0).symm.trans hz0_u'),
            Option.some.inj ((hMcap_lab _).symm.trans hz0_v')]; exact hadj.ne
        obtain ⟨w, hw_k, _, hw_ends, _⟩ := hks_nonRim_of_pair z0 (fun ⟨i, hi⟩ => hz0_no i hi) hz0_nl
        dsimp only [endsOf, Phase4Ctx.endsOf] at hw_ends
        rw [Option.some.inj ((hMcap_lab z0).symm.trans hz0_u'),
          Option.some.inj ((hMcap_lab _).symm.trans hz0_v'), Sym2.eq_iff] at hw_ends
        rcases hw_ends with ⟨hw1, _⟩ | ⟨_, hw2⟩
        · exact ⟨e_s ⟨w, hw_k⟩, (hlab_s _).trans ((hMcap_lab w).trans (congrArg some hw1))⟩
        · exact ⟨M_simp.t0 (e_s ⟨w, hw_k⟩), by
            rw [← e_s.apply_symm_apply (M_simp.t0 _), hlab_s, ht0_s, hMcap_lab]; exact congrArg some hw2⟩
  let D_cap : ExteriorDiskDrawing (setTorso ctx.I.G_cap ctx.B_I) ctx.B_I ctx.I.Ω
      ctx.B_I (setTorso ctx.I.G_cap ctx.B_I) none :=
    { map := M_simp
      isValid := hMsimp_v
      eulerChar := hMsimp_χ
      all_labeled := hMsimp_all
      isNode_iff := hMsimp_nodes
      f_out := f_out_s
      hΩ_len := ctx.hΩ4
      hΩ_nd := ctx.hD.1.2.1
      hΩ_sub := fun v hv => ctx.hBI_link.1 (List.mem_toFinset.mpr hv)
      f_out_len := hfout_s_fl.trans hMcap_fout_len
      f_out_lab := fun i => by
        rw [← e_s.apply_symm_apply (M_simp.faceStep^[i.1] f_out_s), hlab_s, hfout_s_iter i.1]
        exact hMcap_fout_lab i
      f_in := none
      f_in_none := fun _ => rfl
      f_in_some := fun _ h => by cases h
      extEdge := fun u v hadj => by
        obtain ⟨z0, hz0_u, hz0_v, hz0_no⟩ := ctx.torso_adj_nonFOut_in_Rcap hadj
        have hz0_u' : M_cap.lab z0 = some u := by simp [M_cap, hz0_u, (ctx.hinv_BI u hadj.2.1).2]
        have hz0_v' : M_cap.lab (M_cap.t0 z0) = some v := by simp [M_cap, hz0_v, (ctx.hinv_BI v hadj.2.2.1).2]
        have hz0_nl : isNonLoop z0 := by
          dsimp only [isNonLoop, Phase4Ctx.isNonLoop]
          rw [Option.some.inj ((hMcap_lab z0).symm.trans hz0_u'),
            Option.some.inj ((hMcap_lab _).symm.trans hz0_v')]; exact hadj.ne
        obtain ⟨w, hw_k, hw_no, hw_ends, _⟩ := hks_nonRim_of_pair z0 (fun ⟨i, hi⟩ => hz0_no i hi) hz0_nl
        dsimp only [endsOf, Phase4Ctx.endsOf] at hw_ends
        rw [Option.some.inj ((hMcap_lab z0).symm.trans hz0_u'),
          Option.some.inj ((hMcap_lab _).symm.trans hz0_v'), Sym2.eq_iff] at hw_ends
        have hno_s : ∀ i : Fin ctx.I.Ω.length, ¬ M_simp.SameEdge (e_s ⟨w, hw_k⟩) (M_simp.faceStep^[i.1] f_out_s) :=
          fun i hi => hw_no ((honFOut_s_iff ⟨w, hw_k⟩).mp ⟨i, hi⟩)
        rcases hw_ends with ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩
        · refine ⟨e_s ⟨w, hw_k⟩, (hlab_s _).trans ((hMcap_lab w).trans (congrArg some hw1)), ?_, hno_s, fun _ _ h => by cases h⟩
          rw [← e_s.apply_symm_apply (M_simp.t0 _), hlab_s, ht0_s, hMcap_lab]; exact congrArg some hw2
        · refine ⟨M_simp.t0 (e_s ⟨w, hw_k⟩), ?_, ?_, fun i hi => hno_s i ((M_simp.sameEdge_t0 _).trans hi), fun _ _ h => by cases h⟩
          · rw [← e_s.apply_symm_apply (M_simp.t0 _), hlab_s, ht0_s, hMcap_lab]; exact congrArg some hw2
          · rw [hMsimp_v.1.t0_t0]; exact (hlab_s _).trans ((hMcap_lab w).trans (congrArg some hw1))
      nonRim_simple := fun z hno _ => by
        let w := e_s.symm z
        have hz_eq : z = e_s w := (e_s.apply_symm_apply z).symm
        have hw_no : ¬ onFOut w.1 := fun ho => by
          obtain ⟨i, hi⟩ := (honFOut_s_iff w).mpr ho; exact hno i (hz_eq.symm ▸ hi)
        have hw_nl : isNonLoop w.1 := (w.2.resolve_left hw_no).2.1
        let u := ctx.D.psiFromAlgo ctx.hD (LiftInputData.flagLab ctx.R_cap w.1)
        let v := ctx.D.psiFromAlgo ctx.hD (LiftInputData.flagLab ctx.R_cap (M_cap.t0 w.1))
        refine ⟨u, v, hz_eq ▸ (hlab_s w).trans (hMcap_lab w.1), ?_, hMcap_adj_torso w.1 u v (hMcap_lab w.1) (hMcap_lab _) hw_nl⟩
        rw [hz_eq, ← e_s.apply_symm_apply (M_simp.t0 _), hlab_s, ht0_s]; exact hMcap_lab _
      nonRim_unique := fun z₁ z₂ hno₁ _ hno₂ _ u v h1u h1v h2uv => by
        let w₁ := e_s.symm z₁; let w₂ := e_s.symm z₂
        have hz₁ : z₁ = e_s w₁ := (e_s.apply_symm_apply z₁).symm
        have hz₂ : z₂ = e_s w₂ := (e_s.apply_symm_apply z₂).symm
        have hw₁_no : ¬ onFOut w₁.1 := fun ho => by obtain ⟨i, hi⟩ := (honFOut_s_iff w₁).mpr ho; exact hno₁ i (hz₁.symm ▸ hi)
        have hw₂_no : ¬ onFOut w₂.1 := fun ho => by obtain ⟨i, hi⟩ := (honFOut_s_iff w₂).mpr ho; exact hno₂ i (hz₂.symm ▸ hi)
        have h1_u' : ctx.D.psiFromAlgo ctx.hD (LiftInputData.flagLab ctx.R_cap w₁.1) = u :=
          Option.some.inj (((hMcap_lab w₁.1).symm.trans ((hlab_s w₁).symm.trans (hz₁ ▸ h1u))))
        have h1_v' : ctx.D.psiFromAlgo ctx.hD (LiftInputData.flagLab ctx.R_cap (M_cap.t0 w₁.1)) = v := by
          have := hz₁ ▸ h1v
          rw [← e_s.apply_symm_apply (M_simp.t0 _), hlab_s, ht0_s, hMcap_lab] at this
          exact Option.some.inj this
        have h2_ends : endsOf w₁.1 = endsOf w₂.1 := by
          dsimp only [endsOf, Phase4Ctx.endsOf]; rw [h1_u', h1_v']
          have h2a : M_cap.lab w₂.1 = M_simp.lab z₂ := by rw [hz₂, hlab_s]
          have h2b : M_cap.lab (M_cap.t0 w₂.1) = M_simp.lab (M_simp.t0 z₂) := by
            rw [hz₂, ← e_s.apply_symm_apply (M_simp.t0 _), hlab_s, ht0_s]
          rcases h2uv with ⟨h2u, h2v⟩ | ⟨h2v, h2u⟩
          · rw [Option.some.inj ((hMcap_lab _).symm.trans (h2a.trans h2u)),
              Option.some.inj ((hMcap_lab _).symm.trans (h2b.trans h2v))]
          · rw [Option.some.inj ((hMcap_lab _).symm.trans (h2a.trans h2v)),
              Option.some.inj ((hMcap_lab _).symm.trans (h2b.trans h2u)), Sym2.eq_swap]
        have hk1 := (w₁.2.resolve_left hw₁_no).2.2
        have hk2 := (w₂.2.resolve_left hw₂_no).2.2
        rw [hz₁, hz₂, hse_s]
        rw [← h2_ends] at hk2
        split_ifs at hk1 hk2 with h1 h2 h3
        · exact hk1.trans hk2.symm
        · exact hk1.trans hk2.symm
        · exact hk1.trans hk2.symm
      hV_sub := Finset.Subset.rfl
      hH_ext := fun _ _ _ _ h => Or.inl h
      hH_vortex_sep := fun _ _ _ hv hnot => (hnot hv).elim }
  exact ⟨⟨hMcap_v, hMcap_lab, keepSimple, hks_se, hks_CD, fun _ h => Or.inl h, hks_nonRim_of_pair,
    D_cap, e_s, hlab_s, ht0_s, ht2_s, hsf_s, hfout_s_sf, hCD_s_props⟩⟩

private structure AnnulusStage2Data (ctx : Phase4Ctx) (RN : RNewData ctx)
    (S1 : AnnulusStage1Data ctx RN) where
  hC4 : 4 ≤ ctx.I.C.length
  h4_simple : ∀ U : Finset ℕ, U.Nonempty → U ⊆ ctx.B_I → Disjoint U ctx.I.Ω.toFinset →
    4 ≤ (simpleNbrs (setTorso ctx.I.G_cap ctx.B_I) ctx.B_I U).card
  hkeepC'_se : ∀ a b, S1.D_cap.map.SameEdge a b → (ctx.keepC' S1.D_cap.map a ↔ ctx.keepC' S1.D_cap.map b)
  hfout_keepC' : ∀ w, S1.D_cap.map.SameFace S1.D_cap.f_out w → ctx.keepC' S1.D_cap.map w
  M₁ : NodeMap
  e₁ : {z : Fin S1.D_cap.map.F // ctx.keepC' S1.D_cap.map z} ≃ Fin M₁.F
  f_out1 : Fin M₁.F
  f_C1 : Fin M₁.F
  hM₁v : M₁.IsValid
  hM₁χ : M₁.eulerChar = 2
  hlab₁ : ∀ z, M₁.lab (e₁ z) = S1.D_cap.map.lab z.1
  ht0₁ : ∀ z, (e₁.symm (M₁.t0 (e₁ z))).1 = S1.D_cap.map.t0 z.1
  ht2₁ : ∀ z, (e₁.symm (M₁.t2 (e₁ z))).1 = S1.D_cap.map.t2 z.1
  hface₁_fout_iter : ∀ k : ℕ,
    (e₁.symm (M₁.faceStep^[k] f_out1)).1 = S1.D_cap.map.faceStep^[k] S1.D_cap.f_out
  hsf₁ : ∀ a b : {z : Fin S1.D_cap.map.F // ctx.keepC' S1.D_cap.map z},
    Relation.EqvGen (S1.D_cap.map.toMap.faceStepOff (ctx.keepC' S1.D_cap.map)) a.1 b.1 → M₁.SameFace (e₁ a) (e₁ b)
  hf_C1_ne_out : ¬ M₁.SameFace f_out1 f_C1
  hf_C1_fl : M₁.faceLength f_C1 = ctx.I.C.length
  hf_C1_lab : ∀ i : Fin ctx.I.C.length, M₁.lab (M₁.faceStep^[i.1] f_C1) = some ctx.I.C[i]
  hCD_s_keepC' : ∀ c ∈ ctx.C_D.pmap (fun c hc => S1.e_s ⟨c, S1.hks_CD c hc⟩) (fun _ h => h), ctx.keepC' S1.D_cap.map c
  hCD1_props :
    let C_D_s := ctx.C_D.pmap (fun c hc => S1.e_s ⟨c, S1.hks_CD c hc⟩) (fun _ h => h)
    let C_D1 := C_D_s.pmap (fun c hc => e₁ ⟨c, hCD_s_keepC' c hc⟩) (fun _ h => h)
    M₁.toMap.IsCycle C_D1 ∧
    (∀ z, M₁.toMap.OnCycle C_D1 z ↔ S1.D_cap.map.toMap.OnCycle C_D_s (e₁.symm z).1) ∧
    (∀ a b, M₁.toMap.SameFaceSide C_D1 a b ↔
      S1.D_cap.map.toMap.SameFaceSide C_D_s (e₁.symm a).1 (e₁.symm b).1)
  hf_C1_sideIn : ctx.M_cap.toMap.SameFaceSide ctx.C_D ctx.f_in (S1.e_s.symm (e₁.symm f_C1).1).1
  hCD1_in :
    let C_D_s := ctx.C_D.pmap (fun c hc => S1.e_s ⟨c, S1.hks_CD c hc⟩) (fun _ h => h)
    let C_D1 := C_D_s.pmap (fun c hc => e₁ ⟨c, hCD_s_keepC' c hc⟩) (fun _ h => h)
    ∀ c ∈ C_D1, M₁.toMap.SameFaceSide C_D1 f_C1 c

private theorem build_annulus_stage2 (ctx : Phase4Ctx) (RN : RNewData ctx)
    (S1 : AnnulusStage1Data ctx RN) : Nonempty (AnnulusStage2Data ctx RN S1) := by
  classical
  let M_cap := ctx.M_cap
  let M_simp := S1.D_cap.map
  let D_cap := S1.D_cap
  let f_out_s := S1.D_cap.f_out
  let e_s := S1.e_s
  let hMcap_lab := S1.hMcap_lab
  let hks_CD := S1.hks_CD
  let hMsimp_v := S1.D_cap.isValid
  let hMsimp_χ := S1.D_cap.eulerChar
  let hlab_s := S1.hlab_s
  let ht0_s := S1.ht0_s
  let hfout_s_sf := S1.hfout_s_sf
  let hCD_s_props := S1.hCD_s_props
  let C_D_s : List (Fin M_simp.F) := ctx.C_D.pmap (fun c hc => e_s ⟨c, hks_CD c hc⟩) (fun _ h => h)
  obtain ⟨_, hC4⟩ := ctx.I.four_le_Ω_and_C
  have hC_sub : ∀ v ∈ ctx.I.C, v ∈ ctx.B_I := fun v hv => ctx.hM_cyl_B ▸ ctx.M_cyl.hC_sub v hv
  have hC'_sub : ∀ v ∈ ctx.I.C', v ∈ ctx.B_I := fun v hv => ctx.hM_cyl_B ▸ ctx.M_cyl.hC'_sub v hv
  have hC'_disj_Ω : ∀ v ∈ ctx.I.C', v ∉ ctx.I.Ω := fun v hv hΩ => by
    dsimp only [LiftInput.C'] at hv
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv
    have h2 := ctx.I.hSJ.2.2 _ hΩ; dsimp only at h2; wr_omega
  have hC_adj : ∀ r : Fin ctx.I.C.length,
      (setTorso ctx.I.G_cap ctx.B_I).Adj ctx.I.C[r]
        (ctx.I.C[(r.1 + 1) % ctx.I.C.length]'(Nat.mod_lt _ (by wr_omega))) := fun r =>
    ⟨(ctx.I.G_cap_adj_C_step r).ne, hC_sub _ (List.getElem_mem _), hC_sub _ (List.getElem_mem _), Or.inl (ctx.I.G_cap_adj_C_step r)⟩
  have hC'_nbrs := setTorso_adj_C'_iff ctx.I hC_sub hC'_sub
  have h4_simple : ∀ U : Finset ℕ, U.Nonempty → U ⊆ ctx.B_I → Disjoint U ctx.I.Ω.toFinset →
      4 ≤ (simpleNbrs (setTorso ctx.I.G_cap ctx.B_I) ctx.B_I U).card := fun U hU1 hU2 hU3 => by
    have heq : simpleNbrs (setTorso ctx.I.G_cap ctx.B_I) ctx.B_I U = torsoNbrs ctx.I.G_cap ctx.B_I U := by
      ext v; simp [simpleNbrs, torsoNbrs]
    rw [heq]; exact ctx.hBI_4 U hU1 hU2 hU3
  let keepC' : Fin M_simp.F → Prop := fun z =>
    (∀ v ∈ ctx.I.C', M_simp.lab z ≠ some v) ∧ (∀ v ∈ ctx.I.C', M_simp.lab (M_simp.t0 z) ≠ some v)
  obtain ⟨hkeepC'_se, hfout_keepC', hkeepC'_conn⟩ :=
    peel_cap_keep_conn D_cap hC4 ctx.I.C'_length ctx.I.CC'_nodup hC_sub hC'_disj_Ω hC_adj hC'_nbrs
  have hkeepC'_ne : ∃ z, keepC' z := ⟨f_out_s, hfout_keepC' f_out_s (M_simp.sameFace_refl _)⟩
  obtain ⟨M₁, e₁, hM₁v, hM₁χ, hlab₁, ht0₁, ht2₁, hsv₁, hse₁, hface₁, hrot₁, hsf₁⟩ :=
    M_simp.peelToConnectedSubgraph_rot_sf hMsimp_v hMsimp_χ hkeepC'_se hkeepC'_ne hkeepC'_conn
  let f_out1 : Fin M₁.F := e₁ ⟨f_out_s, hfout_keepC' f_out_s (M_simp.sameFace_refl _)⟩
  obtain ⟨_, _, hfout1_sf, _⟩ := hface₁ ⟨f_out_s, hfout_keepC' f_out_s (M_simp.sameFace_refl _)⟩ hfout_keepC'
  obtain ⟨f_C1, hf_C1_ne_out, hf_C1_fl, hf_C1_lab⟩ :=
    peel_cap_face_C D_cap h4_simple hC4 ctx.I.C'_length ctx.I.CC'_nodup hC_sub hC'_sub hC_adj hC'_nbrs
      (fun _ => Iff.rfl) hkeepC'_se hfout_keepC' e₁ hM₁v hlab₁ ht0₁ hfout1_sf hrot₁
  -- Every flag of `C_D_s` satisfies `keepC'` (since `RN.D_I ⊆ M_cyl.V_ext = B_I \ C'`!):
  have hCD_s_keepC' : ∀ c ∈ C_D_s, keepC' c := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have hlen : C_D_s.length = ctx.C_D.length := List.length_pmap
    have hi' : i < ctx.C_D.length := hlen ▸ hi
    have hget_i : C_D_s[i]'hi = e_s ⟨ctx.C_D[i]'hi', hks_CD _ (List.getElem_mem hi')⟩ := List.getElem_pmap ..
    have hD_notC' : ∀ u ∈ RN.D_I, u ∉ ctx.I.C' := fun u hu huC' =>
      (ctx.M_cyl.hV_ext_non_dummy u (RN.hD_I_sub u hu)).1 huC'
    have hl1 : M_simp.lab (C_D_s[i]'hi) = some (RN.D_I[i]'(by rw [RN.hD_I_eq, ctx.hACV.hD_eq]; simp; exact hi')) := by
      rw [hget_i, hlab_s, hMcap_lab]; simp [RN.hD_I_eq, ctx.hACV.hD_eq]
    have hl2 : M_simp.lab (M_simp.t0 (C_D_s[i]'hi)) =
        some (RN.D_I[(i + 1) % ctx.C_D.length]'(by rw [RN.hD_I_eq, ctx.hACV.hD_eq]; simp; exact Nat.mod_lt _ ctx.hACV.hCD_cyc.1)) := by
      rw [hget_i, ← e_s.apply_symm_apply (M_simp.t0 _), hlab_s, ht0_s, hMcap_lab]
      have hsv := ctx.hACV.hCD_cyc.2.2.2 ⟨i, hi'⟩
      have h1 := ctx.hAv.lab_eq_of_sameVertex hsv; rw [ctx.hlab_eq, ctx.hlab_eq] at h1
      simp only [RN.hD_I_eq, ctx.hACV.hD_eq, List.getElem_map]
      exact congrArg (some ∘ ctx.D.psiFromAlgo ctx.hD) (Option.some.inj h1)
    refine ⟨fun v hv hEq => hD_notC' _ (List.getElem_mem _) (Option.some.inj (hl1.symm.trans hEq) ▸ hv),
      fun v hv hEq => hD_notC' _ (List.getElem_mem _) (Option.some.inj (hl2.symm.trans hEq) ▸ hv)⟩
  have hCD1_props := peel_sameFaceSide_iff hMsimp_v hMsimp_χ hM₁v hM₁χ hkeepC'_se e₁ ht0₁ ht2₁ hsv₁ hse₁ hrot₁
    hCD_s_props.1 hCD_s_keepC'
  let C_D1 : List (Fin M₁.F) := C_D_s.pmap (fun c hc => e₁ ⟨c, hCD_s_keepC' c hc⟩) (fun _ h => h)
  -- Check `f_C1` lies on `Side_in` of `C_D1` in `M₁`!
  -- Because `M₁.lab f_C1 = some I.C[0]` (which is marked in `R_cap`!) and `¬ M₁.SameFace f_out1 f_C1`,
  -- its preimage in `M_cap` lies on `Side_in` of `C_D` (by `hACV.hmark_in`)!
  have hf_C1_sideIn : M_cap.toMap.SameFaceSide ctx.C_D ctx.f_in (e_s.symm (e₁.symm f_C1).1).1 := by
    let z0 := (e_s.symm (e₁.symm f_C1).1).1
    have hl_Mcap : M_cap.lab z0 = some (ctx.I.C[0]'(by wr_omega)) := by
      have h1 := hf_C1_lab ⟨0, by wr_omega⟩
      simp only [Function.iterate_zero_apply] at h1
      have h2 := hlab₁ (e₁.symm f_C1)
      rw [Equiv.apply_symm_apply] at h2
      have h3 := hlab_s (e_s.symm (e₁.symm f_C1).1)
      rw [Equiv.apply_symm_apply] at h3
      exact (h3.symm.trans (h2.symm.trans h1))
    have hC0_mem : ctx.I.C[0]'(by wr_omega) ∈ ctx.D.C := by rw [ctx.D.C_eq ctx.hD]; exact List.getElem_mem _
    have hC0_lt : ctx.I.C[0]'(by wr_omega) < ctx.D.baseG := by
      have hltJ : ctx.I.C[0]'(by wr_omega) < ctx.I.J.n :=
        (ctx.I.hRJ_rend.2.2.2.2.1 _ ctx.I.cH_mem).2.2.1 _
          ((ctx.I.hRJ_rend.2.2.2.2.1 _ ctx.I.cH_mem).2.1 _ (List.getElem_mem _))
      unfold LiftInputData.baseG; change _ < ctx.D.J.n at hltJ; wr_omega
    have hl_A : ctx.A.lab z0 = some (ctx.I.C[0]'(by wr_omega)) := by
      have hz0B := (ctx.hDCS.1 _).mp ⟨z0, ctx.hlab_eq z0⟩
      have hEq : LiftInputData.flagLab ctx.R_cap z0 = ctx.I.C[0]'(by wr_omega) := by
        rw [← ctx.hinv_B _ hz0B, Option.some.inj ((hMcap_lab z0).symm.trans hl_Mcap)]
        exact ctx.D.psiToAlgo_of_lt_baseG ctx.hD hC0_lt
      rw [ctx.hlab_eq z0, hEq]
    have hmark : ctx.D.isMarkAlgo ctx.R_cap (ctx.I.C[0]'(by wr_omega)) = true := by
      simp only [LiftInputData.isMarkAlgo, decide_eq_true_eq]; exact Or.inl hC0_mem
    have hno_out : ∀ h : ctx.R_cap.outer < ctx.A.F, ¬ ctx.A.SameFace ⟨ctx.R_cap.outer, h⟩ z0 := fun _ ho => by
      apply hf_C1_ne_out
      have h1 : M_simp.SameFace f_out_s (e₁.symm f_C1).1 := by
        rw [← e_s.apply_symm_apply (e₁.symm f_C1).1]; exact (hfout_s_sf _).mpr ho
      rw [← e₁.apply_symm_apply f_C1]; exact (hfout1_sf _).mpr h1
    exact ctx.hACV.hmark_in _ hmark z0 hl_A hno_out
  -- Therefore EVERY `c ∈ C_D1` is on the `f_C1`-side of `C_D1` in `M₁`!
  have hCD1_in : ∀ c ∈ C_D1, M₁.toMap.SameFaceSide C_D1 f_C1 c := by
    intro c hc
    rw [hCD1_props.2.2, hCD_s_props.2.2]
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have hlen1 : C_D1.length = C_D_s.length := List.length_pmap
    have hlen_s : C_D_s.length = ctx.C_D.length := List.length_pmap
    have hget1 : (e_s.symm (e₁.symm (C_D1[i]'hi)).1).1 = ctx.C_D[i]'(hlen_s ▸ hlen1 ▸ hi) := by
      have h1 : C_D1[i]'hi = e₁ ⟨C_D_s[i]'(hlen1 ▸ hi), hCD_s_keepC' _ (List.getElem_mem _)⟩ := List.getElem_pmap ..
      have h2 : C_D_s[i]'(hlen1 ▸ hi) = e_s ⟨ctx.C_D[i]'(hlen_s ▸ hlen1 ▸ hi), hks_CD _ (List.getElem_mem _)⟩ := List.getElem_pmap ..
      have h1' : (e₁.symm (C_D1[i]'hi)).1 = C_D_s[i]'(hlen1 ▸ hi) := by
        rw [h1, Equiv.symm_apply_apply]
      rw [h1', h2, Equiv.symm_apply_apply]
    rw [hget1]
    exact Relation.EqvGen.trans _ ctx.f_in _ hf_C1_sideIn.symm (ctx.hACV.hCD_in _ (List.getElem_mem _))
  have hface₁_fout_iter : ∀ k : ℕ,
      (e₁.symm (M₁.faceStep^[k] f_out1)).1 = M_simp.faceStep^[k] f_out_s :=
    (hface₁ ⟨f_out_s, hfout_keepC' f_out_s (M_simp.sameFace_refl _)⟩ hfout_keepC').1
  exact ⟨⟨hC4, h4_simple, hkeepC'_se, hfout_keepC',
    M₁, e₁, f_out1, f_C1, hM₁v, hM₁χ, hlab₁, ht0₁, ht2₁, hface₁_fout_iter, hsf₁,
    hf_C1_ne_out, hf_C1_fl, hf_C1_lab, hCD_s_keepC', hCD1_props, hf_C1_sideIn, hCD1_in⟩⟩

private structure AnnulusStage3Data (ctx : Phase4Ctx) (RN : RNewData ctx)
    (S1 : AnnulusStage1Data ctx RN) (S2 : AnnulusStage2Data ctx RN S1) where
  M_ann : NodeMap
  e_ann :
    let C_D_s := ctx.C_D.pmap (fun c hc => S1.e_s ⟨c, S1.hks_CD c hc⟩) (fun _ h => h)
    let C_D1 := C_D_s.pmap (fun c hc => S2.e₁ ⟨c, S2.hCD_s_keepC' c hc⟩) (fun _ h => h)
    {z : Fin S2.M₁.F // S2.M₁.toMap.SameFaceSide C_D1 S2.f_C1 z ∨
      S2.M₁.toMap.SameFaceSide C_D1 S2.f_C1 (S2.M₁.t2 z)} ≃ Fin M_ann.F
  f_D_ann : Fin M_ann.F
  f_C_ann : Fin M_ann.F
  hMann_v : M_ann.IsValid
  hMann_χ : M_ann.eulerChar = 2
  hlab_ann : ∀ z, M_ann.lab (e_ann z) = S2.M₁.lab z.1
  hf_ann_ne : ¬ M_ann.SameFace f_D_ann f_C_ann
  hf_D_ann_app : M_ann.AppearsAround f_D_ann RN.D_I
  hf_C_ann_app : M_ann.AppearsAround f_C_ann ctx.I.C
  hD_I_len :
    let C_D_s := ctx.C_D.pmap (fun c hc => S1.e_s ⟨c, S1.hks_CD c hc⟩) (fun _ h => h)
    let C_D1 := C_D_s.pmap (fun c hc => S2.e₁ ⟨c, S2.hCD_s_keepC' c hc⟩) (fun _ h => h)
    RN.D_I.length = C_D1.length
  hCD1_lab :
    let C_D_s := ctx.C_D.pmap (fun c hc => S1.e_s ⟨c, S1.hks_CD c hc⟩) (fun _ h => h)
    let C_D1 := C_D_s.pmap (fun c hc => S2.e₁ ⟨c, S2.hCD_s_keepC' c hc⟩) (fun _ h => h)
    ∀ i : Fin C_D1.length, S2.M₁.lab C_D1[i] = some (RN.D_I[i.1]'(hD_I_len.symm ▸ i.2))
  hface_ann :
    let C_D_s := ctx.C_D.pmap (fun c hc => S1.e_s ⟨c, S1.hks_CD c hc⟩) (fun _ h => h)
    let C_D1 := C_D_s.pmap (fun c hc => S2.e₁ ⟨c, S2.hCD_s_keepC' c hc⟩) (fun _ h => h)
    ∀ (f : Fin S2.M₁.F), S2.M₁.toMap.SameFaceSide C_D1 S2.f_C1 f →
      ∃ (hf_k : S2.M₁.toMap.SameFaceSide C_D1 S2.f_C1 f ∨ S2.M₁.toMap.SameFaceSide C_D1 S2.f_C1 (S2.M₁.t2 f)),
        ¬ M_ann.SameFace f_D_ann (e_ann ⟨f, hf_k⟩) ∧
        (∀ k, (e_ann.symm (M_ann.faceStep^[k] (e_ann ⟨f, hf_k⟩))).1 = S2.M₁.faceStep^[k] f) ∧
        M_ann.faceLength (e_ann ⟨f, hf_k⟩) = S2.M₁.faceLength f ∧
        (∀ z, M_ann.SameFace (e_ann ⟨f, hf_k⟩) (e_ann z) ↔ S2.M₁.SameFace f z.1) ∧
        (∀ L, S2.M₁.AppearsAround f L → M_ann.AppearsAround (e_ann ⟨f, hf_k⟩) L)
  V_in : Finset ℕ
  hV_in_sub : V_in ⊆ ctx.M_cyl.V_ext
  hMann_nodes : ∀ u, M_ann.IsNode u ↔ u ∈ V_in
  hM₁_side_iff :
    let C_D_s := ctx.C_D.pmap (fun c hc => S1.e_s ⟨c, S1.hks_CD c hc⟩) (fun _ h => h)
    let C_D1 := C_D_s.pmap (fun c hc => S2.e₁ ⟨c, S2.hCD_s_keepC' c hc⟩) (fun _ h => h)
    ∀ z : Fin S2.M₁.F,
      S2.M₁.toMap.SameFaceSide C_D1 S2.f_C1 z ↔
        ctx.M_cap.toMap.SameFaceSide ctx.C_D ctx.f_in (S1.e_s.symm (S2.e₁.symm z).1).1
  hV_inter : ∀ u, u ∈ RN.V_out ∧ u ∈ V_in ↔ u ∈ RN.D_I
  P_ann : Graph
  hP_ann_n : P_ann.n = ctx.I.M_graph.n
  hP_ann_valid : P_ann.IsValid
  hP_ann_drawn : ∀ u v, P_ann.adj.Adj u v →
    ∃ z : Fin M_ann.F, M_ann.lab z = some u ∧ M_ann.lab (M_ann.t0 z) = some v
  hP_ann_verts : ∀ u v, P_ann.adj.Adj u v → u ∈ V_in ∧ v ∈ V_in
  hP_ann_of_Mcap_sideIn : ∀ z : Fin ctx.M_cap.F, ctx.sideInEdge z →
    ∀ u v, u ∈ ctx.M_cyl.V_ext → v ∈ ctx.M_cyl.V_ext →
    ctx.M_cap.lab z = some u → ctx.M_cap.lab (ctx.M_cap.t0 z) = some v → u ≠ v → P_ann.adj.Adj u v
  hmark_edge_in_P_ann : ∀ u v, ctx.M_cyl.E_ext.Adj u v →
    (IsMark ctx.I ctx.M_cyl u ∨ IsMark ctx.I ctx.M_cyl v) → P_ann.adj.Adj u v
  hmark_in_Vin : ∀ m ∈ ctx.M_cyl.V_ext, IsMark ctx.I ctx.M_cyl m → m ∈ V_in

private theorem build_annulus_stage3 (ctx : Phase4Ctx) (RN : RNewData ctx)
    (S1 : AnnulusStage1Data ctx RN) (S2 : AnnulusStage2Data ctx RN S1) :
    Nonempty (AnnulusStage3Data ctx RN S1 S2) := by
  classical
  let M_cap := ctx.M_cap
  let onFOut := ctx.onFOut
  let endsOf := ctx.endsOf
  let isNonLoop := ctx.isNonLoop
  let sideInEdge := ctx.sideInEdge
  let M_simp := S1.D_cap.map
  let e_s := S1.e_s
  let keepSimple := S1.keepSimple
  let hMcap_lab := S1.hMcap_lab
  let hks_CD := S1.hks_CD
  let hks_nonRim_of_pair := S1.hks_nonRim_of_pair
  let hlab_s := S1.hlab_s
  let ht0_s := S1.ht0_s
  let ht2_s := S1.ht2_s
  let hCD_s_props := S1.hCD_s_props
  let hMsimp_all := S1.D_cap.all_labeled
  let C_D_s : List (Fin M_simp.F) := ctx.C_D.pmap (fun c hc => e_s ⟨c, hks_CD c hc⟩) (fun _ h => h)
  let keepC' := ctx.keepC' M_simp
  let M₁ := S2.M₁
  let e₁ := S2.e₁
  let f_C1 := S2.f_C1
  let hM₁v := S2.hM₁v
  let hM₁χ := S2.hM₁χ
  let hlab₁ := S2.hlab₁
  let ht0₁ := S2.ht0₁
  let ht2₁ := S2.ht2₁
  let hf_C1_fl := S2.hf_C1_fl
  let hf_C1_lab := S2.hf_C1_lab
  let hCD_s_keepC' := S2.hCD_s_keepC'
  let hCD1_props := S2.hCD1_props
  let hf_C1_sideIn := S2.hf_C1_sideIn
  let hCD1_in := S2.hCD1_in
  let C_D1 : List (Fin M₁.F) := C_D_s.pmap (fun c hc => e₁ ⟨c, hCD_s_keepC' c hc⟩) (fun _ h => h)
  have hfo_len := ctx.hDM.2.1.2.1
  obtain ⟨M_ann, e_ann, f_D_ann, hMann_v, hMann_χ, hlab_ann, ht0_ann, _, _, _,
    hfl_D_ann, hiter_D_ann, hface_ann⟩ :=
    M₁.peel_to_side_of_cycle hM₁v hM₁χ hCD1_props.1 hCD1_in
  obtain ⟨hfC1_k, hf_ann_ne, _, _, _, happ_C_ann⟩ := hface_ann f_C1 (.refl _)
  let f_C_ann : Fin M_ann.F := e_ann ⟨f_C1, hfC1_k⟩
  have hf_C_ann_app : M_ann.AppearsAround f_C_ann ctx.I.C :=
    happ_C_ann ctx.I.C (appearsAround_of_len_lab' hf_C1_fl hf_C1_lab)
  have hD_I_len : RN.D_I.length = C_D1.length := by
    have hlen1 : C_D1.length = C_D_s.length := List.length_pmap
    have hlen_s : C_D_s.length = ctx.C_D.length := List.length_pmap
    rw [RN.hD_I_eq, ctx.hACV.hD_eq, List.length_map, List.length_map, hlen1, hlen_s]
  have hCD1_lab : ∀ i : Fin C_D1.length, M₁.lab C_D1[i] = some (RN.D_I[i.1]'(hD_I_len.symm ▸ i.2)) := fun i => by
    have hlen1 : C_D1.length = C_D_s.length := List.length_pmap
    have hlen_s : C_D_s.length = ctx.C_D.length := List.length_pmap
    have h1 : C_D1[i] = e₁ ⟨C_D_s[i.1]'(hlen1 ▸ i.2), hCD_s_keepC' _ (List.getElem_mem _)⟩ := List.getElem_pmap ..
    have h2 : C_D_s[i.1]'(hlen1 ▸ i.2) = e_s ⟨ctx.C_D[i.1]'(hlen_s ▸ hlen1 ▸ i.2), hks_CD _ (List.getElem_mem _)⟩ := List.getElem_pmap ..
    have hlab1 : M₁.lab C_D1[i] = M_simp.lab (C_D_s[i.1]'(hlen1 ▸ i.2)) := by
      rw [h1]; exact hlab₁ _
    have hlab2 : M_simp.lab (C_D_s[i.1]'(hlen1 ▸ i.2)) = M_cap.lab (ctx.C_D[i.1]'(hlen_s ▸ hlen1 ▸ i.2)) := by
      rw [h2]; exact hlab_s _
    rw [hlab1, hlab2, hMcap_lab]
    simp [RN.hD_I_eq, ctx.hACV.hD_eq]
  have hf_D_ann_app : M_ann.AppearsAround f_D_ann RN.D_I :=
    appearsAround_of_len_lab' (hfl_D_ann.trans hD_I_len.symm) fun i => by
      have hi' : i.1 < C_D1.length := hD_I_len ▸ i.2
      have h1 := (hiter_D_ann ⟨i.1, hi'⟩).2
      have h2 := hCD1_lab ⟨i.1, hi'⟩
      simpa using h1.trans h2
  -- Node set `V_in`:
  let V_in : Finset ℕ := ctx.M_cyl.V_ext.filter fun v => M_ann.IsNode v
  have hV_in_sub : V_in ⊆ ctx.M_cyl.V_ext := Finset.filter_subset _ _
  have hM₁_all : ∀ z : Fin M₁.F, ∃ u ∈ ctx.M_cyl.V_ext, M₁.lab z = some u := fun z => by
    let u0 := e₁.symm z
    have hzu : z = e₁ u0 := (e₁.apply_symm_apply z).symm
    obtain ⟨u, huB, hlu⟩ := hMsimp_all u0.1
    refine ⟨u, ?_, hzu ▸ (hlab₁ u0).trans hlu⟩
    rw [MixedCylinder.V_ext, ctx.hM_cyl_B, Finset.mem_sdiff]
    exact ⟨huB, fun huC' => u0.2.1 u (List.mem_toFinset.mp huC') hlu⟩
  have hMann_nodes : ∀ u, M_ann.IsNode u ↔ u ∈ V_in := fun u => by
    constructor
    · rintro ⟨z, hz⟩
      have h1 : M₁.lab (e_ann.symm z).1 = some u := by
        have := hlab_ann (e_ann.symm z); simp only [Equiv.apply_symm_apply] at this; exact this.symm.trans hz
      obtain ⟨u', hu', hlu'⟩ := hM₁_all (e_ann.symm z).1
      exact Finset.mem_filter.mpr ⟨Option.some.inj (h1.symm.trans hlu') ▸ hu', ⟨z, hz⟩⟩
    · intro hu; exact (Finset.mem_filter.mp hu).2
  -- Helper: any flag `z : Fin M₁.F` with `M₁.SameFaceSide C_D1 f_C1 z` (or `t2 z`) gives `M_cap.SameFaceSide C_D f_in`:
  have hM₁_side_iff : ∀ z : Fin M₁.F,
      M₁.toMap.SameFaceSide C_D1 f_C1 z ↔ M_cap.toMap.SameFaceSide ctx.C_D ctx.f_in (e_s.symm (e₁.symm z).1).1 := fun z => by
    rw [hCD1_props.2.2, hCD_s_props.2.2]
    exact ⟨fun h => Relation.EqvGen.trans _ _ _ hf_C1_sideIn h,
      fun h => Relation.EqvGen.trans _ _ _ hf_C1_sideIn.symm h⟩
  -- `hV_inter`: `u ∈ RN.V_out ∧ u ∈ V_in ↔ u ∈ RN.D_I`!
  have hV_inter : ∀ u, u ∈ RN.V_out ∧ u ∈ V_in ↔ u ∈ RN.D_I := fun u => by
    constructor
    · rintro ⟨huO, huI⟩
      by_contra hu_notD
      obtain ⟨z_a, hz_a⟩ := (hMann_nodes u).mpr huI
      let z1 := (e_ann.symm z_a).1
      have hlab_z1 : M₁.lab z1 = some u := by
        have := hlab_ann (e_ann.symm z_a); simp only [Equiv.apply_symm_apply] at this; exact this.symm.trans hz_a
      have hz1_in : M₁.toMap.SameFaceSide C_D1 f_C1 z1 ∨ M₁.toMap.SameFaceSide C_D1 f_C1 (M₁.t2 z1) := (e_ann.symm z_a).2
      have hcap_in : ∃ z : Fin ctx.A.F, M_cap.lab z = some u ∧ ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_in z := by
        rcases hz1_in with h | h
        · exact ⟨(e_s.symm (e₁.symm z1).1).1, by
            rw [← hlab_s (e_s.symm (e₁.symm z1).1), Equiv.apply_symm_apply, ← hlab₁ (e₁.symm z1), Equiv.apply_symm_apply]
            exact hlab_z1, (hM₁_side_iff z1).mp h⟩
        · exact ⟨(e_s.symm (e₁.symm (M₁.t2 z1)).1).1, by
            rw [← hlab_s (e_s.symm (e₁.symm (M₁.t2 z1)).1), Equiv.apply_symm_apply, ← hlab₁ (e₁.symm (M₁.t2 z1)),
              Equiv.apply_symm_apply, (hM₁v.2.1 z1).2]; exact hlab_z1, (hM₁_side_iff (M₁.t2 z1)).mp h⟩
      obtain ⟨z_in, hz_in_lab, hz_in_s⟩ := hcap_in
      -- Meanwhile `u ∈ RN.V_out` → `RN.R_new.map.IsNode u`, giving a `SideOut` flag in `ctx.A`:
      have hu_MI_node : (RN.M_out.relabel (ctx.D.psiFromAlgo ctx.hD)).IsNode u :=
        RN.hR_new_map ▸ (RN.hR_new_nodes u).mpr huO
      obtain ⟨x_o, hx_o⟩ := hu_MI_node
      dsimp only [NodeMap.relabel] at hx_o
      cases hmx : RN.M_out.lab x_o with
      | none => simp [hmx] at hx_o
      | some v =>
        simp only [hmx, Option.map_some, Option.some.injEq] at hx_o
        subst hx_o
        have hv_notD : v ∉ ctx.D_algo := fun hvD => hu_notD (RN.hD_I_eq ▸ List.mem_map.mpr ⟨v, hvD, rfl⟩)
        let zx := RN.e_o.symm x_o
        have hzx_lab : ctx.A.lab zx.1 = some v := by
          have := RN.he_o_lab zx; simp only [zx, Equiv.apply_symm_apply] at this; exact this.symm.trans hmx
        have hv_sideOut : ∃ z0 : Fin ctx.A.F, ctx.A.lab z0 = some v ∧ ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out z0 := by
          rcases zx.2 with h1 | h2
          · exact ⟨zx.1, hzx_lab, h1⟩
          · exact ⟨ctx.A.t2 zx.1, (ctx.hAv.2.1 zx.1).2.trans hzx_lab, h2⟩
        have hz_in_labA : ctx.A.lab z_in = some v := by
          have hvB : v ∈ ctx.B_cap := (ctx.hDCS.1 v).mp ⟨zx.1, hzx_lab⟩
          have hzB : LiftInputData.flagLab ctx.R_cap z_in ∈ ctx.B_cap := (ctx.hDCS.1 _).mp ⟨z_in, ctx.hlab_eq z_in⟩
          have hveq : LiftInputData.flagLab ctx.R_cap z_in = v := by
            rw [← ctx.hinv_B _ hzB, ← ctx.hinv_B v hvB]
            exact congrArg (ctx.D.psiToAlgo ctx.hD) (Option.some.inj ((hMcap_lab z_in).symm.trans hz_in_lab))
          rw [ctx.hlab_eq z_in, hveq]
        exact ctx.hCD_sep' (.trans _ z_in _ hz_in_s (ctx.not_on_CD_all_flags_sideOut hv_sideOut hv_notD z_in hz_in_labA).symm)
    · intro huD
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp huD
      refine ⟨(RN.hR_new_nodes _).mp ?_, (hMann_nodes _).mp ?_⟩
      · obtain ⟨_, happ⟩ := (RN.hR_new_rend.2.2.2.2.1 _ (List.getElem_mem RN.hR_new_cyl.1)).2.2.2
        rw [RN.hR_new_vortex_ports] at happ
        obtain ⟨r, _, pos, _, _, hlab⟩ := happ; exact ⟨_, hlab ⟨i, hi⟩⟩
      · obtain ⟨r, _, pos, _, _, hlab⟩ := hf_D_ann_app; exact ⟨_, hlab ⟨i, hi⟩⟩
  -- Build `P_ann` drawn in `M_ann`:
  let P_ann_edges : List (ℕ × ℕ) :=
    (List.finRange M_ann.F).filterMap fun z =>
      match M_ann.lab z, M_ann.lab (M_ann.t0 z) with
      | some u, some v => if u ≠ v then some (u, v) else none
      | _, _ => none
  let P_ann : Graph := ⟨ctx.I.M_graph.n, P_ann_edges⟩
  have hV_ext_lt_M : ∀ v ∈ ctx.M_cyl.V_ext, v < ctx.I.M_graph.n := fun v hv =>
    ctx.M_cyl.hRM_rend.2.2.1 v ((ctx.M_cyl.hRM_nodes v).mpr hv)
  have hP_ann_valid : P_ann.IsValid := by
    intro ed hed
    simp only [P_ann, P_ann_edges, List.mem_filterMap, List.mem_finRange, true_and] at hed
    obtain ⟨z, hz⟩ := hed
    cases h1 : M_ann.lab z with
    | none => simp [h1] at hz
    | some a =>
      cases h2 : M_ann.lab (M_ann.t0 z) with
      | none => simp [h1, h2] at hz
      | some b =>
        simp only [h1, h2] at hz; split_ifs at hz with hne; cases hz
        exact ⟨hV_ext_lt_M a (hV_in_sub ((hMann_nodes a).mp ⟨z, h1⟩)),
          hV_ext_lt_M b (hV_in_sub ((hMann_nodes b).mp ⟨M_ann.t0 z, h2⟩))⟩
  have hP_ann_drawn : ∀ u v, P_ann.adj.Adj u v →
      ∃ z : Fin M_ann.F, M_ann.lab z = some u ∧ M_ann.lab (M_ann.t0 z) = some v := by
    rintro u v ⟨_, ed, hed, hj⟩
    simp only [P_ann, P_ann_edges, List.mem_filterMap, List.mem_finRange, true_and] at hed
    obtain ⟨z, hz⟩ := hed
    cases h1 : M_ann.lab z with
    | none => simp [h1] at hz
    | some a =>
      cases h2 : M_ann.lab (M_ann.t0 z) with
      | none => simp [h1, h2] at hz
      | some b =>
        simp only [h1, h2] at hz; split_ifs at hz with hne; cases hz
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨z, h1, h2⟩
        · exact ⟨M_ann.t0 z, h2, by rw [hMann_v.1.t0_t0]; exact h1⟩
  have hP_ann_verts : ∀ u v, P_ann.adj.Adj u v → u ∈ V_in ∧ v ∈ V_in := fun u v huv => by
    obtain ⟨z, h1, h2⟩ := hP_ann_drawn u v huv
    exact ⟨(hMann_nodes u).mp ⟨z, h1⟩, (hMann_nodes v).mp ⟨M_ann.t0 z, h2⟩⟩
  have hP_ann_of_M₁ : ∀ z : Fin M₁.F,
      (M₁.toMap.SameFaceSide C_D1 f_C1 z ∨ M₁.toMap.SameFaceSide C_D1 f_C1 (M₁.t2 z)) →
      ∀ u v, M₁.lab z = some u → M₁.lab (M₁.t0 z) = some v → u ≠ v → P_ann.adj.Adj u v := by
    intro z hkz u v hu hv hne
    let zm : Fin M_ann.F := e_ann ⟨z, hkz⟩
    have h1 : M_ann.lab zm = some u := (hlab_ann _).trans hu
    have h2 : M_ann.lab (M_ann.t0 zm) = some v := by
      have ht := ht0_ann ⟨z, hkz⟩
      have hlab := hlab_ann (e_ann.symm (M_ann.t0 zm))
      simp only [Equiv.apply_symm_apply] at hlab; rw [hlab, ht]; exact hv
    refine ⟨hne, (u, v), ?_, Or.inl ⟨rfl, rfl⟩⟩
    simp only [P_ann, P_ann_edges, List.mem_filterMap, List.mem_finRange, true_and]
    exact ⟨zm, by simp [h1, h2, hne]⟩
  -- Helper: any `M_cap` flag `z` with `u ≠ v ∈ M_cyl.V_ext` and `sideInEdge z` gives `P_ann.adj.Adj u v`!
  have hP_ann_of_Mcap_sideIn : ∀ z : Fin M_cap.F, sideInEdge z →
      ∀ u v, u ∈ ctx.M_cyl.V_ext → v ∈ ctx.M_cyl.V_ext →
      M_cap.lab z = some u → M_cap.lab (M_cap.t0 z) = some v → u ≠ v → P_ann.adj.Adj u v := by
    intro z hsin u v huV hvV hzu hzv huv
    -- Obtain a `keepSimple` flag `w` with `endsOf w = endsOf z` and `sideInEdge w`!
    have hex_w : ∃ w : Fin M_cap.F, keepSimple w ∧ endsOf w = endsOf z ∧ sideInEdge w := by
      by_cases ho : onFOut z
      · exact ⟨z, S1.hks_of_onFOut z ho, rfl, hsin⟩
      · have hnl : isNonLoop z := by
          dsimp only [isNonLoop, Phase4Ctx.isNonLoop]
          rw [Option.some.inj ((hMcap_lab z).symm.trans hzu),
            Option.some.inj ((hMcap_lab _).symm.trans hzv)]; exact huv
        obtain ⟨w, hw_k, _, hw_ends, hw_in⟩ := hks_nonRim_of_pair z ho hnl
        exact ⟨w, hw_k, hw_ends, hw_in hsin⟩
    obtain ⟨w, hw_k, hw_ends, hw_in⟩ := hex_w
    let ws : Fin M_simp.F := e_s ⟨w, hw_k⟩
    have hws_kC' : keepC' ws := by
      have hu_nc' := (ctx.M_cyl.hV_ext_non_dummy u huV).1
      have hv_nc' := (ctx.M_cyl.hV_ext_non_dummy v hvV).1
      dsimp only [endsOf, Phase4Ctx.endsOf] at hw_ends
      rw [Option.some.inj ((hMcap_lab z).symm.trans hzu),
        Option.some.inj ((hMcap_lab _).symm.trans hzv), Sym2.eq_iff] at hw_ends
      have hl1 : M_simp.lab ws = M_cap.lab w := hlab_s _
      have hl2 : M_simp.lab (M_simp.t0 ws) = M_cap.lab (M_cap.t0 w) := by
        rw [← e_s.apply_symm_apply (M_simp.t0 ws), hlab_s, ht0_s]
      rcases hw_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨fun x hx hEq => hu_nc' (Option.some.inj ((hl1.trans ((hMcap_lab w).trans (congrArg some h1))).symm.trans hEq) ▸ hx),
          fun x hx hEq => hv_nc' (Option.some.inj ((hl2.trans ((hMcap_lab _).trans (congrArg some h2))).symm.trans hEq) ▸ hx)⟩
      · refine ⟨fun x hx hEq => hv_nc' (Option.some.inj ((hl1.trans ((hMcap_lab w).trans (congrArg some h1))).symm.trans hEq) ▸ hx),
          fun x hx hEq => hu_nc' (Option.some.inj ((hl2.trans ((hMcap_lab _).trans (congrArg some h2))).symm.trans hEq) ▸ hx)⟩
    let w1 : Fin M₁.F := e₁ ⟨ws, hws_kC'⟩
    have hw1_in : M₁.toMap.SameFaceSide C_D1 f_C1 w1 ∨ M₁.toMap.SameFaceSide C_D1 f_C1 (M₁.t2 w1) := by
      rcases hw_in with h1 | h2
      · left; rw [hM₁_side_iff w1]; simpa [w1, ws] using h1
      · right; rw [hM₁_side_iff (M₁.t2 w1)]
        have ht2_eq : (e_s.symm (e₁.symm (M₁.t2 w1)).1).1 = M_cap.t2 w := by
          have h1' : (e₁.symm (M₁.t2 w1)).1 = M_simp.t2 ws := ht2₁ ⟨ws, hws_kC'⟩
          rw [h1']; exact ht2_s ⟨w, hw_k⟩
        rw [ht2_eq]; exact h2
    have hlab_w1 : M₁.lab w1 = M_cap.lab w := (hlab₁ _).trans (hlab_s _)
    have hlab_t0w1 : M₁.lab (M₁.t0 w1) = M_cap.lab (M_cap.t0 w) := by
      rw [← e₁.apply_symm_apply (M₁.t0 w1), hlab₁, ht0₁, ← e_s.apply_symm_apply (M_simp.t0 ws), hlab_s, ht0_s]
    dsimp only [endsOf, Phase4Ctx.endsOf] at hw_ends
    rw [Option.some.inj ((hMcap_lab z).symm.trans hzu),
      Option.some.inj ((hMcap_lab _).symm.trans hzv), Sym2.eq_iff] at hw_ends
    rcases hw_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hP_ann_of_M₁ w1 hw1_in u v (hlab_w1.trans ((hMcap_lab w).trans (congrArg some h1)))
        (hlab_t0w1.trans ((hMcap_lab _).trans (congrArg some h2))) huv
    · exact (hP_ann_of_M₁ w1 hw1_in v u (hlab_w1.trans ((hMcap_lab w).trans (congrArg some h1)))
        (hlab_t0w1.trans ((hMcap_lab _).trans (congrArg some h2))) huv.symm).symm
  -- `hmark_edge_in_P_ann`:
  have hmark_edge_in_P_ann : ∀ u v, ctx.M_cyl.E_ext.Adj u v →
      (IsMark ctx.I ctx.M_cyl u ∨ IsMark ctx.I ctx.M_cyl v) → P_ann.adj.Adj u v := by
    intro u v huv hm
    have huB : u ∈ ctx.B_I := ctx.hM_cyl_B ▸ (Finset.mem_sdiff.mp huv.1).1
    have hvB : v ∈ ctx.B_I := ctx.hM_cyl_B ▸ (Finset.mem_sdiff.mp huv.2.1).1
    obtain ⟨z, hzu, hzv, hz_no⟩ := ctx.torso_adj_nonFOut_in_Rcap (ctx.hM_cyl_B ▸ huv.2.2)
    have hnot_out : ∀ h : ctx.R_cap.outer < ctx.A.F, ¬ ctx.A.SameFace ⟨ctx.R_cap.outer, h⟩ z := fun _ hsf => by
      rcases (ctx.hAv.1.sameFace_iff_orbits (x := ctx.f_out) (y := z)).mp hsf with ⟨k, rfl⟩ | h2
      · refine hz_no ⟨k % ctx.D.Ω.length, Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega)⟩ ?_
        have hmod := ctx.A.toMap.faceStep_iterate_mod_faceLength ctx.f_out k
        rw [show ctx.A.faceLength ctx.f_out = ctx.D.Ω.length from hfo_len] at hmod
        rw [hmod]; exact ctx.A.sameEdge_refl _
      · obtain ⟨k, hk⟩ := ctx.hAv.1.sameFaceOrbit_t0_iff.mp h2
        refine hz_no ⟨k % ctx.D.Ω.length, Nat.mod_lt _ (by have := ctx.hΩ4; wr_omega)⟩ ?_
        have hmod := ctx.A.toMap.faceStep_iterate_mod_faceLength ctx.f_out k
        rw [show ctx.A.faceLength ctx.f_out = ctx.D.Ω.length from hfo_len] at hmod
        rw [hmod, hk]; exact ctx.A.sameEdge_t0 z
    have hz_in : sideInEdge z := by
      left
      rcases hm with hmu | hmv
      · exact ctx.hACV.hmark_in _ (ctx.mark_algo_of_mark u huv.1 hmu) z hzu hnot_out
      · have hnot_out2 : ∀ h : ctx.R_cap.outer < ctx.A.F, ¬ ctx.A.SameFace ⟨ctx.R_cap.outer, h⟩ (ctx.A.t0 z) :=
          fun h hsf => hnot_out h (hsf.trans (ctx.A.sameFace_t0 z).symm)
        exact .trans _ (ctx.A.t0 z) _ (ctx.hACV.hmark_in _ (ctx.mark_algo_of_mark v huv.2.1 hmv) (ctx.A.t0 z) hzv hnot_out2)
          (.rel _ _ (Or.inl (Or.inl (ctx.hAv.1.t0_t0 z).symm)))
    exact hP_ann_of_Mcap_sideIn z hz_in u v huv.1 huv.2.1
      (by simp [M_cap, hzu, (ctx.hinv_BI u huB).2])
      (by simp [M_cap, hzv, (ctx.hinv_BI v hvB).2]) huv.ne
  -- Helper: every mark `m ∈ M_cyl.V_ext` lies in `V_in`!
  have hmark_in_Vin : ∀ m ∈ ctx.M_cyl.V_ext, IsMark ctx.I ctx.M_cyl m → m ∈ V_in := by
    intro m hmV hm
    obtain ⟨c₀, hc₀C, q, _⟩ := marks_connected_to_C ctx.I ctx.M_cyl hmV hm
    cases q with
    | nil =>
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc₀C
      obtain ⟨r, _, pos, _, _, hlab⟩ := hf_C_ann_app
      exact (hMann_nodes _).mp ⟨_, hlab ⟨j, hj⟩⟩
    | @cons _ y _ hmy _ =>
      exact (hP_ann_verts m y (hmark_edge_in_P_ann m y hmy (Or.inl hm))).1
  -- `hR_new_vortex_edges`:
  exact ⟨⟨M_ann, e_ann, f_D_ann, f_C_ann, hMann_v, hMann_χ, hlab_ann, hf_ann_ne,
    hf_D_ann_app, hf_C_ann_app, hD_I_len, hCD1_lab, hface_ann, V_in, hV_in_sub, hMann_nodes,
    hM₁_side_iff, hV_inter, P_ann, rfl, hP_ann_valid, hP_ann_drawn, hP_ann_verts,
    hP_ann_of_Mcap_sideIn, hmark_edge_in_P_ann, hmark_in_Vin⟩⟩

private theorem build_annulus_break_mark (ctx : Phase4Ctx) (RN : RNewData ctx)
    (S1 : AnnulusStage1Data ctx RN) (S2 : AnnulusStage2Data ctx RN S1)
    (S3 : AnnulusStage3Data ctx RN S1 S2) :
    ∀ i : Fin RN.D_I.length, ∃ (z_b z_m : Fin S3.M_ann.F) (m : ℕ),
      S3.M_ann.SameFace z_b z_m ∧ ¬ S3.M_ann.SameFace S3.f_D_ann z_b ∧
      S3.M_ann.lab z_b = some RN.D_I[i] ∧ S3.M_ann.lab z_m = some m ∧ IsMark ctx.I ctx.M_cyl m := by
  classical
  let M_cap := ctx.M_cap
  let hMcap_v := S1.hMcap_v
  let keepSimple := S1.keepSimple
  let hks_se := S1.hks_se
  let hks_CD := S1.hks_CD
  let D_cap := S1.D_cap
  let M_simp := S1.D_cap.map
  let f_out_s := S1.D_cap.f_out
  let hMsimp_v := S1.D_cap.isValid
  let hMsimp_nodes := S1.D_cap.isNode_iff
  let e_s := S1.e_s
  let hlab_s := S1.hlab_s
  let hsf_s := S1.hsf_s
  let C_D_s : List (Fin M_simp.F) := ctx.C_D.pmap (fun c hc => e_s ⟨c, hks_CD c hc⟩) (fun _ h => h)
  have hC'_nbrs := setTorso_adj_C'_iff ctx.I (fun v hv => ctx.hM_cyl_B ▸ ctx.M_cyl.hC_sub v hv) (fun v hv => ctx.hM_cyl_B ▸ ctx.M_cyl.hC'_sub v hv)
  let h4_simple := S2.h4_simple
  let keepC' := ctx.keepC' M_simp
  let hkeepC'_se := S2.hkeepC'_se
  let hfout_keepC' := S2.hfout_keepC'
  let M₁ := S2.M₁
  let e₁ := S2.e₁
  let f_C1 := S2.f_C1
  let hlab₁ := S2.hlab₁
  let hsf₁ := S2.hsf₁
  let hf_C1_lab := S2.hf_C1_lab
  let hCD_s_keepC' := S2.hCD_s_keepC'
  let hCD1_in := S2.hCD1_in
  let C_D1 : List (Fin M₁.F) := C_D_s.pmap (fun c hc => e₁ ⟨c, hCD_s_keepC' c hc⟩) (fun _ h => h)
  let M_ann := S3.M_ann
  let e_ann := S3.e_ann
  let f_D_ann := S3.f_D_ann
  let hlab_ann := S3.hlab_ann
  let hD_I_len := S3.hD_I_len
  let hCD1_lab := S3.hCD1_lab
  let hface_ann := S3.hface_ann
  have hbreak_mark : ∀ i : Fin RN.D_I.length, ∃ (z_b z_m : Fin M_ann.F) (m : ℕ),
      M_ann.SameFace z_b z_m ∧ ¬ M_ann.SameFace f_D_ann z_b ∧
      M_ann.lab z_b = some RN.D_I[i] ∧ M_ann.lab z_m = some m ∧ IsMark ctx.I ctx.M_cyl m := by
    intro i
    have hi_CD : i.1 < ctx.C_D.length := by
      let n := i.1
      have hi2 : n < RN.D_I.length := i.2
      rw [RN.hD_I_eq, ctx.hACV.hD_eq, List.length_map, List.length_map] at hi2; exact hi2
    have hi_1 : i.1 < C_D1.length := hD_I_len ▸ i.2
    let c := ctx.C_D[i.1]'hi_CD
    have hc_mem : c ∈ ctx.C_D := List.getElem_mem hi_CD
    let c_s : Fin M_simp.F := e_s ⟨c, hks_CD c hc_mem⟩
    have hc_s_mem : c_s ∈ C_D_s := by
      have hlen_s : C_D_s.length = ctx.C_D.length := List.length_pmap
      have hget_s : C_D_s[i.1]'(hlen_s.symm ▸ hi_CD) = c_s := List.getElem_pmap ..
      exact hget_s ▸ List.getElem_mem (hlen_s.symm ▸ hi_CD)
    let c_1 : Fin M₁.F := e₁ ⟨c_s, hCD_s_keepC' c_s hc_s_mem⟩
    have hc_1_eq : C_D1[i.1]'hi_1 = c_1 := by
      have hlen1 : C_D1.length = C_D_s.length := List.length_pmap
      have h1 : C_D1[i.1]'hi_1 = e₁ ⟨C_D_s[i.1]'(hlen1 ▸ hi_1), hCD_s_keepC' _ (List.getElem_mem _)⟩ := List.getElem_pmap ..
      have h2 : C_D_s[i.1]'(hlen1 ▸ hi_1) = c_s := List.getElem_pmap ..
      rw [h1]; congr 1; exact Subtype.ext h2
    obtain ⟨w, m_a, hcw, hwm, hm_a⟩ := ctx.hACV.hinside_mark c hc_mem
    have hma_B : m_a ∈ ctx.B_cap := (ctx.hDCS.1 m_a).mp ⟨w, hwm⟩
    obtain ⟨hm_Vext, hm_mark⟩ := ctx.mark_of_mark_algo m_a hma_B hm_a
    let m := ctx.D.psiFromAlgo ctx.hD m_a
    have hwm_cap : M_cap.lab w = some m := by simp [M_cap, hwm, m]
    -- `w`'s vertex has a `keepSimple` flag (because `m ∈ B_I` is a node of `M_simp`!)
    have hw_has_ks : ∃ u : Fin M_cap.F, M_cap.SameVertex w u ∧ keepSimple u := by
      obtain ⟨z_s, hz_s⟩ := (hMsimp_nodes m).mpr (ctx.hM_cyl_B ▸ (Finset.mem_sdiff.mp hm_Vext).1)
      have hl_u : M_cap.lab (e_s.symm z_s).1 = some m := by
        have := hlab_s (e_s.symm z_s); dsimp only [e_s] at this; rw [Equiv.apply_symm_apply] at this; exact this.symm.trans hz_s
      exact ⟨(e_s.symm z_s).1, hMcap_v.2.2 w _ m hwm_cap hl_u, (e_s.symm z_s).2⟩
    obtain ⟨w_s, hw_s_k, hww_s, hsf_cs_ws⟩ :=
      peel_sameFace_of_rot hMcap_v hks_se e_s hsf_s (hks_CD c hc_mem) hcw hw_has_ks
    have hws_lab : M_simp.lab (e_s ⟨w_s, hw_s_k⟩) = some m :=
      (hlab_s _).trans ((hMcap_v.lab_eq_of_sameVertex hww_s).symm.trans hwm_cap)
    -- Next, `(e_s w_s)`'s vertex has a `keepC'` flag (because `m ∈ V_ext = B_I \ C'`!)
    have hws_has_kC' : ∃ u : Fin M_simp.F, M_simp.SameVertex (e_s ⟨w_s, hw_s_k⟩) u ∧ keepC' u := by
      have hm_notC' : m ∉ ctx.I.C' := (ctx.M_cyl.hV_ext_non_dummy m hm_Vext).1
      by_cases hmΩ : m ∈ ctx.I.Ω
      · obtain ⟨j, hj, hjm_eq⟩ := List.mem_iff_getElem.mp hmΩ
        let zΩ := M_simp.faceStep^[j] f_out_s
        have hlΩ : M_simp.lab zΩ = some m := (D_cap.f_out_lab ⟨j, hj⟩).trans (congrArg some hjm_eq)
        exact ⟨zΩ, hMsimp_v.2.2 _ _ _ hws_lab hlΩ, hfout_keepC' zΩ (M_simp.sameFace_faceStep_iterate f_out_s j)⟩
      · by_cases hmC : m ∈ ctx.I.C
        · obtain ⟨j, hj, hjm_eq⟩ := List.mem_iff_getElem.mp hmC
          let zC := e₁.symm (M₁.faceStep^[j] f_C1)
          have hlC : M_simp.lab zC.1 = some m := by
            have := hlab₁ zC; dsimp only [zC, e₁] at this; rw [Equiv.apply_symm_apply] at this
            exact (this.symm.trans (hf_C1_lab ⟨j, hj⟩)).trans (congrArg some hjm_eq)
          exact ⟨zC.1, hMsimp_v.2.2 _ _ _ hws_lab hlC, zC.2⟩
        · have h4 := h4_simple {m} (Finset.singleton_nonempty m)
            (Finset.singleton_subset_iff.mpr (ctx.hM_cyl_B ▸ (Finset.mem_sdiff.mp hm_Vext).1))
            (Finset.disjoint_singleton_left.mpr (by simpa using hmΩ))
          obtain ⟨y, hy⟩ := Finset.card_pos.mp (by wr_omega : 0 < (simpleNbrs (setTorso ctx.I.G_cap ctx.B_I) ctx.B_I {m}).card)
          simp only [simpleNbrs, Finset.mem_filter, Finset.mem_singleton] at hy
          obtain ⟨hyB, _, _, rfl, hadj_my⟩ := hy
          have hy_notC' : y ∉ ctx.I.C' := by
            intro hyC'
            obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hyC'
            have hrm : r < ctx.I.C.length := by have := ctx.I.C'_length; wr_omega
            rcases (hC'_nbrs ⟨r, hrm⟩ m (ctx.hM_cyl_B ▸ (Finset.mem_sdiff.mp hm_Vext).1)).mp hadj_my.symm with h | h | h | h
            · exact hmC (h ▸ List.getElem_mem _)
            · exact hmC (h ▸ List.getElem_mem _)
            · exact hm_notC' (h ▸ List.getElem_mem _)
            · exact hm_notC' (h ▸ List.getElem_mem _)
          obtain ⟨zm, hzm1, hzm2, _, _⟩ := D_cap.extEdge m y hadj_my
          exact ⟨zm, hMsimp_v.2.2 _ _ _ hws_lab hzm1,
            ⟨fun v hv hEq => hm_notC' (Option.some.inj (hzm1.symm.trans hEq) ▸ hv),
             fun v hv hEq => hy_notC' (Option.some.inj (hzm2.symm.trans hEq) ▸ hv)⟩⟩
    obtain ⟨w_1, hw_1_k, hww_1, hsf_c1_w1⟩ :=
      peel_sameFace_of_rot hMsimp_v hkeepC'_se e₁ hsf₁ (hCD_s_keepC' c_s hc_s_mem) hsf_cs_ws hws_has_kC'
    have hw1_lab : M₁.lab (e₁ ⟨w_1, hw_1_k⟩) = some m :=
      (hlab₁ _).trans ((hMsimp_v.lab_eq_of_sameVertex hww_1).symm.trans hws_lab)
    -- Push `(c_1, e₁ w_1)` into `M_ann` via `hface_ann`!
    have hc1_in : M₁.toMap.SameFaceSide C_D1 f_C1 c_1 := hCD1_in c_1 (hc_1_eq ▸ List.getElem_mem hi_1)
    obtain ⟨hc1_k, hc1_ne_D, _, _, hsf_ann_c1, _⟩ := hface_ann c_1 hc1_in
    have hw1_in : M₁.toMap.SameFaceSide C_D1 f_C1 (e₁ ⟨w_1, hw_1_k⟩) := by
      dsimp only [Map.SameFaceSide] at hc1_in ⊢
      exact Relation.EqvGen.trans _ c_1 _ hc1_in
        (@Relation.EqvGen.mono _ _ (M₁.toMap.faceStepOff (M₁.toMap.OnCycle C_D1))
          (fun _ _ h => Or.inl h) _ _ (Map.sameFace_iff_eqvGen.mp hsf_c1_w1))
    refine ⟨e_ann ⟨c_1, hc1_k⟩, e_ann ⟨e₁ ⟨w_1, hw_1_k⟩, Or.inl hw1_in⟩, m,
      (hsf_ann_c1 ⟨e₁ ⟨w_1, hw_1_k⟩, Or.inl hw1_in⟩).mpr hsf_c1_w1, hc1_ne_D, ?_,
      (hlab_ann _).trans hw1_lab, hm_mark⟩
    have h := hCD1_lab ⟨i.1, hi_1⟩
    rw [Fin.getElem_fin, hc_1_eq] at h
    exact (hlab_ann _).trans h
  exact hbreak_mark

private theorem build_annulus_vortex_edges (ctx : Phase4Ctx) (RN : RNewData ctx)
    (S1 : AnnulusStage1Data ctx RN) (S2 : AnnulusStage2Data ctx RN S1)
    (S3 : AnnulusStage3Data ctx RN S1 S2) :
    ∀ j ∈ (RN.R_new.cells[RN.R_new.center]'RN.hR_new_cyl.1).edges,
      j ∈ ctx.I.cE_M ∨
      ∃ idx : Fin ctx.M_cyl.R_M.cells.length, idx.1 ≠ ctx.M_cyl.R_M.center ∧ j ∈ ctx.M_cyl.R_M.cells[idx].edges ∧
        (∀ u ∈ ctx.M_cyl.R_M.cells[idx].ports, u ∈ S3.V_in) ∧
        (∀ u ∈ ctx.M_cyl.R_M.cells[idx].ports, ∀ v ∈ ctx.M_cyl.R_M.cells[idx].ports, u ≠ v → S3.P_ann.adj.Adj u v) := by
  classical
  let M_cap := ctx.M_cap
  let sideInEdge := ctx.sideInEdge
  let D_cap := S1.D_cap
  let M_simp := S1.D_cap.map
  let f_out_s := S1.D_cap.f_out
  let e_s := S1.e_s
  let hlab_s := S1.hlab_s
  have hC'_nbrs := setTorso_adj_C'_iff ctx.I (fun v hv => ctx.hM_cyl_B ▸ ctx.M_cyl.hC_sub v hv) (fun v hv => ctx.hM_cyl_B ▸ ctx.M_cyl.hC'_sub v hv)
  let h4_simple := S2.h4_simple
  let keepC' := ctx.keepC' M_simp
  let M₁ := S2.M₁
  let e₁ := S2.e₁
  let f_out1 := S2.f_out1
  let f_C1 := S2.f_C1
  let hlab₁ := S2.hlab₁
  let hf_C1_lab := S2.hf_C1_lab
  let hface₁_fout_iter := S2.hface₁_fout_iter
  let C_D_s : List (Fin M_simp.F) := ctx.C_D.pmap (fun c hc => e_s ⟨c, S1.hks_CD c hc⟩) (fun _ h => h)
  let C_D1 : List (Fin M₁.F) := C_D_s.pmap (fun c hc => e₁ ⟨c, S2.hCD_s_keepC' c hc⟩) (fun _ h => h)
  let M_ann := S3.M_ann
  let e_ann := S3.e_ann
  let hlab_ann := S3.hlab_ann
  let V_in := S3.V_in
  let hV_in_sub := S3.hV_in_sub
  let hMann_nodes := S3.hMann_nodes
  let hM₁_side_iff := S3.hM₁_side_iff
  let hV_inter := S3.hV_inter
  let P_ann := S3.P_ann
  let hP_ann_of_Mcap_sideIn := S3.hP_ann_of_Mcap_sideIn
  let hmark_edge_in_P_ann := S3.hmark_edge_in_P_ann
  let hmark_in_Vin := S3.hmark_in_Vin
  have hR_new_vortex_edges : ∀ j ∈ (RN.R_new.cells[RN.R_new.center]'RN.hR_new_cyl.1).edges,
      j ∈ ctx.I.cE_M ∨
      ∃ idx : Fin ctx.M_cyl.R_M.cells.length, idx.1 ≠ ctx.M_cyl.R_M.center ∧ j ∈ ctx.M_cyl.R_M.cells[idx].edges ∧
        (∀ u ∈ ctx.M_cyl.R_M.cells[idx].ports, u ∈ V_in) ∧
        (∀ u ∈ ctx.M_cyl.R_M.cells[idx].ports, ∀ v ∈ ctx.M_cyl.R_M.cells[idx].ports, u ≠ v → P_ann.adj.Adj u v) := by
    intro j hj
    by_cases hcE : j ∈ ctx.I.cE_M
    · exact Or.inl hcE
    · right
      have hjm : j < ctx.I.M_graph.m :=
        (RN.hR_new_rend.2.2.2.2.2.2.2.1 _ (List.getElem_mem RN.hR_new_cyl.1) j hj).1
      obtain ⟨idx, hj_idx, _⟩ := ctx.M_cyl.hRM_rend.2.2.2.2.2.2.2.2.1 j hjm
      have hidx_ne : idx.1 ≠ ctx.M_cyl.R_M.center := fun hEq =>
        hcE (by
          have : ctx.M_cyl.R_M.cells[idx] = ctx.M_cyl.R_M.cells[ctx.M_cyl.R_M.center]'ctx.M_cyl.hRM_cyl.1 := by
            simp [Fin.getElem_fin, hEq]
          rw [this, ctx.M_cyl.hRM_vortex.2.2] at hj_idx
          exact hj_idx)
      refine ⟨idx, hidx_ne, hj_idx, ?_⟩
      -- Case 1: `j` is a remaining-piece edge → every terminal of `M_cyl.R_M.cells[idx]` is a mark!
      by_cases hrem : ∃ i : Fin ctx.I.k, ¬ ctx.I.IsExteriorPiece i ∧ isRemEdgeM ctx.I i j
      · obtain ⟨i, hri, hje⟩ := hrem
        have hport_mark : ∀ u ∈ ctx.M_cyl.R_M.cells[idx].ports, u ∈ ctx.M_cyl.V_ext ∧ IsMark ctx.I ctx.M_cyl u := fun u hu => by
          have huV : u ∈ ctx.M_cyl.V_ext := (ctx.M_cyl.hRM_nodes u).mp (by
            obtain ⟨_, _, _, _, r, _, pos, _, _, hlab⟩ := ctx.M_cyl.hRM_rend.2.2.2.2.1 _ (List.getElem_mem idx.2)
            obtain ⟨ip, hip, rfl⟩ := List.mem_iff_getElem.mp hu; exact ⟨_, hlab ⟨ip, hip⟩⟩)
          exact ⟨huV, Or.inr (Or.inr ⟨idx, hidx_ne, hu, i, hri, Or.inl ⟨j, hj_idx, hje⟩⟩)⟩
        exact ⟨fun u hu => hmark_in_Vin u (hport_mark u hu).1 (hport_mark u hu).2,
          fun u hu v hv huv => hmark_edge_in_P_ann u v
            ⟨(hport_mark u hu).1, (hport_mark v hv).1, ctx.M_cyl.hRM_ord_clique idx hidx_ne u hu v hv huv⟩
            (Or.inl (hport_mark u hu).2)⟩
      · -- Case 2: `j` is non-remaining and non-`cE_M`!
        push Not at hrem
        obtain ⟨e, hk_e, horig_e, hed_e, c_cap, hc_cap_mem, he_in_c, hc_cap_not_out⟩ :=
          RN.hc_new_M_not_ord ⟨j, hjm⟩ hj hcE hrem
        -- Show `ctx.M_cyl.R_M.cells[idx].ports.toFinset = c_cap.ports.toFinset.image (D.psiFromAlgo hD)`!
        have hports_eq : ∀ u, u ∈ ctx.M_cyl.R_M.cells[idx].ports ↔
            ∃ p ∈ c_cap.ports, ctx.D.psiFromAlgo ctx.hD p = u := by
          have hcell_M := (ctx.hM_cyl_cells idx hidx_ne).2 j hj_idx
          obtain ⟨hjm', hcell_M_cases⟩ := hcell_M
          -- Helper: for any endpoint `w` of `I.M_graph.edge ⟨j, hjm⟩` with `w ∉ M_cyl.V_ext`:
          have hom_eq : ∀ w, (w = (ctx.I.M_graph.edge ⟨j, hjm⟩).1 ∨ w = (ctx.I.M_graph.edge ⟨j, hjm⟩).2) →
              w ∉ ctx.M_cyl.V_ext →
              omittedCompNbrs ctx.I.G_cap ctx.B_I w = ctx.M_cyl.R_M.cells[idx].ports.toFinset →
              ∀ u, u ∈ ctx.M_cyl.R_M.cells[idx].ports ↔ ∃ p ∈ c_cap.ports, ctx.D.psiFromAlgo ctx.hD p = u := by
            intro w hw_end hw_notV hw_om
            -- `wa := psiToAlgo w` is an endpoint of `G_cap_algo.edge e`, hence in `c_cap.verts` and `∉ B_cap`!
            have hw_lt : w < ctx.I.G_cap.n := by
              rw [ctx.I.G_cap_n_eq_M_graph_n]
              have hv := ctx.I.M_graph_isValid _ (List.getElem_mem hjm)
              rcases hw_end with rfl | rfl; exact hv.1; exact hv.2
            let wa := ctx.D.psiToAlgo ctx.hD w
            have hwa_act : ctx.D.IsActiveAlgoVert ctx.hD wa := by
              have ha := ctx.D.edge_active_of_mem_G_cap_algo ctx.hD (List.getElem_mem e.2)
              change ctx.D.IsActiveAlgoVert ctx.hD (ctx.D.G_cap_algo.edge e).1 ∧
                ctx.D.IsActiveAlgoVert ctx.hD (ctx.D.G_cap_algo.edge e).2 at ha
              rw [hed_e] at ha; rcases hw_end with rfl | rfl; exact ha.1; exact ha.2
            have hwa_in_c : wa ∈ c_cap.verts := by
              obtain ⟨_, hv1, hv2⟩ := ctx.hR_rend.2.2.2.2.2.2.2.1 c_cap hc_cap_mem e.1 he_in_c
              change (ctx.D.G_cap_algo.edge e).1 ∈ _ at hv1
              change (ctx.D.G_cap_algo.edge e).2 ∈ _ at hv2
              rw [hed_e] at hv1 hv2
              rcases hw_end with rfl | rfl; exact hv1; exact hv2
            have hw_notB : w ∉ ctx.B_I := fun hwB => by
              have hwC' : w ∈ ctx.I.C' := by
                by_contra hnc'; exact hw_notV (by rw [MixedCylinder.V_ext, ctx.hM_cyl_B]; exact Finset.mem_sdiff.mpr ⟨hwB, by simp [hnc']⟩)
              -- Dummy vertices are isolated in `c_new_M.edges` (`RN.hdummy_isolated_new`)!
              have hdis := (RN.hdummy_isolated_new w (Or.inl hwC')).2.2 j hj hjm
              rcases hw_end with rfl | rfl; exact hdis.1 rfl; exact hdis.2 rfl
            have hwa_notB : wa ∉ ctx.B_cap := fun hwaB =>
              hw_notB (ctx.D.psiFromAlgo_psiToAlgo ctx.hD hw_lt ▸ Finset.mem_image_of_mem _ hwaB)
            rcases ctx.hDCS.2.1 c_cap hc_cap_mem with ⟨N, _, hc_grp⟩ | ⟨_, _, hc_adj⟩
            · have hN_eq : omittedCompNbrs ctx.D.G_cap_algo ctx.B_cap wa = N := by
                rcases (hc_grp.2.1 wa).mp hwa_in_c with hN | hom
                · exact (hwa_notB (hc_grp.1.symm ▸ hN |> List.mem_toFinset.mp |> fun hp =>
                    (ctx.hDCS.1 wa).mp (by
                      obtain ⟨_, r, _, pos, _, _, hlab⟩ := (ctx.hR_rend.2.2.2.2.1 c_cap hc_cap_mem).2.2.2
                      obtain ⟨ip, hip, hget_ip⟩ := List.mem_iff_getElem.mp hp
                      exact ⟨_, (hlab ⟨ip, hip⟩).trans (congrArg some hget_ip)⟩))).elim
                · exact hom.2.2
              have htr := ctx.D.omittedCompNbrs_transport ctx.hD ctx.hBG hwa_act hwa_notB
              rw [ctx.D.psiFromAlgo_psiToAlgo ctx.hD hw_lt] at htr
              intro u
              dsimp only [Phase4Ctx.B_I, Phase4Ctx.I] at hw_om ⊢
              rw [← List.mem_toFinset, ← hw_om, ← htr, hN_eq, ← hc_grp.1, Finset.mem_image]
              simp only [List.mem_toFinset]
            · exfalso
              have hwa_p : wa ∈ c_cap.ports := (hc_adj.1 wa).mpr ((hc_adj.2.1 wa).mp hwa_in_c)
              obtain ⟨_, r, _, pos, _, _, hlab⟩ := (ctx.hR_rend.2.2.2.2.1 c_cap hc_cap_mem).2.2.2
              obtain ⟨ip, hip, hget_ip⟩ := List.mem_iff_getElem.mp hwa_p
              exact hwa_notB ((ctx.hDCS.1 wa).mp ⟨_, (hlab ⟨ip, hip⟩).trans (congrArg some hget_ip)⟩)
          rcases hcell_M_cases with ⟨h1, hom1⟩ | ⟨h2, hom2⟩ | hpair
          · exact hom_eq _ (Or.inl rfl) h1 (ctx.hM_cyl_B ▸ hom1)
          · exact hom_eq _ (Or.inr rfl) h2 (ctx.hM_cyl_B ▸ hom2)
          · -- Both endpoints of `I.M_graph.edge ⟨j, hjm⟩` are in `M_cyl.R_M.cells[idx].ports ⊆ V_ext ⊆ B_I`!
            have h1p : (ctx.I.M_graph.edge ⟨j, hjm⟩).1 ∈ ctx.M_cyl.R_M.cells[idx].ports := by
              rw [← List.mem_toFinset, hpair]; simp
            have h2p : (ctx.I.M_graph.edge ⟨j, hjm⟩).2 ∈ ctx.M_cyl.R_M.cells[idx].ports := by
              rw [← List.mem_toFinset, hpair]; simp
            have h1B : (ctx.I.M_graph.edge ⟨j, hjm⟩).1 ∈ ctx.B_I := ctx.hM_cyl_B ▸ (Finset.mem_sdiff.mp
              ((ctx.M_cyl.hRM_nodes _).mp (by
                obtain ⟨_, _, _, _, r, _, pos, _, _, hlab⟩ := ctx.M_cyl.hRM_rend.2.2.2.2.1 _ (List.getElem_mem idx.2)
                obtain ⟨ip, hip, hget_ip⟩ := List.mem_iff_getElem.mp h1p
                exact ⟨_, (hlab ⟨ip, hip⟩).trans (congrArg some hget_ip)⟩))).1
            have h2B : (ctx.I.M_graph.edge ⟨j, hjm⟩).2 ∈ ctx.B_I := ctx.hM_cyl_B ▸ (Finset.mem_sdiff.mp
              ((ctx.M_cyl.hRM_nodes _).mp (by
                obtain ⟨_, _, _, _, r, _, pos, _, _, hlab⟩ := ctx.M_cyl.hRM_rend.2.2.2.2.1 _ (List.getElem_mem idx.2)
                obtain ⟨ip, hip, hget_ip⟩ := List.mem_iff_getElem.mp h2p
                exact ⟨_, (hlab ⟨ip, hip⟩).trans (congrArg some hget_ip)⟩))).1
            have ha1B : (ctx.D.G_cap_algo.edge e).1 ∈ ctx.B_cap := by rw [hed_e]; exact (ctx.hinv_BI _ h1B).1
            have ha2B : (ctx.D.G_cap_algo.edge e).2 ∈ ctx.B_cap := by rw [hed_e]; exact (ctx.hinv_BI _ h2B).1
            rcases ctx.hDCS.2.1 c_cap hc_cap_mem with ⟨N, _, hc_grp⟩ | ⟨e0, _, hc_adj⟩
            · exfalso
              obtain ⟨_, hmem_g⟩ := (hc_grp.2.2 e.1).mp he_in_c
              rcases hmem_g with h | h
              · exact h.1 ha1B
              · exact h.1 ha2B
            · have he0_eq : e0 = s((ctx.D.G_cap_algo.edge e).1, (ctx.D.G_cap_algo.edge e).2) :=
                ((hc_adj.2.2 e.1).mp he_in_c).2.symm
              intro u
              rw [← List.mem_toFinset, hpair, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro (rfl | rfl)
                · refine ⟨(ctx.D.G_cap_algo.edge e).1, (hc_adj.1 _).mpr (by rw [he0_eq]; simp), ?_⟩
                  rw [hed_e]; exact (ctx.hinv_BI _ h1B).2
                · refine ⟨(ctx.D.G_cap_algo.edge e).2, (hc_adj.1 _).mpr (by rw [he0_eq]; simp), ?_⟩
                  rw [hed_e]; exact (ctx.hinv_BI _ h2B).2
              · rintro ⟨p, hp, rfl⟩
                have := (hc_adj.1 p).mp hp; rw [he0_eq, Sym2.mem_iff] at this
                rcases this with rfl | rfl
                · left; rw [hed_e]; exact (ctx.hinv_BI _ h1B).2
                · right; rw [hed_e]; exact (ctx.hinv_BI _ h2B).2
        -- Now handle empty vs nonempty `M_cyl.R_M.cells[idx].ports`!
        by_cases hemp : ctx.M_cyl.R_M.cells[idx].ports = []
        · rw [Fin.getElem_fin] at hemp; refine ⟨by simp [hemp], by simp [hemp]⟩
        · obtain ⟨u0, hu0⟩ := List.exists_mem_of_ne_nil _ hemp
          obtain ⟨p0, hp0, _⟩ := (hports_eq u0).mp hu0
          have hpos_c : 0 < c_cap.ports.length := List.length_pos_of_mem hp0
          obtain ⟨hcf_c, r_c, hsf_c, pos_c, hsm_c, hlt_c, hlab_c⟩ := (ctx.hR_rend.2.2.2.2.1 c_cap hc_cap_mem).2.2.2
          have hcf_in : ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_in ⟨c_cap.face, hcf_c⟩ :=
            (ctx.hCD_two_sides ⟨c_cap.face, hcf_c⟩).resolve_right (fun h => hc_cap_not_out hcf_c ⟨h, hpos_c⟩)
          have hport_in_Vin : ∀ u ∈ ctx.M_cyl.R_M.cells[idx].ports, u ∈ V_in := by
            intro u hu
            obtain ⟨p, hp, rfl⟩ := (hports_eq u).mp hu
            have huV : ctx.D.psiFromAlgo ctx.hD p ∈ ctx.M_cyl.V_ext := (ctx.M_cyl.hRM_nodes _).mp (by
              obtain ⟨_, _, _, _, r0, _, pos0, _, _, hlab0⟩ := ctx.M_cyl.hRM_rend.2.2.2.2.1 _ (List.getElem_mem idx.2)
              obtain ⟨ip, hip, hget_ip⟩ := List.mem_iff_getElem.mp hu
              exact ⟨_, (hlab0 ⟨ip, hip⟩).trans (congrArg some hget_ip)⟩)
            obtain ⟨ip, hip, hget_ip⟩ := List.mem_iff_getElem.mp hp
            let w := ctx.A.faceStep^[pos_c ⟨ip, hip⟩] r_c
            have hw_sf : ctx.A.SameFace ⟨c_cap.face, hcf_c⟩ w := hsf_c.trans (ctx.A.sameFace_faceStep_iterate r_c _)
            have hw_in : ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_in w := by
              dsimp only [Map.SameFaceSide] at hcf_in ⊢
              exact Relation.EqvGen.trans _ ⟨c_cap.face, hcf_c⟩ _ hcf_in
                (@Relation.EqvGen.mono _ _ (ctx.A.toMap.faceStepOff (ctx.A.toMap.OnCycle ctx.C_D))
                  (fun _ _ h => Or.inl h) _ _ (Map.sameFace_iff_eqvGen.mp hw_sf))
            have hw_lab : M_cap.lab w = some (ctx.D.psiFromAlgo ctx.hD p) := by
              dsimp only [M_cap, NodeMap.relabel]
              rw [hlab_c ⟨ip, hip⟩, Fin.getElem_fin, hget_ip]; rfl
            by_cases huO : ctx.D.psiFromAlgo ctx.hD p ∈ RN.V_out
            · have huD : ctx.D.psiFromAlgo ctx.hD p ∈ RN.D_I := by
                by_contra hnotD
                have hu_MI : (RN.M_out.relabel (ctx.D.psiFromAlgo ctx.hD)).IsNode (ctx.D.psiFromAlgo ctx.hD p) :=
                  RN.hR_new_map ▸ (RN.hR_new_nodes _).mpr huO
                obtain ⟨x0, hx0⟩ := hu_MI
                dsimp only [NodeMap.relabel] at hx0
                cases hmx : RN.M_out.lab x0 with
                | none => simp [hmx] at hx0
                | some v0 =>
                  simp only [hmx, Option.map_some, Option.some.injEq] at hx0
                  have hv0B : v0 ∈ ctx.B_cap := by
                    have h1 := RN.he_o_lab (RN.e_o.symm x0); rw [Equiv.apply_symm_apply] at h1
                    exact (ctx.hDCS.1 v0).mp ⟨_, h1.symm.trans hmx⟩
                  have hpB : p ∈ ctx.B_cap := (ctx.hDCS.1 p).mp ⟨w, (hlab_c ⟨ip, hip⟩).trans (congrArg some hget_ip)⟩
                  have hpv : v0 = p := by rw [← ctx.hinv_B v0 hv0B, ← ctx.hinv_B p hpB, hx0]
                  subst hpv
                  let zx := RN.e_o.symm x0
                  have hzx_lab : ctx.A.lab zx.1 = some v0 := by
                    have := RN.he_o_lab zx; simp only [zx, Equiv.apply_symm_apply] at this; exact this.symm.trans hmx
                  have hv0_out : ∃ z0, ctx.A.lab z0 = some v0 ∧ ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_out z0 := by
                    rcases zx.2 with h1 | h2
                    · exact ⟨zx.1, hzx_lab, h1⟩
                    · exact ⟨ctx.A.t2 zx.1, (ctx.hAv.2.1 zx.1).2.trans hzx_lab, h2⟩
                  have hnotD_a : v0 ∉ ctx.D_algo := fun h => hnotD (RN.hD_I_eq ▸ List.mem_map.mpr ⟨v0, h, rfl⟩)
                  have hw_out := ctx.not_on_CD_all_flags_sideOut hv0_out hnotD_a w ((hlab_c ⟨ip, hip⟩).trans (congrArg some hget_ip))
                  exact ctx.hCD_sep' (.trans _ w _ hw_in hw_out.symm)
              exact ((hV_inter _).mpr huD).2
            · -- `u ∉ RN.V_out` → `u` is a node of `M₁` (since `u ∈ M_cyl.V_ext`), and its flag in `M₁` cannot be `SideOut`, so it is `Side_in`!
              have hu_M₁ : M₁.IsNode (ctx.D.psiFromAlgo ctx.hD p) := by
                have hu_notC' := (ctx.M_cyl.hV_ext_non_dummy _ huV).1
                by_cases huΩ : ctx.D.psiFromAlgo ctx.hD p ∈ ctx.I.Ω
                · obtain ⟨k, hk, hgetk⟩ := List.mem_iff_getElem.mp huΩ
                  have hl_k : M₁.lab (M₁.faceStep^[k] f_out1) = some (ctx.D.psiFromAlgo ctx.hD p) := by
                    have h1 := hface₁_fout_iter k
                    rw [← e₁.apply_symm_apply (M₁.faceStep^[k] f_out1), hlab₁, h1, D_cap.f_out_lab ⟨k, hk⟩, Fin.getElem_fin, hgetk]
                  exact ⟨_, hl_k⟩
                · by_cases huC : ctx.D.psiFromAlgo ctx.hD p ∈ ctx.I.C
                  · obtain ⟨k, hk, hgetk⟩ := List.mem_iff_getElem.mp huC
                    exact ⟨_, (hf_C1_lab ⟨k, hk⟩).trans (congrArg some hgetk)⟩
                  · have h4 := h4_simple {ctx.D.psiFromAlgo ctx.hD p} (Finset.singleton_nonempty _)
                      (Finset.singleton_subset_iff.mpr (ctx.hM_cyl_B ▸ (Finset.mem_sdiff.mp huV).1))
                      (Finset.disjoint_singleton_left.mpr (by simpa using huΩ))
                    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by wr_omega : 0 < (simpleNbrs (setTorso ctx.I.G_cap ctx.B_I) ctx.B_I {ctx.D.psiFromAlgo ctx.hD p}).card)
                    simp only [simpleNbrs, Finset.mem_filter, Finset.mem_singleton] at hy
                    obtain ⟨hyB, _, _, rfl, hadj_uy⟩ := hy
                    have hy_notC' : y ∉ ctx.I.C' := by
                      intro hyC'
                      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hyC'
                      have hrm : r < ctx.I.C.length := by have := ctx.I.C'_length; wr_omega
                      rcases (hC'_nbrs ⟨r, hrm⟩ _ (ctx.hM_cyl_B ▸ (Finset.mem_sdiff.mp huV).1)).mp hadj_uy.symm with h | h | h | h
                      · exact huC (h ▸ List.getElem_mem _)
                      · exact huC (h ▸ List.getElem_mem _)
                      · exact hu_notC' (h ▸ List.getElem_mem _)
                      · exact hu_notC' (h ▸ List.getElem_mem _)
                    obtain ⟨zm, hzm1, hzm2, _, _⟩ := D_cap.extEdge _ y hadj_uy
                    have hzm_k : keepC' zm :=
                      ⟨fun v hv hEq => hu_notC' (Option.some.inj (hzm1.symm.trans hEq) ▸ hv),
                       fun v hv hEq => hy_notC' (Option.some.inj (hzm2.symm.trans hEq) ▸ hv)⟩
                    exact ⟨e₁ ⟨zm, hzm_k⟩, (hlab₁ _).trans hzm1⟩
              obtain ⟨z1, hz1_lab⟩ := hu_M₁
              let za := (e_s.symm (e₁.symm z1).1).1
              have hza_lab : M_cap.lab za = some (ctx.D.psiFromAlgo ctx.hD p) := by
                rw [← hlab_s (e_s.symm (e₁.symm z1).1), Equiv.apply_symm_apply, ← hlab₁ (e₁.symm z1), Equiv.apply_symm_apply]
                exact hz1_lab
              have hza_in : ctx.A.toMap.SameFaceSide ctx.C_D ctx.f_in za :=
                (ctx.hCD_two_sides za).resolve_right fun hza_out => by
                  apply huO; rw [← RN.hR_new_nodes, RN.hR_new_map]
                  exact ⟨RN.e_o ⟨za, Or.inl hza_out⟩, by
                    dsimp only [NodeMap.relabel]; rw [RN.he_o_lab]; exact hza_lab⟩
              have hz1_in : M₁.toMap.SameFaceSide C_D1 f_C1 z1 := (hM₁_side_iff z1).mpr hza_in
              exact (hMann_nodes _).mp ⟨e_ann ⟨z1, Or.inl hz1_in⟩, (hlab_ann _).trans hz1_lab⟩
          refine ⟨hport_in_Vin, fun u hu v hv huv => ?_⟩
          obtain ⟨pu, hpu, rfl⟩ := (hports_eq u).mp hu
          obtain ⟨pv, hpv, rfl⟩ := (hports_eq v).mp hv
          have huV : ctx.D.psiFromAlgo ctx.hD pu ∈ ctx.M_cyl.V_ext := hV_in_sub (hport_in_Vin _ hu)
          have hvV : ctx.D.psiFromAlgo ctx.hD pv ∈ ctx.M_cyl.V_ext := hV_in_sub (hport_in_Vin _ hv)
          -- Since `c_cap.ports` has 2 or 3 distinct elements (`pu ≠ pv`), `c_cap.face` is a digon or triangle on `Side_in`!
          have hlen_23 : c_cap.ports.length = 2 ∨ c_cap.ports.length = 3 := by
            have hle3 : c_cap.ports.length ≤ 3 := by
              rcases ctx.hDCS.2.1 c_cap hc_cap_mem with ⟨N, ⟨w, hw_lt, hw_notB, hw_nbrs⟩, hc_grp⟩ | ⟨_, ⟨j0, _, _, hje⟩, hc_adj⟩
              · rw [← List.toFinset_card_of_nodup (ctx.hR_rend.2.2.2.2.1 c_cap hc_cap_mem).1, hc_grp.1, ← hw_nbrs]
                have := ctx.hBG.1.2.2.1 w hw_lt hw_notB; wr_omega
              · have hsub : c_cap.ports.toFinset ⊆ {(ctx.D.G_cap_algo.edge j0).1, (ctx.D.G_cap_algo.edge j0).2} := by
                  intro x hx; rw [List.mem_toFinset] at hx
                  have := (hc_adj.1 x).mp hx; rw [← hje, Sym2.mem_iff] at this
                  dsimp only [LiftInputData.S_cap_algo] at this
                  rcases this with rfl | rfl <;> simp
                rw [← List.toFinset_card_of_nodup (ctx.hR_rend.2.2.2.2.1 c_cap hc_cap_mem).1]
                exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_le_two (by wr_omega))
            have hge2 : 2 ≤ c_cap.ports.length := by
              have hne_p : pu ≠ pv := fun h => huv (congrArg _ h)
              have hsub : ({pu, pv} : Finset ℕ) ⊆ c_cap.ports.toFinset := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rw [List.mem_toFinset]; rcases hx with rfl | rfl; exact hpu; exact hpv
              rw [← List.toFinset_card_of_nodup (ctx.hR_rend.2.2.2.2.1 c_cap hc_cap_mem).1]
              exact le_trans (by rw [Finset.card_pair hne_p]) (Finset.card_le_card hsub)
            wr_omega
          -- On a digon or triangle face (`faceLength ∈ {2, 3}`), any two distinct corners `pu, pv` are joined by an edge of the face!
          have hfl_r : ctx.A.faceLength r_c = c_cap.ports.length := by
            have h1 := ctx.hAv.1.faceLength_eq_of_sameFace hsf_c
            rcases hlen_23 with h2 | h3
            · rw [h1, (ctx.hDM.2.2.2 c_cap hc_cap_mem hcf_c).2 h2, h2]
            · rw [h1, (ctx.hDM.2.2.2 c_cap hc_cap_mem hcf_c).1 h3, h3]
          obtain ⟨z, hsf_z, hz_ends⟩ := digon_triangle_face_edge ctx.hAv hsf_c hsm_c hlt_c hlab_c hfl_r hlen_23 hpu hpv
            (fun h => huv (congrArg _ h))
          have hz_in : sideInEdge z := Or.inl (by
            dsimp only [Map.SameFaceSide] at hcf_in ⊢
            exact Relation.EqvGen.trans _ ⟨c_cap.face, hcf_c⟩ _ hcf_in
              (@Relation.EqvGen.mono _ _ (ctx.A.toMap.faceStepOff (ctx.A.toMap.OnCycle ctx.C_D))
                (fun _ _ h => Or.inl h) _ _ (Map.sameFace_iff_eqvGen.mp hsf_z)))
          rcases hz_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hP_ann_of_Mcap_sideIn z hz_in _ _ huV hvV
              (by simp [h1]) (by simp [h2]) huv
          · exact (hP_ann_of_Mcap_sideIn z hz_in _ _ hvV huV
              (by simp [h1]) (by simp [h2]) huv.symm).symm
  -- Assemble `AnnulusSplit ctx.I ctx.M_cyl` with `D = RN.D_I` and `R_new = RN.R_new`, then apply `lifted_vortex_depth_le_of_annulus`!
  exact hR_new_vortex_edges

/-- Construct `AnnulusSplit ctx.I ctx.M_cyl` from `RN : RNewData ctx` by simplifying `M_cap_I`
(retaining `f_out`, `C_D`, and preferring `Side_in` edges on parallel pairs), peeling `C'` via
`peel_cap_keep_conn` + `peel_cap_face_C`, and peeling along `C_D` to the `f_C1`-side, then
immediately concluding the lifted vortex depth bound via `lifted_vortex_depth_le_of_annulus`. -/
private theorem build_annulus_split_depth (ctx : Phase4Ctx) (RN : RNewData ctx)
    (hcG_valid : ((LiftInputData.c_new_G ctx.D ctx.R_cap ctx.C_D ctx.D_algo ctx.isSideOut).toSociety ctx.I.G).IsValid)
    (hcG_ports : (LiftInputData.c_new_G ctx.D ctx.R_cap ctx.C_D ctx.D_algo ctx.isSideOut).ports = RN.D_I.map (toG ctx.I)) :
    ((LiftInputData.c_new_G ctx.D ctx.R_cap ctx.C_D ctx.D_algo ctx.isSideOut).toSociety ctx.I.G).depth ≤
      ctx.I.d + 2 * (ctx.I.s / 2) + 6 := by
  obtain ⟨S1⟩ := ctx.build_annulus_stage1 RN
  obtain ⟨S2⟩ := ctx.build_annulus_stage2 RN S1
  obtain ⟨S3⟩ := ctx.build_annulus_stage3 RN S1 S2
  have hbreak_mark := ctx.build_annulus_break_mark RN S1 S2 S3
  have hR_new_vortex_edges := ctx.build_annulus_vortex_edges RN S1 S2 S3
  let FS : AnnulusSplit ctx.I ctx.M_cyl :=
    ⟨RN.D_I, RN.hD_I_nodup, RN.hD_I_sub, RN.hD_I_no_rem_priv,
      by rw [RN.hD_I_eq, List.length_map]; exact RN.hD4,
      RN.V_out, S3.V_in, RN.hV_out_sub, S3.hV_in_sub, S3.hV_inter,
      S3.M_ann, S3.hMann_v, S3.hMann_χ, S3.hMann_nodes, S3.f_D_ann, S3.f_C_ann, S3.hf_ann_ne,
      S3.hf_D_ann_app, S3.hf_C_ann_app, hbreak_mark,
      S3.P_ann, S3.hP_ann_n, S3.hP_ann_valid, S3.hP_ann_drawn, S3.hP_ann_verts, S3.hmark_edge_in_P_ann,
      RN.R_new, RN.hR_new_rend, RN.hR_new_cyl, RN.hR_new_nodes, RN.hR_new_vortex_ports,
      RN.hR_new_ord_clean, hR_new_vortex_edges, RN.hrem_edges_in_vortex, RN.hrem_verts_in_vortex,
      RN.hdummy_isolated_new⟩
  exact lifted_vortex_depth_le_of_annulus ctx.I ctx.M_cyl FS
    (LiftInputData.c_new_G ctx.D ctx.R_cap ctx.C_D ctx.D_algo ctx.isSideOut)
    hcG_valid hcG_ports RN.hc_new_G_edges_sub

end Phase4Ctx

/-! ## Section 5: Public end-to-end correctness theorem for Phase 4 (`R_G_algo_correct`) -/

public section

/-- **End-to-end correctness of Phase 4 (`R_G_algo`) of Lemma 8.7's Word-RAM algorithm**
(Section 8): given a valid input `D`, a `Disk` rendition `R_cap` of
`D.S_cap_algo` on a 4-linked bag `B_cap` with `DiskBagGuarantees`, `DiskCellStructure`, and
`IsDiskMap`, an `AlgoCycleValid` frontier cycle `(C_D, D_algo)`, and `isSideOut` matching
`sideOutProp`, the computable rendition `R_G_algo` is a cylindrical rendition of `(D.G, D.Ω)` of
depth at most `D.d + 2 * (D.s / 2) + 6`. -/
theorem LiftInputData.R_G_algo_correct (D : LiftInputData) (hD : D.IsValid)
    {B_cap : Finset ℕ} (hBG : DiskBagGuarantees D.S_cap_algo B_cap)
    {R_cap : Rendition}
    (hR_rend : R_cap.IsRendition D.S_cap_algo)
    (hDCS : DiskCellStructure D.S_cap_algo B_cap R_cap)
    (hDM : IsDiskMap D.S_cap_algo B_cap R_cap)
    {f_in : Fin R_cap.map.F}
    {C_D : List (Fin R_cap.map.F)} {D_algo : List ℕ}
    (hACV : D.AlgoCycleValid R_cap f_in C_D D_algo)
    (isSideOut : Fin R_cap.map.F → Bool)
    (hsideOut_iff : ∀ z : Fin R_cap.map.F, isSideOut z = true ↔
      ∃ h : R_cap.outer < R_cap.map.F, R_cap.map.toMap.SameFaceSide C_D ⟨R_cap.outer, h⟩ z) :
    let R_G := D.R_G_algo R_cap C_D D_algo isSideOut
    R_G.IsRendition ⟨D.G, D.Ω⟩ ∧
    R_G.IsCylindrical ∧
    R_G.DepthAtMost ⟨D.G, D.Ω⟩ (D.d + 2 * (D.s / 2) + 6) := by
  classical
  let ctx : Phase4Ctx :=
    ⟨D, hD, B_cap, R_cap, hBG, hR_rend, hDCS, hDM, f_in, C_D, D_algo, hACV, isSideOut, hsideOut_iff⟩
  obtain ⟨RN⟩ := ctx.build_R_new
  obtain ⟨hRG_rend, hRG_cyl, hcG_valid, hcG_ports⟩ := ctx.R_G_algo_isRendition_and_cyl RN
  have hdepth_vortex : ((LiftInputData.c_new_G D R_cap C_D D_algo isSideOut).toSociety ctx.I.G).depth ≤
      ctx.I.d + 2 * (ctx.I.s / 2) + 6 :=
    ctx.build_annulus_split_depth RN hcG_valid hcG_ports
  have hRG_depth : (D.R_G_algo R_cap C_D D_algo isSideOut).DepthAtMost ⟨D.G, D.Ω⟩ (D.d + 2 * (D.s / 2) + 6) := by
    rw [Rendition.depthAtMost_iff_cellSociety_depth_le hRG_rend]
    intro c hc h4
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    by_cases hkc : k = (D.R_G_algo R_cap C_D D_algo isSideOut).center
    · have hget_c : (D.R_G_algo R_cap C_D D_algo isSideOut).cells[k]'hk =
          LiftInputData.c_new_G D R_cap C_D D_algo isSideOut := by
        simp [LiftInputData.R_G_algo, hkc]
      rw [hget_c]; exact hdepth_vortex
    · have hle3 : ((D.R_G_algo R_cap C_D D_algo isSideOut).cells[k]'hk).ports.length ≤ 3 :=
        hRG_cyl.2 ⟨k, hk⟩ hkc
      change 4 ≤ ((D.R_G_algo R_cap C_D D_algo isSideOut).cells[k]'hk).ports.length at h4
      wr_omega
  exact ⟨hRG_rend, hRG_cyl, hRG_depth⟩

end

end MinorDecomp
