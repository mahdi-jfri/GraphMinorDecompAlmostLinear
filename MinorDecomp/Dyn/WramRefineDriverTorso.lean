module

public import MinorDecomp.Dyn.WramRefineDriverZeta
public import MinorDecomp.Dyn.WramRefineTorso
import MinorDecomp.Wram.FastArithHook

/-!
# From the closure stage to the torso stage of `refRefine`

The closure stage (`refZetaStage`) picks a piece `λ(a)` at every appendix `a` of the prefix and
marks the closure `X`. The torso stage (`refExtractTorso`) then reads one graph per node of the
order: the piece `λ(a)` at an appendix, and the bag with its edges at a node of the prefix. This
file fixes that graph (`refNodeGraph`) and the input of the torso stage (`refTorsoIn`), and
proves two bridges:

* `refTorso_pre`: the output of the closure stage gives the pure part of the pre of
  `refExtractTorso`;
* `refTorso_not_treewidthGt`: the graph that `refExtractTorso` returns has treewidth at most
  `2k + 1`, which the shallow stage (`refShallowStage`) needs. It is a copy of the torso of `X`
  on `Fin |X|`, and the closure stage shows that this torso has treewidth at most `2k + 1`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp
open scoped Classical

section RefTorsoBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The tree node with number `u`, if there is one. -/
noncomputable def refNodeOf (tc : ZetaTraceCtx V) (u : ℕ) : Option V :=
  if h : ∃ v, tc.ctx.nid v = u then some h.choose else none

lemma refNodeOf_nid {tc : ZetaTraceCtx V} (hinj : Function.Injective tc.ctx.nid) (v : V) :
    refNodeOf tc (tc.ctx.nid v) = some v := by
  unfold refNodeOf
  split_ifs with h
  · exact congrArg some (hinj h.choose_spec)
  · exact absurd ⟨v, rfl⟩ h

/-- The graph of node `u` that `refExtractTorso` reads: the chosen piece `λ(a)` at an appendix
`a`, and the bag with its edges at a node of the prefix. -/
noncomputable def refNodeGraph (tc : ZetaTraceCtx V) (lamIdx : List ℕ) (u : ℕ) : FinGraph :=
  match refNodeOf tc u with
  | some v => if v ∈ tc.ctx.AT.tree.appendices tc.ctx.Tpref then (decodeLamEntry tc lamIdx v).2
      else ⟨tc.ctx.AT.bag v, tc.ctx.AT.edges v⟩
  | none => ⟨∅, ∅⟩

/-- The adhesion of the node with number `u`. -/
noncomputable def refAppAdh (tc : ZetaTraceCtx V) (u : ℕ) : Finset ℕ :=
  match refNodeOf tc u with
  | some v => tc.ctx.AT.adhesion v
  | none => ∅

/-- The closure state of the node with number `u`. -/
noncomputable def refAppR (tc : ZetaTraceCtx V) (u : ℕ) : ClosureState :=
  match refNodeOf tc u with
  | some v => tc.ctx.repMap v
  | none => ∅

/-- The list of representatives of the node with number `u`. -/
noncomputable def refAppQs (tc : ZetaTraceCtx V) (u : ℕ) : List (ℕ × FinGraph) :=
  match refNodeOf tc u with
  | some v => tc.qsOf v
  | none => []

/-- The input of the torso stage, read from the output of the closure stage. -/
noncomputable def refTorsoIn (tc : ZetaTraceCtx V) (ordV : List V)
    (lamIdx inX xToV vToX : List ℕ) (capRaw : ℕ) : RefExtractTorsoIn where
  base := ⟨tc.ctx.c, tc.ctx.ell, tc.ctx.cfg.cap, tc.n, capRaw, ordV.map tc.ctx.nid,
    tc.ctx.isAppList, tc.ctx.blList, tc.ctx.bagFlat, tc.ctx.edgesFlat, tc.ctx.clStateFlat,
    lamIdx, vToX, refNodeGraph tc lamIdx, refAppAdh tc, refAppR tc, refAppQs tc⟩
  inX := inX
  xToV := xToV
  X := lambdaVerts tc.ctx.AT tc.ctx.Tpref (decodeLamEntry tc lamIdx)

/-- The graph, adhesion, state and representatives at the number of a node `v`. -/
lemma refNode_at_nid {tc : ZetaTraceCtx V} {lamIdx : List ℕ}
    (hinj : Function.Injective tc.ctx.nid) (v : V) :
    refNodeGraph tc lamIdx (tc.ctx.nid v) =
      (if v ∈ tc.ctx.AT.tree.appendices tc.ctx.Tpref then (decodeLamEntry tc lamIdx v).2
        else ⟨tc.ctx.AT.bag v, tc.ctx.AT.edges v⟩) ∧
    refAppAdh tc (tc.ctx.nid v) = tc.ctx.AT.adhesion v ∧
    refAppR tc (tc.ctx.nid v) = tc.ctx.repMap v ∧
    refAppQs tc (tc.ctx.nid v) = tc.qsOf v := by
  simp only [refNodeGraph, refAppAdh, refAppR, refAppQs, refNodeOf_nid hinj v]
  exact ⟨trivial, trivial, trivial, trivial⟩

/-- The `i`-th entry of the order is the number of a node of the dynamic program. -/
lemma refTorso_order {tc : ZetaTraceCtx V} {ordV : List V}
    (hord : IsBottomUpDPOrder tc.ctx.AT tc.ctx.Tpref ordV) {i : ℕ} (hi : i < ordV.length) :
    (ordV.map tc.ctx.nid).getD i 0 = tc.ctx.nid (ordV[i]'hi) ∧
      ordV[i]'hi ∈ dpNodes tc.ctx.AT.tree tc.ctx.Tpref := by
  refine ⟨?_, (hord.2.1 _).mp (List.getElem_mem hi)⟩
  rw [List.getD_eq_getElem _ 0 (by rw [List.length_map]; exact hi), List.getElem_map]

/-- The chosen piece at an appendix is one of its representatives. -/
lemma refLam_mem {tc : ZetaTraceCtx V} {lamIdx : List ℕ} {a : V}
    (hlam : lamIdx.getD (tc.ctx.nid a) 0 < (tc.qsOf a).length) :
    decodeLamEntry tc lamIdx a = (tc.qsOf a)[lamIdx.getD (tc.ctx.nid a) 0]'hlam ∧
      decodeLamEntry tc lamIdx a ∈ tc.qsOf a := by
  have h : decodeLamEntry tc lamIdx a = (tc.qsOf a)[lamIdx.getD (tc.ctx.nid a) 0]'hlam :=
    List.getD_eq_getElem _ _ hlam
  exact ⟨h, h ▸ List.getElem_mem hlam⟩

/-- Each graph the torso stage reads is canonical and lies inside `X`. -/
lemma refNodeGraph_canonical {ws : ℕ} {tc : ZetaTraceCtx V} {lamIdx : List ℕ}
    (htc : tc.Valid ws)
    (hlam : ∀ a ∈ tc.ctx.AT.tree.appendices tc.ctx.Tpref,
      lamIdx.getD (tc.ctx.nid a) 0 < (tc.qsOf a).length)
    {v : V} (hv : v ∈ dpNodes tc.ctx.AT.tree tc.ctx.Tpref) :
    (refNodeGraph tc lamIdx (tc.ctx.nid v)).IsCanonical ∧
      (refNodeGraph tc lamIdx (tc.ctx.nid v)).verts ⊆
        lambdaVerts tc.ctx.AT tc.ctx.Tpref (decodeLamEntry tc lamIdx) := by
  rw [(refNode_at_nid htc.1.2.2.2.2.2.1 v).1]
  split_ifs with hA
  · obtain ⟨-, hmem⟩ := refLam_mem (hlam v hA)
    refine ⟨((htc.2.2.2.2.1 v hA).1.2.2 _ hmem).1, fun x hx => ?_⟩
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hA, hx⟩)
  · have hT : v ∈ tc.ctx.Tpref := by
      rcases Finset.mem_union.mp hv with h | h
      · exact h
      · exact absurd h hA
    refine ⟨(htc.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v).2.2.2, fun x hx => ?_⟩
    exact Finset.mem_union_left _ ((RootedTD.mem_bags_iff _).mpr ⟨v, hT, hx⟩)

/-- The output of the closure stage gives the pure part of the pre of `refExtractTorso`, for
the torso input `refTorsoIn`. The two size facts `hraw` and `hws` come from the layout of the
driver. -/
lemma refTorso_pre {ws : ℕ} {tc : ZetaTraceCtx V} {ordV : List V}
    {lamIdx inX xToV vToX : List ℕ} {capRaw : ℕ}
    (htc : tc.Valid ws)
    (hord : IsBottomUpDPOrder tc.ctx.AT tc.ctx.Tpref ordV)
    (hlamL : lamIdx.length = tc.ctx.cfg.cap)
    (hlam : ∀ a ∈ tc.ctx.AT.tree.appendices tc.ctx.Tpref,
      lamIdx.getD (tc.ctx.nid a) 0 < (tc.qsOf a).length)
    (hmark : MarkSetRep tc.n inX xToV vToX
      (lambdaVerts tc.ctx.AT tc.ctx.Tpref (decodeLamEntry tc lamIdx)))
    (hraw : ordV.length * (clMaxVerts tc.ctx.c tc.ctx.ell * clMaxVerts tc.ctx.c tc.ctx.ell) ≤
      capRaw)
    (hws : ordV.length + tc.ctx.cfg.cap * ((tc.ctx.ell + 1) * (tc.ctx.ell + 1)) +
      tc.ctx.cfg.cap * clStateRowWords tc.ctx.c tc.ctx.ell +
      clMaxVerts tc.ctx.c tc.ctx.ell * clMaxVerts tc.ctx.c tc.ctx.ell + tc.n + capRaw + 64 <
        2 ^ ws) :
    (refTorsoIn tc ordV lamIdx inX xToV vToX capRaw).base.Pre ws ∧
    (∀ i < ordV.length,
      (refNodeGraph tc lamIdx ((ordV.map tc.ctx.nid).getD i 0)).IsCanonical ∧
      (refNodeGraph tc lamIdx ((ordV.map tc.ctx.nid).getD i 0)).verts ⊆
        lambdaVerts tc.ctx.AT tc.ctx.Tpref (decodeLamEntry tc lamIdx)) := by
  have hcan : ∀ i < ordV.length,
      (refNodeGraph tc lamIdx ((ordV.map tc.ctx.nid).getD i 0)).IsCanonical ∧
      (refNodeGraph tc lamIdx ((ordV.map tc.ctx.nid).getD i 0)).verts ⊆
        lambdaVerts tc.ctx.AT tc.ctx.Tpref (decodeLamEntry tc lamIdx) := by
    intro i hi
    obtain ⟨hu, hv⟩ := refTorso_order hord hi
    rw [hu]
    exact refNodeGraph_canonical htc hlam hv
  refine ⟨?_, hcan⟩
  have hW := tc.ctx.hW
  obtain ⟨hV, -, -, -, happ, hprefLt, -⟩ := htc
  obtain ⟨hdims, -, -, hcc, hce, hinj, hnid, -, -, -, hblL, hbagL, hedL, -, hclL, hisL, -, -,
    hbag, -, -, hisApp, -⟩ := hV
  obtain ⟨-, -, hE, hS, -⟩ := hdims
  rw [hcc, hce] at hE hS
  rw [hS] at hclL happ
  dsimp only [RefCollectTorsoIn.Pre, refTorsoIn]
  refine ⟨hisL, hblL, hbagL, hedL, hclL, hlamL, hmark.2.1, by rw [List.length_map]; exact hraw,
    fun i hi => ?_, by rw [List.length_map]; exact hws⟩
  rw [List.length_map] at hi
  obtain ⟨hu, hv⟩ := refTorso_order hord hi
  rw [hu]
  wr_set v := ordV[i]'hi
  obtain ⟨hG, hAdh, hR, hQs⟩ := refNode_at_nid (lamIdx := lamIdx) hinj v
  rw [hG, hAdh, hR, hQs]
  refine ⟨hnid v, fun x hx => ?_, fun hA1 => ?_, fun hA1 => ?_⟩
  · split_ifs at hx with hA
    · obtain ⟨-, hmem⟩ := refLam_mem (hlam v hA)
      exact (happ v hA).2.2.2 _ (((happ v hA).1.2.1 _).mp hmem) x hx
    · have hT : v ∈ tc.ctx.Tpref := by
        rcases Finset.mem_union.mp hv with h | h
        · exact h
        · exact absurd h hA
      exact hprefLt v hT x hx
  · have hA : v ∈ tc.ctx.AT.tree.appendices tc.ctx.Tpref := by
      by_contra hA
      rw [hisApp v hv] at hA1
      simp only [hA, ↓reduceIte, zero_ne_one] at hA1
    obtain ⟨hlamEq, -⟩ := refLam_mem (hlam v hA)
    refine ⟨le_trans (Finset.card_le_card (RootedTD.adhesion_subset_bag _ v)) (hW v),
      (happ v hA).1, (happ v hA).2.1, ?_, hlam v hA, ?_⟩
    · rw [← hE]; exact (happ v hA).2.2.1
    · simp only [hA, ↓reduceIte]
      rw [hlamEq]
  · have hA : v ∉ tc.ctx.AT.tree.appendices tc.ctx.Tpref := fun hA => by
      rw [hisApp v hv] at hA1
      simp only [hA, ↓reduceIte, ne_eq, not_true_eq_false] at hA1
    simp only [hA, ↓reduceIte]
    exact ⟨hW v, (hbag v).1, (hbag v).2.1, (hbag v).2.2.1⟩

/-- A node of the prefix or an appendix has a place in the order. -/
lemma refTorso_index {tc : ZetaTraceCtx V} {ordV : List V}
    (hord : IsBottomUpDPOrder tc.ctx.AT tc.ctx.Tpref ordV) {v : V}
    (hv : v ∈ dpNodes tc.ctx.AT.tree tc.ctx.Tpref) :
    ∃ i < (ordV.map tc.ctx.nid).length, (ordV.map tc.ctx.nid).getD i 0 = tc.ctx.nid v := by
  obtain ⟨i, hi, hvi⟩ := List.mem_iff_getElem.mp ((hord.2.1 v).mpr hv)
  refine ⟨i, by rw [List.length_map]; exact hi, ?_⟩
  rw [(refTorso_order hord hi).1, hvi]

/-- The graph that `refExtractTorso` returns is a copy of the graph `lambdaGraph` of the chosen
pieces on `Fin |X|`: its vertex `a` stands for `xToV[a]`, and its edges are the edges of the
graphs of the order, which are the edges of the chosen pieces and of the bags of the prefix. -/
lemma refTorso_adj_iff {ws : ℕ} {tc : ZetaTraceCtx V} {ordV : List V}
    {lamIdx inX xToV vToX : List ℕ} {G : Graph}
    (htc : tc.Valid ws)
    (hord : IsBottomUpDPOrder tc.ctx.AT tc.ctx.Tpref ordV)
    (hlam : ∀ a ∈ tc.ctx.AT.tree.appendices tc.ctx.Tpref,
      lamIdx.getD (tc.ctx.nid a) 0 < (tc.qsOf a).length)
    (hmark : MarkSetRep tc.n inX xToV vToX
      (lambdaVerts tc.ctx.AT tc.ctx.Tpref (decodeLamEntry tc lamIdx)))
    (hadj : ∀ a b, G.adj.Adj a b ↔ a < xToV.length ∧ b < xToV.length ∧
      ∃ i < (ordV.map tc.ctx.nid).length, s(xToV.getD a 0, xToV.getD b 0) ∈
        (refNodeGraph tc lamIdx ((ordV.map tc.ctx.nid).getD i 0)).edges) :
    ∀ a < xToV.length, ∀ b < xToV.length, G.adj.Adj a b ↔
      (lambdaGraph tc.ctx.AT tc.ctx.Tpref (decodeLamEntry tc lamIdx)).Adj (xToV.getD a 0)
        (xToV.getD b 0) := by
  intro a ha b hb
  have hinj : Function.Injective tc.ctx.nid := htc.1.2.2.2.2.2.1
  have hne : a ≠ b → xToV.getD a 0 ≠ xToV.getD b 0 := fun hab h => by
    rw [List.getD_eq_getElem _ 0 ha, List.getD_eq_getElem _ 0 hb] at h
    exact hab ((List.Nodup.getElem_inj_iff hmark.2.2.2.2.1).mp h)
  constructor
  · intro hG
    obtain ⟨-, -, i, hi, he⟩ := (hadj a b).mp hG
    refine ⟨hne (G.adj.ne_of_adj hG), ?_⟩
    rw [List.length_map] at hi
    obtain ⟨hu, hv⟩ := refTorso_order hord hi
    have hcan := (refNodeGraph_canonical htc hlam hv).1
    rw [hu] at he
    rw [(refNode_at_nid hinj _).1] at he hcan
    split_ifs at he hcan with hA
    · refine Or.inr ⟨_, hA, hne (G.adj.ne_of_adj hG), (hcan _ he).2 _ (Sym2.mem_mk_left _ _),
        (hcan _ he).2 _ (Sym2.mem_mk_right _ _), he⟩
    · have hT : ordV[i]'hi ∈ tc.ctx.Tpref := by
        rcases Finset.mem_union.mp hv with h | h
        · exact h
        · exact absurd h hA
      exact Or.inl ⟨_, hT, he⟩
  · rintro ⟨-, ⟨x, hx, he⟩ | ⟨x, hx, hxadj⟩⟩
    · obtain ⟨i, hi, hxi⟩ := refTorso_index hord (Finset.mem_union_left _ hx)
      refine (hadj a b).mpr ⟨ha, hb, i, hi, ?_⟩
      have hA : x ∉ tc.ctx.AT.tree.appendices tc.ctx.Tpref := fun h =>
        ((RootedTree.mem_appendices_iff _).mp h).1 hx
      rw [hxi, (refNode_at_nid hinj _).1]
      simp only [hA, ↓reduceIte]
      exact he
    · obtain ⟨i, hi, hxi⟩ := refTorso_index hord (Finset.mem_union_right _ hx)
      refine (hadj a b).mpr ⟨ha, hb, i, hi, ?_⟩
      rw [hxi, (refNode_at_nid hinj _).1]
      simp only [hx, ↓reduceIte]
      exact hxadj.2.2.2

/-- The graph that `refExtractTorso` returns has treewidth at most `2k + 1`. It is a copy of
`lambdaGraph` on `Fin |X|` (`refTorso_adj_iff`), which has treewidth at most `2k + 1` on `X` by
the closure stage. -/
lemma refTorso_not_treewidthGt {ws : ℕ} {tc : ZetaTraceCtx V} {ordV : List V}
    {lamIdx inX xToV vToX : List ℕ} {G : Graph}
    (htc : tc.Valid ws)
    (hord : IsBottomUpDPOrder tc.ctx.AT tc.ctx.Tpref ordV)
    (hlam : ∀ a ∈ tc.ctx.AT.tree.appendices tc.ctx.Tpref,
      lamIdx.getD (tc.ctx.nid a) 0 < (tc.qsOf a).length)
    (hmark : MarkSetRep tc.n inX xToV vToX
      (lambdaVerts tc.ctx.AT tc.ctx.Tpref (decodeLamEntry tc lamIdx)))
    (htw : TreewidthAtMost (lambdaGraph tc.ctx.AT tc.ctx.Tpref (decodeLamEntry tc lamIdx))
      (lambdaVerts tc.ctx.AT tc.ctx.Tpref (decodeLamEntry tc lamIdx)) (2 * tc.ctx.k + 1))
    (hn : G.n = xToV.length) (hsimp : G.IsSimple)
    (hadj : ∀ a b, G.adj.Adj a b ↔ a < xToV.length ∧ b < xToV.length ∧
      ∃ i < (ordV.map tc.ctx.nid).length, s(xToV.getD a 0, xToV.getD b 0) ∈
        (refNodeGraph tc lamIdx ((ordV.map tc.ctx.nid).getD i 0)).edges) :
    ¬ G.TreewidthGt (2 * tc.ctx.k + 1) :=
  torsoGraph_not_treewidthGt (nX := 0) hmark hn hsimp
    (refTorso_adj_iff htc hord hlam hmark hadj) htw

end RefTorsoBridge

end MinorDecomp.Dyn
