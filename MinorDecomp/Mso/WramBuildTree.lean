module

public import MinorDecomp.Mso.BuildTreePure
public import MinorDecomp.Mso.Spec
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM binary tree builder (`attachEdges`, `buildCombs`, `fixSentinel`, `emitTreeEdges`, `orderBinaryTree`, `buildTree`)

This file implements the remaining Word-RAM procedures that turn a labelled graph `L` and width-`k`
tree decomposition `D` into the explicit binary tree arrays `(tLabel, tLeft, tRight)`,
topological order `tOrder` (parent-before-child), and vertex/edge node maps `(vertNode, edgeNode)`:

1. `attachEdges`: attaches each graph edge to its owner bag's left chain (`attachEdgesFold`).
2. `buildCombs`: links each non-root bag into its parent's right-leaning comb (`buildCombsFold`).
3. `fixSentinel`: replaces the temporary sentinel `maxNodes` with `nT` (`fixSentinelList`).
4. `emitTreeEdges`: emits directed parent→child edges `(u, tLeft[u])`, `(u, tRight[u])`.
5. `orderBinaryTree`: runs `emitTreeEdges`, `adjBuild`, `bfs`, `makeDepthPairs`, `adjBuild` to
   produce `tOrder` satisfying `IsTopOrder nT tLeft tRight tOrder`.
6. `buildTree`: drives `rootTree`, `fillConst`, `colorAllBags`, `attachEdges`, `buildCombs`,
   `fixSentinel`, and `orderBinaryTree` in linear time `O_k(|L| + |D|)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Mso

/-! ## Helpers for `edgeCells` -/

private theorem edgeCells_getD_fst {E : List (ℕ × ℕ)} {i : ℕ} (hi : i < E.length) :
    (edgeCells E).getD (2 * i) 0 = (E[i]'hi).1 := by
  induction E generalizing i with
  | nil => simp at hi
  | cons e rest ih =>
    cases i with
    | zero => simp [edgeCells]
    | succ i' =>
      have hi' : i' < rest.length := by simp at hi; wr_omega
      simpa [edgeCells, show 2 * (i' + 1) = 2 * i' + 2 by wr_omega] using ih hi'

private theorem edgeCells_getD_snd {E : List (ℕ × ℕ)} {i : ℕ} (hi : i < E.length) :
    (edgeCells E).getD (2 * i + 1) 0 = (E[i]'hi).2 := by
  induction E generalizing i with
  | nil => simp at hi
  | cons e rest ih =>
    cases i with
    | zero => simp [edgeCells]
    | succ i' =>
      have hi' : i' < rest.length := by simp at hi; wr_omega
      simpa [edgeCells, show 2 * (i' + 1) + 1 = 2 * i' + 1 + 2 by wr_omega] using ih hi'

/-! ## Word-RAM `attachEdges` -/

/-- Attach every edge `e ∈ [0, m)` to its owner bag's left chain.
Arguments: `kPlus1, le, baseEdge, m, eAddr, elAddr, birth, depth, col, tLabel, tLeft, edgeNode, nxt`.
Returns the updated `nxt`. -/
wram_def attachEdges
    (kPlus1, le, baseEdge, m, eAddr, elAddr, birth, depth, col, tLabel, tLeft, edgeNode, nxt) {
  for i in 0 .. m {
    u := mem[eAddr + (i + i)]
    v := mem[eAddr + (i + i + 1)]
    bu := mem[birth + u]
    bv := mem[birth + v]
    du := mem[depth + bu]
    dv := mem[depth + bv]
    own := bu
    if du < dv {
      own := bv
    }
    bu := mem[col + u]
    bv := mem[col + v]
    du := mem[elAddr + i]
    dv := baseEdge + (bu * kPlus1 + bv) * le + du
    bu := mem[tLeft + own]
    mem[tLabel + nxt] := dv
    mem[tLeft + nxt] := bu
    mem[tLeft + own] := nxt
    mem[edgeNode + i] := nxt
    nxt := nxt + 1
  }
  return nxt
}

/-- Logical input bundle for `attachEdges`. -/
structure AttachEdgesInput where
  edges : List (ℕ × ℕ)
  eLabel : List ℕ
  birth : List ℕ
  depth : List ℕ
  col : List ℕ
  st : EdgeAttachState

def attachEdgesSpec (w kPlus1 le baseEdge : ℕ) : Spec AttachEdgesInput where
  pre := fun x args =>
    ⨆ eAddr : ℕ, ⨆ elAddr : ℕ, ⨆ birAddr : ℕ, ⨆ depAddr : ℕ, ⨆ colAddr : ℕ,
    ⨆ tlAddr : ℕ, ⨆ lAddr : ℕ, ⨆ enAddr : ℕ,
      ⌜args = [kPlus1, le, baseEdge, x.edges.length, eAddr, elAddr, birAddr, depAddr, colAddr,
          tlAddr, lAddr, enAddr, x.st.nxt] ∧
        x.eLabel.length = x.edges.length ∧
        x.st.edgeNode.length = x.edges.length ∧
        x.col.length = x.birth.length ∧
        x.st.tLabel.length = x.st.tLeft.length ∧
        x.depth.length ≤ x.st.tLeft.length ∧
        x.st.nxt + x.edges.length ≤ x.st.tLeft.length ∧
        x.st.nxt + x.edges.length < 2 ^ w ∧
        (∀ e ∈ x.edges, e.1 < x.birth.length ∧ e.2 < x.birth.length) ∧
        (∀ v < x.birth.length, x.birth.getD v 0 < x.depth.length) ∧
        (∀ v < x.col.length, x.col.getD v 0 < kPlus1) ∧
        (∀ el ∈ x.eLabel, el < le) ∧
        baseEdge + kPlus1 * kPlus1 * le < 2 ^ w⌝ *
        Assn.list eAddr (edgeCells x.edges) *
        Assn.list elAddr x.eLabel *
        Assn.list birAddr x.birth *
        Assn.list depAddr x.depth *
        Assn.list colAddr x.col *
        Assn.list tlAddr x.st.tLabel *
        Assn.list lAddr x.st.tLeft *
        Assn.list enAddr x.st.edgeNode
  post := fun x args v =>
    let stF := attachEdgesFold kPlus1 le baseEdge x.edges x.eLabel x.birth x.depth x.col x.st x.edges.length
    ⨆ eAddr : ℕ, ⨆ elAddr : ℕ, ⨆ birAddr : ℕ, ⨆ depAddr : ℕ, ⨆ colAddr : ℕ,
    ⨆ tlAddr : ℕ, ⨆ lAddr : ℕ, ⨆ enAddr : ℕ,
      ⌜args = [kPlus1, le, baseEdge, x.edges.length, eAddr, elAddr, birAddr, depAddr, colAddr,
          tlAddr, lAddr, enAddr, x.st.nxt] ∧
        v = stF.nxt⌝ *
        Assn.list eAddr (edgeCells x.edges) *
        Assn.list elAddr x.eLabel *
        Assn.list birAddr x.birth *
        Assn.list depAddr x.depth *
        Assn.list colAddr x.col *
        Assn.list tlAddr stF.tLabel *
        Assn.list lAddr stF.tLeft *
        Assn.list enAddr stF.edgeNode

theorem attachEdges_meets {w kPlus1 le baseEdge : ℕ} {p : Program} {f : ℕ}
    (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some attachEdges) :
    Meets w p f ((attachEdgesSpec w kPlus1 le baseEdge).withCost fun x _ =>
      140 * x.edges.length + 30) := by
  sep_enter x with hel hen hcol htl hdep hnxt hnxtw hends hbir hcol_lt hel_lt hcode_w
  sep_words
  have hedg_len : (edgeCells x.edges).length = 2 * x.edges.length := by
    rw [length_edgeCells]; wr_omega
  sep_for (fun i (tmp : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let cur := attachEdgesFold kPlus1 le baseEdge x.edges x.eLabel x.birth x.depth x.col x.st i
    ⟨[kPlus1, le, baseEdge, x.edges.length, eAddr, elAddr, birAddr, depAddr, colAddr, tlAddr, lAddr, enAddr, cur.nxt,
        i, tmp.1, tmp.2.1, tmp.2.2.1, tmp.2.2.2.1, tmp.2.2.2.2.1, tmp.2.2.2.2.2.1, tmp.2.2.2.2.2.2],
      i ≤ x.edges.length,
      130 * (x.edges.length - i) + 15,
      [Assn.list eAddr (edgeCells x.edges),
       Assn.list elAddr x.eLabel,
       Assn.list birAddr x.birth,
       Assn.list depAddr x.depth,
       Assn.list colAddr x.col,
       Assn.list tlAddr cur.tLabel,
       Assn.list lAddr cur.tLeft,
       Assn.list enAddr cur.edgeNode]⟩)
    with ⟨u0, v0, bu0, bv0, du0, dv0, own0⟩
  · generalize hcur : attachEdgesFold kPlus1 le baseEdge x.edges x.eLabel x.birth x.depth x.col x.st i = cur
    have hcur_lens : cur.tLabel.length = x.st.tLabel.length ∧ cur.tLeft.length = x.st.tLeft.length ∧
        cur.edgeNode.length = x.st.edgeNode.length ∧ cur.nxt = x.st.nxt + i := by
      rw [← hcur]; exact attachEdgesFold_lengths ..
    have hlt_m : i < x.edges.length := by wr_omega
    have hmem_e : x.edges[i]'hlt_m ∈ x.edges := List.getElem_mem hlt_m
    have hmem_el : x.eLabel[i]'(by wr_omega) ∈ x.eLabel := List.getElem_mem (by wr_omega)
    have hget_e : x.edges.getD i (0, 0) = x.edges[i]'hlt_m := List.getD_eq_getElem _ _ hlt_m
    have hget_el : x.eLabel.getD i 0 = x.eLabel[i]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    have hu_lt : (x.edges[i]'hlt_m).1 < x.birth.length := (hends _ hmem_e).1
    have hv_lt : (x.edges[i]'hlt_m).2 < x.birth.length := (hends _ hmem_e).2
    have hbu_lt : x.birth.getD (x.edges[i]'hlt_m).1 0 < x.depth.length := hbir _ hu_lt
    have hbv_lt : x.birth.getD (x.edges[i]'hlt_m).2 0 < x.depth.length := hbir _ hv_lt
    have hcu_lt : x.col.getD (x.edges[i]'hlt_m).1 0 < kPlus1 := hcol_lt _ (by wr_omega)
    have hcv_lt : x.col.getD (x.edges[i]'hlt_m).2 0 < kPlus1 := hcol_lt _ (by wr_omega)
    have hel_i : x.eLabel[i]'(by wr_omega) < le := hel_lt _ hmem_el
    have hec0 : (edgeCells x.edges)[i + i]'(by wr_omega) = (x.edges[i]'hlt_m).1 := by
      have := edgeCells_getD_fst hlt_m
      rw [List.getD_eq_getElem _ _ (by wr_omega)] at this
      convert this using 2; wr_omega
    have hec1 : (edgeCells x.edges)[i + i + 1]'(by wr_omega) = (x.edges[i]'hlt_m).2 := by
      have := edgeCells_getD_snd hlt_m
      rw [List.getD_eq_getElem _ _ (by wr_omega)] at this
      convert this using 2; wr_omega
    have hstep_eq : attachEdgesFold kPlus1 le baseEdge x.edges x.eLabel x.birth x.depth x.col x.st (i + 1) =
        attachEdgesStep kPlus1 le baseEdge x.birth x.depth x.col cur i
          (x.edges[i]'hlt_m).1 (x.edges[i]'hlt_m).2 (x.eLabel[i]'(by wr_omega)) := by
      dsimp only [attachEdgesFold]
      rw [hcur, hget_e, hget_el]
    have hprod_lt : (x.col.getD (x.edges[i]'hlt_m).1 0 * kPlus1 + x.col.getD (x.edges[i]'hlt_m).2 0) * le +
        x.eLabel[i]'(by wr_omega) < kPlus1 * kPlus1 * le := by
      have h1 : x.col.getD (x.edges[i]'hlt_m).1 0 * kPlus1 + x.col.getD (x.edges[i]'hlt_m).2 0 + 1 ≤
          kPlus1 * kPlus1 := by
        have hmul : (x.col.getD (x.edges[i]'hlt_m).1 0 + 1) * kPlus1 ≤ kPlus1 * kPlus1 :=
          Nat.mul_le_mul_right kPlus1 (by wr_omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul; wr_omega
      have h2 : (x.col.getD (x.edges[i]'hlt_m).1 0 * kPlus1 + x.col.getD (x.edges[i]'hlt_m).2 0 + 1) * le ≤
          kPlus1 * kPlus1 * le := Nat.mul_le_mul_right le h1
      rw [Nat.add_mul, Nat.one_mul] at h2; wr_omega
    have hprod1_lt : x.col.getD (x.edges[i]'hlt_m).1 0 * kPlus1 < 2 ^ w := by
      have hle_pos : 1 ≤ le := by wr_omega
      have : x.col.getD (x.edges[i]'hlt_m).1 0 * kPlus1 ≤
          (x.col.getD (x.edges[i]'hlt_m).1 0 * kPlus1) * le := Nat.le_mul_of_pos_right _ hle_pos
      have : (x.col.getD (x.edges[i]'hlt_m).1 0 * kPlus1) * le ≤ kPlus1 * kPlus1 * le := by
        have := Nat.mul_le_mul_right kPlus1 (show x.col.getD (x.edges[i]'hlt_m).1 0 ≤ kPlus1 by wr_omega)
        exact Nat.mul_le_mul_right le this
      wr_omega
    have hprod2_lt : x.col.getD (x.edges[i]'hlt_m).1 0 * kPlus1 + x.col.getD (x.edges[i]'hlt_m).2 0 < 2 ^ w := by
      have hle_pos : 1 ≤ le := by wr_omega
      have : x.col.getD (x.edges[i]'hlt_m).1 0 * kPlus1 + x.col.getD (x.edges[i]'hlt_m).2 0 ≤
          (x.col.getD (x.edges[i]'hlt_m).1 0 * kPlus1 + x.col.getD (x.edges[i]'hlt_m).2 0) * le :=
        Nat.le_mul_of_pos_right _ hle_pos
      wr_omega
    have hk1_w : kPlus1 < 2 ^ w := by
      have h1 : kPlus1 ≤ kPlus1 * kPlus1 := Nat.le_mul_of_pos_right _ (by wr_omega)
      have h2 : kPlus1 * kPlus1 ≤ kPlus1 * kPlus1 * le := Nat.le_mul_of_pos_right _ (by wr_omega)
      wr_omega
    have hle_w : le < 2 ^ w := by
      have h1 : 1 ≤ kPlus1 * kPlus1 := Nat.mul_pos (by wr_omega) (by wr_omega)
      have h2 : le ≤ kPlus1 * kPlus1 * le := Nat.le_mul_of_pos_left _ h1
      wr_omega
    have hbase_w : baseEdge < 2 ^ w := by wr_omega
    have hbu_eq : x.birth[(x.edges[i]'hlt_m).1]'hu_lt = x.birth.getD (x.edges[i]'hlt_m).1 0 :=
      (List.getD_eq_getElem _ _ hu_lt).symm
    have hbv_eq : x.birth[(x.edges[i]'hlt_m).2]'hv_lt = x.birth.getD (x.edges[i]'hlt_m).2 0 :=
      (List.getD_eq_getElem _ _ hv_lt).symm
    have hdu_eq : x.depth[x.birth.getD (x.edges[i]'hlt_m).1 0]'hbu_lt =
        x.depth.getD (x.birth.getD (x.edges[i]'hlt_m).1 0) 0 := (List.getD_eq_getElem _ _ hbu_lt).symm
    have hdv_eq : x.depth[x.birth.getD (x.edges[i]'hlt_m).2 0]'hbv_lt =
        x.depth.getD (x.birth.getD (x.edges[i]'hlt_m).2 0) 0 := (List.getD_eq_getElem _ _ hbv_lt).symm
    have hcu_eq : x.col[(x.edges[i]'hlt_m).1]'(by wr_omega) = x.col.getD (x.edges[i]'hlt_m).1 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hcv_eq : x.col[(x.edges[i]'hlt_m).2]'(by wr_omega) = x.col.getD (x.edges[i]'hlt_m).2 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    rw [hstep_eq]
    dsimp only [attachEdgesStep]
    sep_step -- u := mem[eAddr + (i + i)]
    rw [hec0] at *; subst u
    sep_step -- v := mem[eAddr + (i + i + 1)]
    rw [hec1] at *; subst v
    sep_step -- bu := mem[birth + u]
    rw [hbu_eq] at *; subst bu
    sep_step -- bv := mem[birth + v]
    rw [hbv_eq] at *; subst bv
    sep_step -- du := mem[depth + bu]
    rw [hdu_eq] at *; subst du
    sep_step -- dv := mem[depth + bv]
    rw [hdv_eq] at *; subst dv
    sep_step -- own := bu
    try subst own
    sep_step -- if du < dv
    · simp only [show x.depth.getD (x.birth.getD (x.edges[i]'hlt_m).1 0) 0 <
          x.depth.getD (x.birth.getD (x.edges[i]'hlt_m).2 0) 0 by wr_omega, ↓reduceIte]
      sep_step -- own := bv
      try subst own
      sep_step -- bu := mem[col + u]
      rw [hcu_eq] at *; try subst bu
      sep_step -- bv := mem[col + v]
      rw [hcv_eq] at *; try subst bv
      sep_step -- du := mem[elAddr + i]
      try subst du
      sep_step -- dv := code
      try subst dv
      sep_step -- bu := mem[tLeft + own]
      have holdL_bv : cur.tLeft[x.birth.getD (x.edges[i]'hlt_m).2 0]'(by wr_omega) =
          cur.tLeft.getD (x.birth.getD (x.edges[i]'hlt_m).2 0) 0 :=
        (List.getD_eq_getElem cur.tLeft 0 (by wr_omega)).symm
      rw [holdL_bv] at *; try subst bu
      sep_run
      all_goals try rw [List.getD_eq_getElem cur.tLeft 0 (by wr_omega)]
    · simp only [show ¬ x.depth.getD (x.birth.getD (x.edges[i]'hlt_m).1 0) 0 <
          x.depth.getD (x.birth.getD (x.edges[i]'hlt_m).2 0) 0 by wr_omega, ↓reduceIte]
      sep_step -- Stmt.nop
      sep_step -- bu := mem[col + u]
      rw [hcu_eq] at *; try subst bu
      sep_step -- bv := mem[col + v]
      rw [hcv_eq] at *; try subst bv
      sep_step -- du := mem[elAddr + i]
      try subst du
      sep_step -- dv := code
      try subst dv
      sep_step -- bu := mem[tLeft + own]
      have holdL_bu : cur.tLeft[x.birth.getD (x.edges[i]'hlt_m).1 0]'(by wr_omega) =
          cur.tLeft.getD (x.birth.getD (x.edges[i]'hlt_m).1 0) 0 :=
        (List.getD_eq_getElem cur.tLeft 0 (by wr_omega)).symm
      rw [holdL_bu] at *; try subst bu
      sep_run
      all_goals try rw [List.getD_eq_getElem cur.tLeft 0 (by wr_omega)]
  · sep_run

/-! ## Word-RAM `buildCombs` -/

/-- Link every non-root bag `t ∈ [1, kBags)` into its parent's right comb, allocating `.glue`
nodes starting at `nxt`.
Arguments: `glueCode, kBags, maxNodes, par, tLabel, tLeft, tRight, nxt`. Returns updated `nxt`. -/
wram_def buildCombs (glueCode, kBags, maxNodes, par, tLabel, tLeft, tRight, nxt) {
  limit := kBags - 1
  for i in 0 .. limit {
    t := i + 1
    p := mem[par + t]
    cur := mem[tRight + p]
    if cur == maxNodes {
      mem[tRight + p] := t
    } else {
      mem[tLabel + nxt] := glueCode
      mem[tLeft + nxt] := t
      mem[tRight + nxt] := cur
      mem[tRight + p] := nxt
      nxt := nxt + 1
    }
  }
  return nxt
}

/-- Logical input bundle for `buildCombs`. -/
structure BuildCombsInput where
  kBags : ℕ
  maxNodes : ℕ
  par : List ℕ
  st : CombState

def buildCombsSpec (w glueCode : ℕ) : Spec BuildCombsInput where
  pre := fun x args =>
    ⨆ parAddr : ℕ, ⨆ tlAddr : ℕ, ⨆ lAddr : ℕ, ⨆ rAddr : ℕ,
      ⌜args = [glueCode, x.kBags, x.maxNodes, parAddr, tlAddr, lAddr, rAddr, x.st.nxt] ∧
        0 < x.kBags ∧
        x.par.length = x.kBags ∧
        x.st.tLabel.length = x.maxNodes ∧
        x.st.tLeft.length = x.maxNodes ∧
        x.st.tRight.length = x.maxNodes ∧
        x.st.nxt + (x.kBags - 1) ≤ x.maxNodes ∧
        x.maxNodes < 2 ^ w ∧
        glueCode < 2 ^ w ∧
        (∀ t, 1 ≤ t → t < x.kBags → x.par.getD t 0 < x.kBags ∧ x.kBags ≤ x.maxNodes)⌝ *
        Assn.list parAddr x.par *
        Assn.list tlAddr x.st.tLabel *
        Assn.list lAddr x.st.tLeft *
        Assn.list rAddr x.st.tRight
  post := fun x args v =>
    let stF := buildCombsFold glueCode x.maxNodes x.par x.st (x.kBags - 1)
    ⨆ parAddr : ℕ, ⨆ tlAddr : ℕ, ⨆ lAddr : ℕ, ⨆ rAddr : ℕ,
      ⌜args = [glueCode, x.kBags, x.maxNodes, parAddr, tlAddr, lAddr, rAddr, x.st.nxt] ∧
        v = stF.nxt⌝ *
        Assn.list parAddr x.par *
        Assn.list tlAddr stF.tLabel *
        Assn.list lAddr stF.tLeft *
        Assn.list rAddr stF.tRight

theorem buildCombs_meets {w glueCode : ℕ} {p : Program} {f : ℕ}
    (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some buildCombs) :
    Meets w p f ((buildCombsSpec w glueCode).withCost fun x _ => 80 * x.kBags + 30) := by
  sep_enter x with hk hpar htl hl hr hnxt hmaxw hgw hpar_lt
  sep_words
  sep_step -- limit := kBags - 1
  sep_for (fun i (tmp : ℕ × ℕ × ℕ) =>
    let cur := buildCombsFold glueCode x.maxNodes x.par x.st i
    ⟨[glueCode, x.kBags, x.maxNodes, parAddr, tlAddr, lAddr, rAddr, cur.nxt, x.kBags - 1, i, tmp.1, tmp.2.1, tmp.2.2],
      i ≤ x.kBags - 1,
      70 * (x.kBags - 1 - i) + 15,
      [Assn.list parAddr x.par,
       Assn.list tlAddr cur.tLabel,
       Assn.list lAddr cur.tLeft,
       Assn.list rAddr cur.tRight]⟩)
    with ⟨t0, p0, cur0⟩
  · generalize hcur : buildCombsFold glueCode x.maxNodes x.par x.st i = cur
    have hcur_lens : cur.tLabel.length = x.st.tLabel.length ∧ cur.tLeft.length = x.st.tLeft.length ∧
        cur.tRight.length = x.st.tRight.length ∧ x.st.nxt ≤ cur.nxt ∧ cur.nxt ≤ x.st.nxt + i := by
      rw [← hcur]; exact buildCombsFold_lengths ..
    have hp_lt : x.par.getD (i + 1) 0 < x.maxNodes := by
      have := hpar_lt (i + 1) (by wr_omega) (by wr_omega); wr_omega
    have hstep_eq : buildCombsFold glueCode x.maxNodes x.par x.st (i + 1) =
        buildCombsStep glueCode x.maxNodes x.par cur (i + 1) := by
      dsimp only [buildCombsFold]; rw [hcur]
    rw [hstep_eq]
    dsimp only [buildCombsStep]
    have hpar_i : x.par[i + 1]'(by wr_omega) = x.par.getD (i + 1) 0 :=
      (List.getD_eq_getElem x.par 0 (by wr_omega)).symm
    have htr_p : cur.tRight[x.par.getD (i + 1) 0]'(by wr_omega) =
        cur.tRight.getD (x.par.getD (i + 1) 0) 0 :=
      (List.getD_eq_getElem cur.tRight 0 (by wr_omega)).symm
    sep_step -- t := i + 1
    sep_step -- p := mem[par + t]
    rw [hpar_i] at *; subst p_1
    sep_step -- cur := mem[tRight + p]
    rw [htr_p] at *; try subst cur_1
    sep_step -- if cur == maxNodes
    · simp only [show cur.tRight.getD (x.par.getD (i + 1) 0) 0 = x.maxNodes by wr_omega, ↓reduceIte]
      sep_run
    · simp only [show ¬ cur.tRight.getD (x.par.getD (i + 1) 0) 0 = x.maxNodes by wr_omega, ↓reduceIte]
      sep_run
  · sep_run

/-! ## Word-RAM `fixSentinel` -/

/-- Replace every occurrence of `oldVal` in `arr[0 .. nT)` with `newVal`. -/
wram_def fixSentinel (arr, nT, oldVal, newVal) {
  for i in 0 .. nT {
    v := mem[arr + i]
    if v == oldVal {
      mem[arr + i] := newVal
    }
  }
  return 0
}

def fixSentinelSpec : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (xs, oldVal, newVal) args => ⨆ arr : ℕ,
    ⌜args = [arr, xs.length, oldVal, newVal]⌝ * Assn.list arr xs
  post := fun (xs, oldVal, newVal) args v => ⨆ arr : ℕ,
    ⌜args = [arr, xs.length, oldVal, newVal] ∧ v = 0⌝ *
      Assn.list arr (xs.map fun y => if y = oldVal then newVal else y)

theorem fixSentinel_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some fixSentinel) :
    Meets w p f (fixSentinelSpec.withCost fun x _ => 40 * x.1.length + 20) := by
  sep_enter ⟨xs, oldVal, newVal⟩
  sep_words
  let g : ℕ → ℕ := fun y => if y = oldVal then newVal else y
  sep_apply (show Assn.list arr xs = Assn.list arr ((xs.take 0).map g ++ xs.drop 0) by simp)
  sep_for (fun i (v0 : ℕ) =>
    ⟨[arr, xs.length, oldVal, newVal, i, v0], i ≤ xs.length, 30 * (xs.length - i) + 10,
      [Assn.list arr ((xs.take i).map g ++ xs.drop i)]⟩)
    with v0
  · have hlt : i < xs.length := by wr_omega
    have hlen_l : ((xs.take i).map g ++ xs.drop i).length = xs.length := by
      simp [Nat.min_eq_left (by wr_omega : i ≤ xs.length)]; wr_omega
    have hget_i : ((xs.take i).map g ++ xs.drop i)[i]'(by wr_omega) = xs[i]'hlt := by
      have hpre_len : ((xs.take i).map g).length = i := by simp [Nat.min_eq_left (by wr_omega : i ≤ xs.length)]
      rw [List.getElem_append_right (by wr_omega), List.getElem_drop]
      congr 1; wr_omega
    have htake_s : (xs.take (i + 1)).map g ++ xs.drop (i + 1) =
        ((xs.take i).map g ++ xs.drop i).set i (g (xs[i]'hlt)) := by
      have hdrop : xs.drop i = xs[i]'hlt :: xs.drop (i + 1) := List.drop_eq_getElem_cons hlt
      have ht1 : xs.take (i + 1) = xs.take i ++ [xs[i]'hlt] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
      have hpre_len : ((xs.take i).map g).length = i := by simp [Nat.min_eq_left (by wr_omega : i ≤ xs.length)]
      rw [ht1, List.map_append, List.map_singleton, List.append_assoc, List.singleton_append,
        hdrop, List.set_append_right _ _ (by wr_omega), hpre_len, Nat.sub_self, List.set_cons_zero]
    have hno_chg : xs[i]'hlt ≠ oldVal →
        (xs.take (i + 1)).map g ++ xs.drop (i + 1) = (xs.take i).map g ++ xs.drop i := by
      intro hne
      have hdrop : xs.drop i = xs[i]'hlt :: xs.drop (i + 1) := List.drop_eq_getElem_cons hlt
      have ht1 : xs.take (i + 1) = xs.take i ++ [xs[i]'hlt] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
      rw [ht1, List.map_append, List.map_singleton, List.append_assoc, List.singleton_append, hdrop]
      simp [g, hne]
    sep_step -- v := mem[arr + i]
    rw [hget_i] at hv; subst hv
    sep_step -- if v == oldVal
    · rw [htake_s]; simp only [g, show xs[i]'hlt = oldVal by wr_omega, ↓reduceIte]
      sep_run
    · rw [hno_chg (by wr_omega)]
      sep_run
  · rw [List.take_length, List.drop_length, List.append_nil]
    sep_run

/-! ## Word-RAM `emitTreeEdges` -/

/-- Emit all directed parent→child edges `(u, tLeft[u])` (if `< nT`) and `(u, tRight[u])` (if `< nT`)
into `out` as interleaved pairs, returning the number of edges emitted. -/
wram_def emitTreeEdges (nT, tLeft, tRight, out) {
  ec := 0
  for u in 0 .. nT {
    c := mem[tLeft + u]
    if c < nT {
      mem[out + (ec + ec)] := u
      mem[out + (ec + ec + 1)] := c
      ec := ec + 1
    }
    c := mem[tRight + u]
    if c < nT {
      mem[out + (ec + ec)] := u
      mem[out + (ec + ec + 1)] := c
      ec := ec + 1
    }
  }
  return ec
}

def emitTreeEdgesSpec : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (nT, tLeft, tRight) args =>
    ⨆ lAddr : ℕ, ⨆ rAddr : ℕ, ⨆ out : ℕ,
      ⌜args = [nT, lAddr, rAddr, out] ∧
        tLeft.length = nT ∧ tRight.length = nT ∧
        (emitTreeEdgesList nT tLeft tRight nT).length ≤ nT⌝ *
        Assn.list lAddr tLeft *
        Assn.list rAddr tRight *
        Assn.free out (2 * nT)
  post := fun (nT, tLeft, tRight) args v =>
    let E := emitTreeEdgesList nT tLeft tRight nT
    ⨆ lAddr : ℕ, ⨆ rAddr : ℕ, ⨆ out : ℕ,
      ⌜args = [nT, lAddr, rAddr, out] ∧ v = E.length⌝ *
        Assn.list lAddr tLeft *
        Assn.list rAddr tRight *
        Assn.list out (edgeCells E) *
        Assn.free (out + 2 * E.length) (2 * nT - 2 * E.length)

private theorem emitTreeEdgesList_step (nT : ℕ) (tLeft tRight : List ℕ) (u : ℕ) :
    emitTreeEdgesList nT tLeft tRight (u + 1) =
      emitTreeEdgesList nT tLeft tRight u ++ nodeChildEdges nT tLeft tRight u := by
  simp [emitTreeEdgesList, List.range_succ, List.flatMap_append]

private theorem emitTreeEdgesList_mono_len (nT : ℕ) (tLeft tRight : List ℕ) {u v : ℕ} (h : u ≤ v) :
    (emitTreeEdgesList nT tLeft tRight u).length ≤ (emitTreeEdgesList nT tLeft tRight v).length := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [emitTreeEdgesList_step, List.length_append]; wr_omega

private theorem emit_set_pair (E : List (ℕ × ℕ)) (cap a b : ℕ) (hle : 2 * E.length + 2 ≤ cap) :
    ((edgeCells E ++ List.replicate (cap - 2 * E.length) 0).set (E.length + E.length) a).set
        (E.length + E.length + 1) b =
      edgeCells (E ++ [(a, b)]) ++ List.replicate (cap - 2 * (E.length + 1)) 0 := by
  have hlen : (edgeCells E).length = 2 * E.length := by rw [length_edgeCells]; wr_omega
  have hrep : List.replicate (cap - 2 * E.length) 0 =
      0 :: 0 :: List.replicate (cap - 2 * (E.length + 1)) 0 := by
    rw [show cap - 2 * E.length = (cap - 2 * (E.length + 1)) + 1 + 1 by wr_omega,
      List.replicate_succ, List.replicate_succ]
  rw [hrep, show E.length + E.length = (edgeCells E).length by wr_omega,
    List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero,
    List.set_append_right _ _ (by wr_omega), show (edgeCells E).length + 1 - (edgeCells E).length = 1 by wr_omega,
    List.set_cons_succ, List.set_cons_zero,
    show edgeCells (E ++ [(a, b)]) = edgeCells E ++ [a, b] by simp [edgeCells, List.flatMap_append],
    List.append_assoc, List.cons_append, List.singleton_append]

theorem emitTreeEdges_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some emitTreeEdges) :
    Meets w p f (emitTreeEdgesSpec.withCost fun x _ => 80 * x.1 + 30) := by
  sep_enter ⟨nT, tLeft, tRight⟩ with hl hr hE_le
  sep_words
  sep_step -- ec := 0
  sep_apply (show Assn.free out (2 * nT) ≤
      Assn.list out (edgeCells (emitTreeEdgesList nT tLeft tRight 0) ++
        List.replicate (2 * nT - 2 * (emitTreeEdgesList nT tLeft tRight 0).length) 0) * Assn.gc by
    simp [emitTreeEdgesList, edgeCells]; exact Assn.le_mul_gc _)
  sep_for (fun u (c0 : ℕ) =>
    let curE := emitTreeEdgesList nT tLeft tRight u
    ⟨[nT, lAddr, rAddr, out, curE.length, u, c0],
      u ≤ nT,
      70 * (nT - u) + 15,
      [Assn.list lAddr tLeft,
       Assn.list rAddr tRight,
       Assn.list out (edgeCells curE ++ List.replicate (2 * nT - 2 * curE.length) 0)]⟩)
    with c0
  · generalize hcurE : emitTreeEdgesList nT tLeft tRight u = curE
    have hstep_len_le : (curE ++ nodeChildEdges nT tLeft tRight u).length ≤ nT := by
      rw [← hcurE, ← emitTreeEdgesList_step]
      exact le_trans (emitTreeEdgesList_mono_len nT tLeft tRight (by wr_omega : u + 1 ≤ nT)) hE_le
    have hget_l : tLeft[u]'(by wr_omega) = tLeft.getD u nT := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hget_r : tRight[u]'(by wr_omega) = tRight.getD u nT := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hstep_eq : emitTreeEdgesList nT tLeft tRight (u + 1) =
        curE ++ nodeChildEdges nT tLeft tRight u := by
      rw [emitTreeEdgesList_step, hcurE]
    have hlen_buf : (edgeCells curE ++ List.replicate (2 * nT - 2 * curE.length) 0).length = 2 * nT := by
      have : curE.length ≤ nT := by simp at hstep_len_le; wr_omega
      rw [List.length_append, length_edgeCells, List.length_replicate]; wr_omega
    have hout_w : out + 2 * nT ≤ 2 ^ w := hwords_3 (by wr_omega)
    sep_step -- c := mem[tLeft + u]
    rw [hget_l]
    sep_step -- if c < nT
    · have hcur_lt_nT : curE.length + 1 ≤ nT := by
        simp only [List.length_append, nodeChildEdges, show tLeft.getD u nT < nT by wr_omega, ↓reduceIte,
          List.length_singleton] at hstep_len_le
        wr_omega
      sep_step -- seq_assoc / mem[out + (ec + ec)] := u
      sep_step
      have hlen_set0 : ((edgeCells curE ++ List.replicate (2 * nT - 2 * curE.length) 0).set
          (curE.length + curE.length) u).length = 2 * nT := by rw [List.length_set, hlen_buf]
      sep_step -- seq_assoc
      sep_step -- mem[out + (ec + ec + 1)] := c
      sep_step -- ec := ec + 1
      subst ec
      rw [emit_set_pair curE (2 * nT) u (tLeft.getD u nT) (by wr_omega)]
      wr_set curE1 := curE ++ [(u, tLeft.getD u nT)]
      have hlen1 : curE1.length = curE.length + 1 := by simp [curE1]
      have hlen_buf1 : (edgeCells curE1 ++ List.replicate (2 * nT - 2 * (curE.length + 1)) 0).length = 2 * nT := by
        rw [List.length_append, length_edgeCells, List.length_replicate, hlen1]; wr_omega
      sep_step -- c := mem[tRight + u]
      rw [hget_r]
      sep_step -- if c < nT
      · have hcur1_lt : curE1.length + 1 ≤ nT := by
          simp only [List.length_append, nodeChildEdges, show tLeft.getD u nT < nT by wr_omega,
            show tRight.getD u nT < nT by wr_omega, ↓reduceIte, List.length_singleton] at hstep_len_le
          wr_omega
        have heq_f : emitTreeEdgesList nT tLeft tRight (u + 1) = curE1 ++ [(u, tRight.getD u nT)] := by
          rw [hstep_eq]; unfold nodeChildEdges
          rw [if_pos (by wr_omega), if_pos (by wr_omega)]; simp [curE1, List.append_assoc]
        rw [heq_f]; simp only [List.length_append, List.length_singleton, hlen1]
        sep_step
        have hlen_set1 : ((edgeCells curE1 ++ List.replicate (2 * nT - 2 * (curE.length + 1)) 0).set
            (curE.length + 1 + (curE.length + 1)) u).length = 2 * nT := by rw [List.length_set, hlen_buf1]
        sep_step
        sep_step
        rw [show 2 * (curE.length + 1) = 2 * curE1.length by wr_omega,
          show (curE.length + 1) + (curE.length + 1) = curE1.length + curE1.length by wr_omega,
          emit_set_pair curE1 (2 * nT) u (tRight.getD u nT) (by wr_omega)]
        sep_run
        rw [hlen1]
      · have heq_f : emitTreeEdgesList nT tLeft tRight (u + 1) = curE1 := by
          rw [hstep_eq]; unfold nodeChildEdges
          rw [if_pos (by wr_omega), if_neg (by wr_omega)]; simp [curE1]
        rw [heq_f]; dsimp only; rw [hlen1]
        sep_run
    · sep_step -- Stmt.nop
      sep_step -- c := mem[tRight + u]
      rw [hget_r]
      sep_step -- if c < nT
      · have hcur_lt_nT : curE.length + 1 ≤ nT := by
          simp only [List.length_append, nodeChildEdges, show ¬ tLeft.getD u nT < nT by wr_omega,
            show tRight.getD u nT < nT by wr_omega, ↓reduceIte, List.length_nil, List.length_singleton] at hstep_len_le
          wr_omega
        have heq_f : emitTreeEdgesList nT tLeft tRight (u + 1) = curE ++ [(u, tRight.getD u nT)] := by
          rw [hstep_eq]; unfold nodeChildEdges
          rw [if_neg (by wr_omega), if_pos (by wr_omega)]; simp
        rw [heq_f]; simp only [List.length_append, List.length_singleton]
        sep_step
        have hlen_set0 : ((edgeCells curE ++ List.replicate (2 * nT - 2 * curE.length) 0).set
            (curE.length + curE.length) u).length = 2 * nT := by rw [List.length_set, hlen_buf]
        sep_step
        sep_step
        rw [emit_set_pair curE (2 * nT) u (tRight.getD u nT) (by wr_omega)]
        try sep_run
      · have heq_f : emitTreeEdgesList nT tLeft tRight (u + 1) = curE := by
          rw [hstep_eq]; unfold nodeChildEdges
          rw [if_neg (by wr_omega), if_neg (by wr_omega)]; simp
        rw [heq_f]
        sep_run
  · sep_apply (show Assn.list out (edgeCells (emitTreeEdgesList nT tLeft tRight nT) ++
        List.replicate (2 * nT - 2 * (emitTreeEdgesList nT tLeft tRight nT).length) 0) ≤
        Assn.list out (edgeCells (emitTreeEdgesList nT tLeft tRight nT)) *
        Assn.free (out + 2 * (emitTreeEdgesList nT tLeft tRight nT).length)
          (2 * nT - 2 * (emitTreeEdgesList nT tLeft tRight nT).length) * Assn.gc by
      rw [Assn.list_append, show (edgeCells (emitTreeEdgesList nT tLeft tRight nT)).length =
        2 * (emitTreeEdgesList nT tLeft tRight nT).length by rw [length_edgeCells]; wr_omega]
      exact Assn.le_mul_gc _)
    sep_run

/-! ## Word-RAM `orderBinaryTree` -/

/-- Compute a parent-before-child ordering `tOrder` of `0 .. nT - 1` for a binary tree `(tLeft, tRight)`.
Uses `11 * nT + 4` free words starting at `hOrd`, placing `tOrder` at `hOrd + 9 * nT + 1`. -/
wram_def orderBinaryTree (emitP adjP bfsP pairsP : ℕ) (nT, tLeft, tRight, hOrd) {
  ec := emitP(nT, tLeft, tRight, hOrd)
  o1 := hOrd + nT + nT
  u := adjP(hOrd, nT, ec, o1)
  b1 := o1 + nT + 1
  dep := o1 + nT + nT
  u := bfsP(o1, b1, nT, 0, dep)
  pairs := dep + nT + nT
  u := pairsP(dep, nT, pairs)
  o2 := pairs + nT + nT
  u := adjP(pairs, nT, nT, o2)
  return 0
}

def orderBinaryTreeSpec : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (nT, tLeft, tRight) args =>
    let E := emitTreeEdgesList nT tLeft tRight nT
    ⨆ lAddr : ℕ, ⨆ rAddr : ℕ, ⨆ hOrd : ℕ,
      ⌜args = [nT, lAddr, rAddr, hOrd] ∧
        0 < nT ∧ tLeft.length = nT ∧ tRight.length = nT ∧
        E.length = nT - 1 ∧
        (∀ e ∈ E, e.1 < nT ∧ e.2 < nT) ∧
        (∀ tDepth, BfsDist nT (adjOf E) 0 tDepth → ∀ u < nT, tDepth.getD u 0 < nT)⌝ *
        Assn.list lAddr tLeft *
        Assn.list rAddr tRight *
        Assn.free hOrd (11 * nT + 4)
  post := fun (nT, tLeft, tRight) args v =>
    let E := emitTreeEdgesList nT tLeft tRight nT
    ⨆ lAddr : ℕ, ⨆ rAddr : ℕ, ⨆ hOrd : ℕ, ⨆ tDepth : List ℕ, ⨆ tOrder : List ℕ,
      ⌜args = [nT, lAddr, rAddr, hOrd] ∧ v = 0 ∧
        BfsDist nT (adjOf E) 0 tDepth ∧
        tOrder = targets nT (adjOf (depthPairs nT tDepth))⌝ *
        Assn.list lAddr tLeft *
        Assn.list rAddr tRight *
        Assn.block hOrd (9 * nT + 1) *
        Assn.list (hOrd + 9 * nT + 1) tOrder *
        Assn.block (hOrd + 10 * nT + 1) (nT + 3)

private theorem pack_ord_edges (h nT : ℕ) (hn : 0 < nT) (E : List (ℕ × ℕ)) (hEl : E.length = nT - 1) :
    Assn.list h (edgeCells E) * Assn.free (h + 2 * E.length) (2 * nT - 2 * E.length) ≤
      Assn.block h (2 * nT) * Assn.gc := by
  have h1 : Assn.list h (edgeCells E) ≤ Assn.block h (2 * E.length) :=
    Assn.list_le_block (by rw [length_edgeCells]; wr_omega)
  have h2 : Assn.free (h + 2 * E.length) (2 * nT - 2 * E.length) ≤
      Assn.block (h + 2 * E.length) (2 * nT - 2 * E.length) := by
    simpa [Assn.free] using Assn.list_le_block (a := h + 2 * E.length)
      (l := List.replicate (2 * nT - 2 * E.length) 0) (by simp)
  calc Assn.list h (edgeCells E) * Assn.free (h + 2 * E.length) (2 * nT - 2 * E.length)
      ≤ Assn.block h (2 * E.length) * Assn.block (h + 2 * E.length) (2 * nT - 2 * E.length) :=
        Assn.mul_le_mul_of_le h1 h2
    _ = Assn.block h (2 * E.length + (2 * nT - 2 * E.length)) := (Assn.block_add ..).symm
    _ = Assn.block h (2 * nT) := by rw [show 2 * E.length + (2 * nT - 2 * E.length) = 2 * nT by wr_omega]
    _ ≤ Assn.block h (2 * nT) * Assn.gc := Assn.le_mul_gc _

private theorem pack_ord_adj1_bfs (h nT : ℕ) (hn : 0 < nT) (G1 : ℕ → List ℕ) (hG1 : start G1 nT = nT - 1)
    (tDepth : List ℕ) (hD : tDepth.length = nT) :
    Assn.block h (2 * nT) * Assn.adj (h + 2 * nT) (h + 3 * nT + 1) nT G1 *
      Assn.list (h + 4 * nT) tDepth * Assn.block (h + 5 * nT) nT ≤
      Assn.block h (6 * nT) * Assn.gc := by
  have hadj : Assn.adj (h + 2 * nT) (h + 3 * nT + 1) nT G1 ≤ Assn.block (h + 2 * nT) (2 * nT) := by
    unfold Assn.adj
    rw [show h + 3 * nT + 1 = h + 2 * nT + (nT + 1) by wr_omega]
    calc Assn.list (h + 2 * nT) (offsets nT G1) * Assn.list (h + 2 * nT + (nT + 1)) (targets nT G1)
        ≤ Assn.block (h + 2 * nT) (nT + 1) * Assn.block (h + 2 * nT + (nT + 1)) (nT - 1) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block (length_offsets nT G1))
            (Assn.list_le_block (by rw [length_targets, hG1]))
      _ = Assn.block (h + 2 * nT) (nT + 1 + (nT - 1)) := (Assn.block_add ..).symm
      _ = Assn.block (h + 2 * nT) (2 * nT) := by rw [show nT + 1 + (nT - 1) = 2 * nT by wr_omega]
  calc Assn.block h (2 * nT) * Assn.adj (h + 2 * nT) (h + 3 * nT + 1) nT G1 *
        Assn.list (h + 4 * nT) tDepth * Assn.block (h + 5 * nT) nT
      ≤ Assn.block h (2 * nT) * Assn.block (h + 2 * nT) (2 * nT) *
        Assn.block (h + 4 * nT) nT * Assn.block (h + 5 * nT) nT :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hadj)
          (Assn.list_le_block hD)) le_rfl
    _ = Assn.block h (4 * nT) * Assn.block (h + 4 * nT) nT * Assn.block (h + 5 * nT) nT := by
        rw [← Assn.block_add, show 2 * nT + 2 * nT = 4 * nT by wr_omega]
    _ = Assn.block h (5 * nT) * Assn.block (h + 5 * nT) nT := by
        rw [← Assn.block_add, show 4 * nT + nT = 5 * nT by wr_omega]
    _ = Assn.block h (6 * nT) := by
        rw [← Assn.block_add, show 5 * nT + nT = 6 * nT by wr_omega]
    _ ≤ Assn.block h (6 * nT) * Assn.gc := Assn.le_mul_gc _

private theorem pack_ord_final (h nT : ℕ) (lPairs : List ℕ) (hlp : lPairs.length = 2 * nT)
    (G2 : ℕ → List ℕ) :
    Assn.block h (6 * nT) * Assn.list (h + 6 * nT) lPairs *
      Assn.adj (h + 8 * nT) (h + 9 * nT + 1) nT G2 * Assn.free (h + 10 * nT + 1) (nT + 3) ≤
      Assn.block h (9 * nT + 1) * Assn.list (h + 9 * nT + 1) (targets nT G2) *
      Assn.block (h + 10 * nT + 1) (nT + 3) * Assn.gc := by
  unfold Assn.adj
  have h1 : Assn.block h (6 * nT) * Assn.list (h + 6 * nT) lPairs *
      Assn.list (h + 8 * nT) (offsets nT G2) ≤ Assn.block h (9 * nT + 1) := by
    calc Assn.block h (6 * nT) * Assn.list (h + 6 * nT) lPairs * Assn.list (h + 8 * nT) (offsets nT G2)
        ≤ Assn.block h (6 * nT) * Assn.block (h + 6 * nT) (2 * nT) * Assn.block (h + 8 * nT) (nT + 1) :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block hlp))
            (Assn.list_le_block (length_offsets nT G2))
      _ = Assn.block h (8 * nT) * Assn.block (h + 8 * nT) (nT + 1) := by
          rw [← Assn.block_add, show 6 * nT + 2 * nT = 8 * nT by wr_omega]
      _ = Assn.block h (9 * nT + 1) := by
          rw [← Assn.block_add, show 8 * nT + (nT + 1) = 9 * nT + 1 by wr_omega]
  have h2 : Assn.free (h + 10 * nT + 1) (nT + 3) ≤ Assn.block (h + 10 * nT + 1) (nT + 3) := by
    simpa [Assn.free] using Assn.list_le_block (a := h + 10 * nT + 1)
      (l := List.replicate (nT + 3) 0) (by simp)
  have hassoc : Assn.block h (6 * nT) * Assn.list (h + 6 * nT) lPairs *
      (Assn.list (h + 8 * nT) (offsets nT G2) * Assn.list (h + 9 * nT + 1) (targets nT G2)) *
      Assn.free (h + 10 * nT + 1) (nT + 3) =
      (Assn.block h (6 * nT) * Assn.list (h + 6 * nT) lPairs * Assn.list (h + 8 * nT) (offsets nT G2)) *
      Assn.list (h + 9 * nT + 1) (targets nT G2) * Assn.free (h + 10 * nT + 1) (nT + 3) := by
    simp only [_root_.mul_assoc]
  rw [hassoc]
  exact le_trans (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 le_rfl) h2) (Assn.le_mul_gc _)

theorem orderBinaryTree_meets {w : ℕ} {p : Program} {f emitP adjP bfsP pairsP : ℕ}
    (hw : 4 < 2 ^ w)
    (hp : p.procs[f]? = some (orderBinaryTree emitP adjP bfsP pairsP))
    (hemit : Meets w p emitP (emitTreeEdgesSpec.withCost fun x _ => 80 * x.1 + 30))
    (hadj : Meets w p adjP ((adjBuildSpec w).withCost fun x _ => adjBuildCost x.1 x.2.1.length))
    (hbfs : Meets w p bfsP ((bfsSpec w).withCost fun x _ => bfsCost x.1 (start x.2.1 x.1)))
    (hpairs : Meets w p pairsP (makeDepthPairsSpec.withCost fun xs _ => 50 * xs.length + 20)) :
    Meets w p f (orderBinaryTreeSpec.withCost fun x _ => 800 * x.1 + 400) := by
  have hadjF := adjBuild_meets_free hadj
  have hbfsF := bfs_meets_free hbfs
  sep_enter ⟨nT, tLeft, tRight⟩ with hnT hl hr hE_len hE_lt hbfs_lt
  sep_words
  wr_set E := emitTreeEdgesList nT tLeft tRight nT
  have hE_le : (emitTreeEdgesList nT tLeft tRight nT).length ≤ nT := by change E.length ≤ nT; wr_omega
  -- Split `free hOrd (11 * nT + 4)` incrementally
  sep_apply (show Assn.free hOrd (11 * nT + 4) ≤
      Assn.free hOrd (2 * nT) * Assn.free (hOrd + 2 * nT) (9 * nT + 4) * Assn.gc by
    rw [show 11 * nT + 4 = 2 * nT + (9 * nT + 4) by wr_omega, Assn.free_add']
    exact Assn.le_mul_gc _)
  sep_step from (nT, tLeft, tRight) -- emitP
  sep_step -- o1 := hOrd + nT + nT
  sep_apply (show Assn.free (hOrd + 2 * nT) (9 * nT + 4) ≤
      Assn.free (hOrd + 2 * nT) (nT + 1 + E.length) *
      Assn.free (hOrd + 4 * nT) (7 * nT + 4) * Assn.gc by
    rw [show 9 * nT + 4 = (nT + 1 + E.length) + (7 * nT + 4) by wr_omega, Assn.free_add',
      show hOrd + 2 * nT + (nT + 1 + E.length) = hOrd + 4 * nT by wr_omega]
    exact Assn.le_mul_gc _)
  have hE_fst : ∀ e ∈ E, e.1 < nT := fun e he => (hE_lt e he).1
  sep_step from (nT, E) -- adjP #1
  sep_apply pack_ord_edges hOrd nT hnT E hE_len
  sep_step -- b1 := o1 + nT + 1
  sep_step -- dep := o1 + nT + nT
  sep_apply (show Assn.free (hOrd + 4 * nT) (7 * nT + 4) ≤
      Assn.free (hOrd + 4 * nT) (nT + nT) *
      Assn.free (hOrd + 6 * nT) (5 * nT + 4) * Assn.gc by
    rw [show 7 * nT + 4 = (nT + nT) + (5 * nT + 4) by wr_omega, Assn.free_add',
      show hOrd + 4 * nT + (nT + nT) = hOrd + 6 * nT by wr_omega]
    exact Assn.le_mul_gc _)
  have hadj1_start : start (adjOf E) nT = nT - 1 := by
    rw [start_adjOf_eq hE_fst, hE_len]
  have hadj1_lt : ∀ u < nT, ∀ v ∈ adjOf E u, v < nT := by
    intro u _ v hv
    simp only [adjOf, List.mem_map, List.mem_filter, decide_eq_true_eq] at hv
    obtain ⟨e, ⟨hm, _⟩, rfl⟩ := hv
    exact (hE_lt e hm).2
  sep_step from (nT, adjOf E, 0) -- bfsP
  have hB_bfs : BfsDist nT (adjOf E) 0 depthList := by assumption
  have hBlen : depthList.length = nT := hB_bfs.1
  sep_step -- pairs := dep + nT + nT
  sep_apply (show Assn.free (hOrd + 6 * nT) (5 * nT + 4) ≤
      Assn.free (hOrd + 6 * nT) (2 * nT) *
      Assn.free (hOrd + 8 * nT) (nT + 1 + nT) *
      Assn.free (hOrd + 10 * nT + 1) (nT + 3) * Assn.gc by
    rw [show 5 * nT + 4 = 2 * nT + ((nT + 1 + nT) + (nT + 3)) by wr_omega,
      Assn.free_add' (hOrd + 6 * nT) (2 * nT) ((nT + 1 + nT) + (nT + 3)),
      show hOrd + 6 * nT + 2 * nT = hOrd + 8 * nT by wr_omega,
      Assn.free_add' (hOrd + 8 * nT) (nT + 1 + nT) (nT + 3),
      show hOrd + 8 * nT + (nT + 1 + nT) = hOrd + 10 * nT + 1 by wr_omega, ← _root_.mul_assoc]
    exact Assn.le_mul_gc _)
  sep_step -- pairsP
  sep_apply pack_ord_adj1_bfs hOrd nT hnT (adjOf E) hadj1_start depthList hBlen
  sep_step -- o2 := pairs + nT + nT
  have hdp_len : (depthPairs nT depthList).length = nT := length_depthPairs nT depthList
  have hdp_lt : ∀ e ∈ depthPairs nT depthList, e.1 < nT := by
    intro e he
    simp only [depthPairs, List.mem_map, List.mem_range] at he
    obtain ⟨i, hi, rfl⟩ := he
    exact hbfs_lt depthList hB_bfs i hi
  sep_step from (nT, depthPairs nT depthList) -- adjP #2
  · sep_apply pack_ord_final hOrd nT (edgeCells (depthPairs nT depthList))
      (by rw [length_edgeCells, hdp_len]; wr_omega) (adjOf (depthPairs nT depthList))
    sep_run
  · rw [hBlen]

/-! ## Master Word-RAM `buildTree` driver -/

/-- Exact number of heap words used by `buildTree` for width `k`, `n` vertices, `m` edges, `kBags` bags. -/
def buildTreeMem (k n m kBags : ℕ) : ℕ :=
  43 * kBags + 18 * n + 15 * m + 2 * k + 10

/-- Explicit linear-time cost bound for `buildTree`. -/
def buildTreeCost (k : ℕ) (L : LabelledGraph) (D : TreeDecomp) : ℕ :=
  (400 * k + 5000) * bagQueryInputSize L D

/-- Stage 1A of `buildTree`: runs `rootTree`, `fillConst` (for `tLeft` and `tRight`), and
`colorAllBags`, returning `nxt`. -/
wram_def buildTreeStage1A (rootP fillP colorP : ℕ)
    (k, lv, baseVert, n, m, vlAddr, kBags, teAddr, boAddr, beAddr, hp) {
  maxNodes := 2 * kBags + n + m
  tlAddr := hp + n + m
  lAddr := tlAddr + maxNodes
  rAddr := lAddr + maxNodes
  hTmp := rAddr + maxNodes + 11 * maxNodes + 4
  u := rootP(teAddr, kBags, hTmp)
  ordAddr := hTmp + 13 * kBags + 1
  visAddr := hTmp + 15 * kBags + 4
  birAddr := visAddr + n
  colAddr := visAddr + 2 * n
  uAddr := visAddr + 3 * n
  bsAddr := uAddr + (k + 1)
  u := fillP(lAddr, maxNodes, maxNodes)
  u := fillP(rAddr, maxNodes, maxNodes)
  nxt := colorP(lv, baseVert, k + 1, kBags, ordAddr, boAddr, beAddr, vlAddr,
    visAddr, birAddr, colAddr, uAddr, bsAddr, tlAddr, lAddr, hp)
  return nxt
}

/-- Stage 1B of `buildTree`: runs `attachEdges` and `buildCombs`, returning `nT`. -/
wram_def buildTreeStage1B (attachP combP : ℕ)
    (kPlus1, le, baseEdge, glueCode, n, m, eAddr, elAddr, kBags, hp, nxt) {
  maxNodes := 2 * kBags + n + m
  enAddr := hp + n
  tlAddr := hp + n + m
  lAddr := tlAddr + maxNodes
  rAddr := lAddr + maxNodes
  hTmp := rAddr + maxNodes + 11 * maxNodes + 4
  depAddr := hTmp + 7 * kBags
  parAddr := hTmp + 9 * kBags
  birAddr := hTmp + 15 * kBags + 4 + n
  colAddr := birAddr + n
  nxt := attachP(kPlus1, le, baseEdge, m, eAddr, elAddr, birAddr, depAddr, colAddr,
    tlAddr, lAddr, enAddr, nxt)
  nT := combP(glueCode, kBags, maxNodes, parAddr, tlAddr, lAddr, rAddr, nxt)
  return nT
}

/-- Stage 1 of `buildTree`: calls `buildTreeStage1A` then `buildTreeStage1B`, returning `nT`. -/
wram_def buildTreeStage1 (stage1AP stage1BP : ℕ)
    (k, lv, le, glueCode, n, m, eAddr, vlAddr, elAddr, kBags, teAddr, boAddr, beAddr, hp) {
  baseVert := glueCode + 1
  kPlus1 := k + 1
  baseEdge := baseVert + kPlus1 * lv
  nxt := stage1AP(k, lv, baseVert, n, m, vlAddr, kBags, teAddr, boAddr, beAddr, hp)
  nT := stage1BP(kPlus1, le, baseEdge, glueCode, n, m, eAddr, elAddr, kBags, hp, nxt)
  return nT
}

def buildTreeStage1ACost (k : ℕ) (L : LabelledGraph) (D : TreeDecomp) : ℕ :=
  (400 * k + 1800) * bagQueryInputSize L D

def buildTreeStage1BCost (L : LabelledGraph) (D : TreeDecomp) : ℕ :=
  500 * bagQueryInputSize L D

def buildTreeStage1Cost (k : ℕ) (L : LabelledGraph) (D : TreeDecomp) : ℕ :=
  (400 * k + 2500) * bagQueryInputSize L D

/-- Bundled intermediate heap ownership between `buildTreeStage1A` and `buildTreeStage1B`. -/
def buildTreeStage1AOutAssn (k : ℕ) (L : LabelledGraph) (D : TreeDecomp) (hp : ℕ)
    (depthList parList ordList : List ℕ) (stC : ColorState) : Assn :=
  let maxNodes := 2 * D.k + L.graph.n + L.graph.m
  let hOrd := hp + L.graph.n + L.graph.m + 3 * maxNodes
  let hTmp := hOrd + 11 * maxNodes + 4
  Assn.list hp stC.vertNode *
  Assn.free (hp + L.graph.n) L.graph.m *
  Assn.list (hp + L.graph.n + L.graph.m) stC.tLabel *
  Assn.list (hp + L.graph.n + L.graph.m + maxNodes) stC.tLeft *
  Assn.list (hp + L.graph.n + L.graph.m + 2 * maxNodes) (List.replicate maxNodes maxNodes) *
  Assn.free hOrd (11 * maxNodes + 4) *
  Assn.block hTmp (7 * D.k) *
  Assn.list (hTmp + 7 * D.k) depthList *
  Assn.block (hTmp + 8 * D.k) D.k *
  Assn.list (hTmp + 9 * D.k) parList *
  Assn.block (hTmp + 10 * D.k) (3 * D.k + 1) *
  Assn.list (hTmp + 13 * D.k + 1) ordList *
  Assn.block (hTmp + 14 * D.k + 1) (D.k + 3) *
  Assn.list (hTmp + 15 * D.k + 4) stC.visited *
  Assn.list (hTmp + 15 * D.k + 4 + L.graph.n) stC.birth *
  Assn.list (hTmp + 15 * D.k + 4 + 2 * L.graph.n) stC.col *
  Assn.block (hTmp + 15 * D.k + 4 + 3 * L.graph.n) (k + 1) *
  Assn.block (hTmp + 15 * D.k + 4 + 3 * L.graph.n + (k + 1)) (k + 1)

/-- Bundled output heap ownership for `buildTreeStage1`. -/
def buildTreeStage1OutAssn (k : ℕ) (L : LabelledGraph) (D : TreeDecomp) (hp : ℕ)
    (vertNode edgeNode tLabel tLeft tRight : List ℕ) : Assn :=
  let maxNodes := 2 * D.k + L.graph.n + L.graph.m
  Assn.list hp vertNode *
  Assn.list (hp + L.graph.n) edgeNode *
  Assn.list (hp + L.graph.n + L.graph.m) tLabel *
  Assn.list (hp + L.graph.n + L.graph.m + maxNodes) tLeft *
  Assn.list (hp + L.graph.n + L.graph.m + 2 * maxNodes) tRight *
  Assn.free (hp + L.graph.n + L.graph.m + 3 * maxNodes) (11 * maxNodes + 4) *
  Assn.block (hp + L.graph.n + L.graph.m + 3 * maxNodes + 11 * maxNodes + 4) (15 * D.k + 4) *
  Assn.block (hp + L.graph.n + L.graph.m + 3 * maxNodes + 11 * maxNodes + 4 + (15 * D.k + 4))
    (3 * L.graph.n + 2 * (k + 1))

/-- Bundled output heap ownership for `buildTree`. -/
def buildTreeOutAssn (k : ℕ) (L : LabelledGraph) (D : TreeDecomp) (hp nT : ℕ)
    (vertNode edgeNode tLabel tLeft tRight tOrder : List ℕ) : Assn :=
  let maxNodes := 2 * D.k + L.graph.n + L.graph.m
  Assn.list hp vertNode *
  Assn.list (hp + L.graph.n) edgeNode *
  Assn.list (hp + L.graph.n + L.graph.m) tLabel *
  Assn.block (hp + L.graph.n + L.graph.m + nT) (maxNodes - nT) *
  Assn.list (hp + L.graph.n + L.graph.m + maxNodes) tLeft *
  Assn.block (hp + L.graph.n + L.graph.m + maxNodes + nT) (maxNodes - nT) *
  Assn.list (hp + L.graph.n + L.graph.m + 2 * maxNodes) tRight *
  Assn.block (hp + L.graph.n + L.graph.m + 2 * maxNodes + nT) (maxNodes - nT) *
  Assn.block (hp + L.graph.n + L.graph.m + 3 * maxNodes) (9 * nT + 1) *
  Assn.list (hp + L.graph.n + L.graph.m + 3 * maxNodes + 9 * nT + 1) tOrder *
  Assn.block (hp + L.graph.n + L.graph.m + 3 * maxNodes + 10 * nT + 1)
    (buildTreeMem k L.graph.n L.graph.m D.k - (L.graph.n + L.graph.m + 3 * maxNodes + 10 * nT + 1))

/-- Collapse `buildTreeOutAssn` back into a single `Assn.block hp (buildTreeMem ...)`. -/
theorem buildTreeOutAssn_le_block {k : ℕ} {L : LabelledGraph} {D : TreeDecomp} {hp nT : ℕ}
    {vertNode edgeNode tLabel tLeft tRight tOrder : List ℕ}
    (hnT : nT < 2 * D.k + L.graph.n + L.graph.m)
    (hvn : vertNode.length = L.graph.n) (hen : edgeNode.length = L.graph.m)
    (htl : tLabel.length = nT) (hl : tLeft.length = nT) (hr : tRight.length = nT)
    (ho : tOrder.length = nT) :
    buildTreeOutAssn k L D hp nT vertNode edgeNode tLabel tLeft tRight tOrder ≤
      Assn.block hp (buildTreeMem k L.graph.n L.graph.m D.k) * Assn.gc := by
  unfold buildTreeOutAssn
  wr_set maxNodes := 2 * D.k + L.graph.n + L.graph.m
  have h1 : Assn.list hp vertNode * Assn.list (hp + L.graph.n) edgeNode ≤
      Assn.block hp (L.graph.n + L.graph.m) := by
    calc Assn.list hp vertNode * Assn.list (hp + L.graph.n) edgeNode
        ≤ Assn.block hp L.graph.n * Assn.block (hp + L.graph.n) L.graph.m :=
          Assn.mul_le_mul_of_le (Assn.list_le_block hvn) (Assn.list_le_block hen)
      _ = Assn.block hp (L.graph.n + L.graph.m) := (Assn.block_add ..).symm
  have h2 : Assn.list (hp + L.graph.n + L.graph.m) tLabel *
      Assn.block (hp + L.graph.n + L.graph.m + nT) (maxNodes - nT) ≤
      Assn.block (hp + L.graph.n + L.graph.m) maxNodes := by
    calc Assn.list (hp + L.graph.n + L.graph.m) tLabel *
          Assn.block (hp + L.graph.n + L.graph.m + nT) (maxNodes - nT)
        ≤ Assn.block (hp + L.graph.n + L.graph.m) nT *
          Assn.block (hp + L.graph.n + L.graph.m + nT) (maxNodes - nT) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block htl) le_rfl
      _ = Assn.block (hp + L.graph.n + L.graph.m) maxNodes := by
          rw [← Assn.block_add, show nT + (maxNodes - nT) = maxNodes by wr_omega]
  have h3 : Assn.list (hp + L.graph.n + L.graph.m + maxNodes) tLeft *
      Assn.block (hp + L.graph.n + L.graph.m + maxNodes + nT) (maxNodes - nT) ≤
      Assn.block (hp + L.graph.n + L.graph.m + maxNodes) maxNodes := by
    calc _ ≤ Assn.block (hp + L.graph.n + L.graph.m + maxNodes) nT *
          Assn.block (hp + L.graph.n + L.graph.m + maxNodes + nT) (maxNodes - nT) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block hl) le_rfl
      _ = Assn.block (hp + L.graph.n + L.graph.m + maxNodes) maxNodes := by
          rw [← Assn.block_add, show nT + (maxNodes - nT) = maxNodes by wr_omega]
  have h4 : Assn.list (hp + L.graph.n + L.graph.m + 2 * maxNodes) tRight *
      Assn.block (hp + L.graph.n + L.graph.m + 2 * maxNodes + nT) (maxNodes - nT) ≤
      Assn.block (hp + L.graph.n + L.graph.m + 2 * maxNodes) maxNodes := by
    calc _ ≤ Assn.block (hp + L.graph.n + L.graph.m + 2 * maxNodes) nT *
          Assn.block (hp + L.graph.n + L.graph.m + 2 * maxNodes + nT) (maxNodes - nT) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block hr) le_rfl
      _ = Assn.block (hp + L.graph.n + L.graph.m + 2 * maxNodes) maxNodes := by
          rw [← Assn.block_add, show nT + (maxNodes - nT) = maxNodes by wr_omega]
  have h5 : Assn.block (hp + L.graph.n + L.graph.m + 3 * maxNodes) (9 * nT + 1) *
      Assn.list (hp + L.graph.n + L.graph.m + 3 * maxNodes + 9 * nT + 1) tOrder *
      Assn.block (hp + L.graph.n + L.graph.m + 3 * maxNodes + 10 * nT + 1)
        (buildTreeMem k L.graph.n L.graph.m D.k - (L.graph.n + L.graph.m + 3 * maxNodes + 10 * nT + 1)) ≤
      Assn.block (hp + L.graph.n + L.graph.m + 3 * maxNodes)
        (buildTreeMem k L.graph.n L.graph.m D.k - (L.graph.n + L.graph.m + 3 * maxNodes)) := by
    have hmem_gt : L.graph.n + L.graph.m + 3 * maxNodes + 10 * nT + 1 ≤
        buildTreeMem k L.graph.n L.graph.m D.k := by unfold buildTreeMem; wr_omega
    calc _ ≤ Assn.block (hp + L.graph.n + L.graph.m + 3 * maxNodes) (9 * nT + 1) *
          Assn.block (hp + L.graph.n + L.graph.m + 3 * maxNodes + (9 * nT + 1)) nT *
          Assn.block (hp + L.graph.n + L.graph.m + 3 * maxNodes + (10 * nT + 1))
            (buildTreeMem k L.graph.n L.graph.m D.k - (L.graph.n + L.graph.m + 3 * maxNodes + 10 * nT + 1)) := by
          rw [show hp + L.graph.n + L.graph.m + 3 * maxNodes + (9 * nT + 1) =
              hp + L.graph.n + L.graph.m + 3 * maxNodes + 9 * nT + 1 by wr_omega,
            show hp + L.graph.n + L.graph.m + 3 * maxNodes + (10 * nT + 1) =
              hp + L.graph.n + L.graph.m + 3 * maxNodes + 10 * nT + 1 by wr_omega]
          exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block ho)) le_rfl
      _ = Assn.block (hp + L.graph.n + L.graph.m + 3 * maxNodes) (10 * nT + 1) *
          Assn.block (hp + L.graph.n + L.graph.m + 3 * maxNodes + (10 * nT + 1))
            (buildTreeMem k L.graph.n L.graph.m D.k - (L.graph.n + L.graph.m + 3 * maxNodes + 10 * nT + 1)) := by
          rw [← Assn.block_add, show 9 * nT + 1 + nT = 10 * nT + 1 by wr_omega]
      _ = Assn.block (hp + L.graph.n + L.graph.m + 3 * maxNodes)
            (buildTreeMem k L.graph.n L.graph.m D.k - (L.graph.n + L.graph.m + 3 * maxNodes)) := by
          rw [← Assn.block_add, show 10 * nT + 1 +
            (buildTreeMem k L.graph.n L.graph.m D.k - (L.graph.n + L.graph.m + 3 * maxNodes + 10 * nT + 1)) =
            buildTreeMem k L.graph.n L.graph.m D.k - (L.graph.n + L.graph.m + 3 * maxNodes) by wr_omega]
  have hassoc :
      Assn.list hp vertNode * Assn.list (hp + L.graph.n) edgeNode *
      Assn.list (hp + L.graph.n + L.graph.m) tLabel *
      Assn.block (hp + L.graph.n + L.graph.m + nT) (maxNodes - nT) *
      Assn.list (hp + L.graph.n + L.graph.m + maxNodes) tLeft *
      Assn.block (hp + L.graph.n + L.graph.m + maxNodes + nT) (maxNodes - nT) *
      Assn.list (hp + L.graph.n + L.graph.m + 2 * maxNodes) tRight *
      Assn.block (hp + L.graph.n + L.graph.m + 2 * maxNodes + nT) (maxNodes - nT) *
      Assn.block (hp + L.graph.n + L.graph.m + 3 * maxNodes) (9 * nT + 1) *
      Assn.list (hp + L.graph.n + L.graph.m + 3 * maxNodes + 9 * nT + 1) tOrder *
      Assn.block (hp + L.graph.n + L.graph.m + 3 * maxNodes + 10 * nT + 1)
        (buildTreeMem k L.graph.n L.graph.m D.k - (L.graph.n + L.graph.m + 3 * maxNodes + 10 * nT + 1)) =
      (Assn.list hp vertNode * Assn.list (hp + L.graph.n) edgeNode) *
      (Assn.list (hp + L.graph.n + L.graph.m) tLabel * Assn.block (hp + L.graph.n + L.graph.m + nT) (maxNodes - nT)) *
      (Assn.list (hp + L.graph.n + L.graph.m + maxNodes) tLeft * Assn.block (hp + L.graph.n + L.graph.m + maxNodes + nT) (maxNodes - nT)) *
      (Assn.list (hp + L.graph.n + L.graph.m + 2 * maxNodes) tRight * Assn.block (hp + L.graph.n + L.graph.m + 2 * maxNodes + nT) (maxNodes - nT)) *
      (Assn.block (hp + L.graph.n + L.graph.m + 3 * maxNodes) (9 * nT + 1) *
       Assn.list (hp + L.graph.n + L.graph.m + 3 * maxNodes + 9 * nT + 1) tOrder *
       Assn.block (hp + L.graph.n + L.graph.m + 3 * maxNodes + 10 * nT + 1)
         (buildTreeMem k L.graph.n L.graph.m D.k - (L.graph.n + L.graph.m + 3 * maxNodes + 10 * nT + 1))) := by
    simp only [_root_.mul_assoc]
  rw [hassoc]
  have hmem_gt2 : L.graph.n + L.graph.m + 3 * maxNodes ≤ buildTreeMem k L.graph.n L.graph.m D.k := by
    unfold buildTreeMem; wr_omega
  calc _ ≤ Assn.block hp (L.graph.n + L.graph.m) *
        Assn.block (hp + L.graph.n + L.graph.m) maxNodes *
        Assn.block (hp + L.graph.n + L.graph.m + maxNodes) maxNodes *
        Assn.block (hp + L.graph.n + L.graph.m + 2 * maxNodes) maxNodes *
        Assn.block (hp + L.graph.n + L.graph.m + 3 * maxNodes)
          (buildTreeMem k L.graph.n L.graph.m D.k - (L.graph.n + L.graph.m + 3 * maxNodes)) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le h1 h2) h3) h4) h5
    _ = Assn.block hp (L.graph.n + L.graph.m + maxNodes) *
        Assn.block (hp + L.graph.n + L.graph.m + maxNodes) maxNodes *
        Assn.block (hp + L.graph.n + L.graph.m + 2 * maxNodes) maxNodes *
        Assn.block (hp + L.graph.n + L.graph.m + 3 * maxNodes)
          (buildTreeMem k L.graph.n L.graph.m D.k - (L.graph.n + L.graph.m + 3 * maxNodes)) := by
        rw [show hp + L.graph.n + L.graph.m = hp + (L.graph.n + L.graph.m) by wr_omega, ← Assn.block_add]
    _ = Assn.block hp (L.graph.n + L.graph.m + 2 * maxNodes) *
        Assn.block (hp + L.graph.n + L.graph.m + 2 * maxNodes) maxNodes *
        Assn.block (hp + L.graph.n + L.graph.m + 3 * maxNodes)
          (buildTreeMem k L.graph.n L.graph.m D.k - (L.graph.n + L.graph.m + 3 * maxNodes)) := by
        rw [show hp + L.graph.n + L.graph.m + maxNodes = hp + (L.graph.n + L.graph.m + maxNodes) by wr_omega,
          ← Assn.block_add, show L.graph.n + L.graph.m + maxNodes + maxNodes =
            L.graph.n + L.graph.m + 2 * maxNodes by wr_omega]
    _ = Assn.block hp (L.graph.n + L.graph.m + 3 * maxNodes) *
        Assn.block (hp + L.graph.n + L.graph.m + 3 * maxNodes)
          (buildTreeMem k L.graph.n L.graph.m D.k - (L.graph.n + L.graph.m + 3 * maxNodes)) := by
        rw [show hp + L.graph.n + L.graph.m + 2 * maxNodes = hp + (L.graph.n + L.graph.m + 2 * maxNodes) by wr_omega,
          ← Assn.block_add, show L.graph.n + L.graph.m + 2 * maxNodes + maxNodes =
            L.graph.n + L.graph.m + 3 * maxNodes by wr_omega]
    _ = Assn.block hp (buildTreeMem k L.graph.n L.graph.m D.k) := by
        rw [show hp + L.graph.n + L.graph.m + 3 * maxNodes = hp + (L.graph.n + L.graph.m + 3 * maxNodes) by wr_omega,
          ← Assn.block_add, show L.graph.n + L.graph.m + 3 * maxNodes +
            (buildTreeMem k L.graph.n L.graph.m D.k - (L.graph.n + L.graph.m + 3 * maxNodes)) =
            buildTreeMem k L.graph.n L.graph.m D.k by wr_omega]
    _ ≤ _ * Assn.gc := Assn.le_mul_gc _

def buildTreeStage1Spec (w lv le k : ℕ) : Spec (LabelledGraph × TreeDecomp) where
  pre := fun (L, D) args =>
    ⨆ eAddr : ℕ, ⨆ vlAddr : ℕ, ⨆ elAddr : ℕ, ⨆ teAddr : ℕ,
    ⨆ boAddr : ℕ, ⨆ beAddr : ℕ, ⨆ hp : ℕ,
      ⌜args = [k, lv, le, 3 ^ (k + 1), L.graph.n, L.graph.m, eAddr, vlAddr, elAddr, D.k, teAddr, boAddr, beAddr, hp] ∧
        L.IsValid lv le ∧ D.IsTreeDecomposition L.graph ∧ WidthAtMost D k ∧
        treeAlphabetSize k lv le < 2 ^ w⌝ *
        bagQueryInputAssn eAddr vlAddr elAddr boAddr beAddr teAddr L D *
        Assn.free hp (buildTreeMem k L.graph.n L.graph.m D.k)
  post := fun (L, D) args nT =>
    let maxNodes := 2 * D.k + L.graph.n + L.graph.m
    ⨆ eAddr : ℕ, ⨆ vlAddr : ℕ, ⨆ elAddr : ℕ, ⨆ teAddr : ℕ,
    ⨆ boAddr : ℕ, ⨆ beAddr : ℕ, ⨆ hp : ℕ,
    ⨆ vertNode : List ℕ, ⨆ edgeNode : List ℕ,
    ⨆ tLabel : List ℕ, ⨆ tLeft : List ℕ, ⨆ tRight : List ℕ,
      ⌜args = [k, lv, le, 3 ^ (k + 1), L.graph.n, L.graph.m, eAddr, vlAddr, elAddr, D.k, teAddr, boAddr, beAddr, hp] ∧
        0 < nT ∧ nT < maxNodes ∧
        vertNode.length = L.graph.n ∧ edgeNode.length = L.graph.m ∧
        tLabel.length = maxNodes ∧ tLeft.length = maxNodes ∧ tRight.length = maxNodes ∧
        ∃ (B : BagEncoding L D lv le k)
          (AT : IsArrayTreeOf (treeAlphabetSize k lv le) nT (tLabel.take nT)
            (fixSentinelList tLeft nT maxNodes nT) (fixSentinelList tRight nT maxNodes nT) B.tree),
          (∀ v : Fin L.graph.n, ∃ hv : vertNode.getD v.1 0 < nT,
            AT.pos ⟨vertNode.getD v.1 0, hv⟩ = B.vertPos v) ∧
          (∀ e : Fin L.graph.m, ∃ he : edgeNode.getD e.1 0 < nT,
            AT.pos ⟨edgeNode.getD e.1 0, he⟩ = B.edgePos e)⌝ *
        bagQueryInputAssn eAddr vlAddr elAddr boAddr beAddr teAddr L D *
        buildTreeStage1OutAssn k L D hp vertNode edgeNode tLabel tLeft tRight

/-- Build the explicit binary tree arrays `(tLabel, tLeft, tRight)`, topological order `tOrder`,
and node maps `(vertNode, edgeNode)` from the Word-RAM encoding of `(L, D)`.

Memory layout inside `hp .. hp + buildTreeMem k n m kBags` (where `maxNodes = 2 * kBags + n + m`):
* `vnAddr = hp` (len `n`): `vertNode`
* `enAddr = hp + n` (len `m`): `edgeNode`
* `tlAddr = hp + n + m` (len `maxNodes`): `tLabel` (first `nT` words)
* `lAddr  = tlAddr + maxNodes` (len `maxNodes`): `tLeft` (first `nT` words)
* `rAddr  = lAddr + maxNodes` (len `maxNodes`): `tRight` (first `nT` words)
* `hOrd   = rAddr + maxNodes` (len `11 * maxNodes + 4`): `tOrder` at `hOrd + 9 * nT + 1` (len `nT`)
* `hTmp   = hOrd + 11 * maxNodes + 4` (len `15 * kBags + 4 + 3 * n + 2 * (k + 1)`): temporary scratch

Returns `nT`. -/
wram_def buildTree (stage1P fixP ordP : ℕ)
    (k, lv, le, glueCode, n, m, eAddr, vlAddr, elAddr, kBags, teAddr, boAddr, beAddr, hp) {
  maxNodes := 2 * kBags + n + m
  lAddr := hp + n + m + maxNodes
  rAddr := hp + n + m + 2 * maxNodes
  hOrd := hp + n + m + 3 * maxNodes
  nT := stage1P(k, lv, le, glueCode, n, m, eAddr, vlAddr, elAddr, kBags, teAddr, boAddr, beAddr, hp)
  u := fixP(lAddr, nT, maxNodes, nT)
  u := fixP(rAddr, nT, maxNodes, nT)
  u := ordP(nT, lAddr, rAddr, hOrd)
  return nT
}

def buildTreeSpec (w lv le k : ℕ) : Spec (LabelledGraph × TreeDecomp) where
  pre := fun (L, D) args =>
    ⨆ eAddr : ℕ, ⨆ vlAddr : ℕ, ⨆ elAddr : ℕ, ⨆ teAddr : ℕ,
    ⨆ boAddr : ℕ, ⨆ beAddr : ℕ, ⨆ hp : ℕ,
      ⌜args = [k, lv, le, 3 ^ (k + 1), L.graph.n, L.graph.m, eAddr, vlAddr, elAddr, D.k, teAddr, boAddr, beAddr, hp] ∧
        L.IsValid lv le ∧ D.IsTreeDecomposition L.graph ∧ WidthAtMost D k ∧
        treeAlphabetSize k lv le < 2 ^ w⌝ *
        bagQueryInputAssn eAddr vlAddr elAddr boAddr beAddr teAddr L D *
        Assn.free hp (buildTreeMem k L.graph.n L.graph.m D.k)
  post := fun (L, D) args nT =>
    let maxNodes := 2 * D.k + L.graph.n + L.graph.m
    ⨆ eAddr : ℕ, ⨆ vlAddr : ℕ, ⨆ elAddr : ℕ, ⨆ teAddr : ℕ,
    ⨆ boAddr : ℕ, ⨆ beAddr : ℕ, ⨆ hp : ℕ,
    ⨆ vertNode : List ℕ, ⨆ edgeNode : List ℕ,
    ⨆ tLabel : List ℕ, ⨆ tLeft : List ℕ, ⨆ tRight : List ℕ, ⨆ tOrder : List ℕ,
      ⌜args = [k, lv, le, 3 ^ (k + 1), L.graph.n, L.graph.m, eAddr, vlAddr, elAddr, D.k, teAddr, boAddr, beAddr, hp] ∧
        0 < nT ∧ nT < maxNodes ∧
        vertNode.length = L.graph.n ∧ edgeNode.length = L.graph.m ∧
        IsTopOrder nT tLeft tRight tOrder ∧
        ∃ (B : BagEncoding L D lv le k)
          (AT : IsArrayTreeOf (treeAlphabetSize k lv le) nT tLabel tLeft tRight B.tree),
          (∀ v : Fin L.graph.n, ∃ hv : vertNode.getD v.1 0 < nT,
            AT.pos ⟨vertNode.getD v.1 0, hv⟩ = B.vertPos v) ∧
          (∀ e : Fin L.graph.m, ∃ he : edgeNode.getD e.1 0 < nT,
            AT.pos ⟨edgeNode.getD e.1 0, he⟩ = B.edgePos e)⌝ *
        bagQueryInputAssn eAddr vlAddr elAddr boAddr beAddr teAddr L D *
        buildTreeOutAssn k L D hp nT vertNode edgeNode tLabel tLeft tRight tOrder

private theorem pack_root_tmp (hTmp kBags : ℕ) (dL pL oL : List ℕ)
    (hd : dL.length = kBags) (hp_l : pL.length = kBags) (ho : oL.length = kBags) :
    Assn.block hTmp (7 * kBags) * Assn.list (hTmp + 7 * kBags) dL *
      Assn.block (hTmp + 8 * kBags) kBags * Assn.list (hTmp + 9 * kBags) pL *
      Assn.block (hTmp + 10 * kBags) (3 * kBags + 1) * Assn.list (hTmp + 13 * kBags + 1) oL *
      Assn.block (hTmp + 14 * kBags + 1) (kBags + 3) ≤
      Assn.block hTmp (15 * kBags + 4) * Assn.gc := by
  have h1 := Assn.list_le_block hd (a := hTmp + 7 * kBags)
  have h2 := Assn.list_le_block hp_l (a := hTmp + 9 * kBags)
  have h3 := Assn.list_le_block ho (a := hTmp + 13 * kBags + 1)
  calc Assn.block hTmp (7 * kBags) * Assn.list (hTmp + 7 * kBags) dL *
        Assn.block (hTmp + 8 * kBags) kBags * Assn.list (hTmp + 9 * kBags) pL *
        Assn.block (hTmp + 10 * kBags) (3 * kBags + 1) * Assn.list (hTmp + 13 * kBags + 1) oL *
        Assn.block (hTmp + 14 * kBags + 1) (kBags + 3)
      ≤ Assn.block hTmp (7 * kBags) * Assn.block (hTmp + 7 * kBags) kBags *
        Assn.block (hTmp + 8 * kBags) kBags * Assn.block (hTmp + 9 * kBags) kBags *
        Assn.block (hTmp + 10 * kBags) (3 * kBags + 1) * Assn.block (hTmp + 13 * kBags + 1) kBags *
        Assn.block (hTmp + 14 * kBags + 1) (kBags + 3) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl h1) le_rfl) h2)
          le_rfl) h3) le_rfl
    _ = Assn.block hTmp (8 * kBags) * Assn.block (hTmp + 8 * kBags) kBags *
        Assn.block (hTmp + 9 * kBags) kBags * Assn.block (hTmp + 10 * kBags) (3 * kBags + 1) *
        Assn.block (hTmp + 13 * kBags + 1) kBags * Assn.block (hTmp + 14 * kBags + 1) (kBags + 3) := by
        rw [← Assn.block_add, show 7 * kBags + kBags = 8 * kBags by wr_omega]
    _ = Assn.block hTmp (9 * kBags) * Assn.block (hTmp + 9 * kBags) kBags *
        Assn.block (hTmp + 10 * kBags) (3 * kBags + 1) * Assn.block (hTmp + 13 * kBags + 1) kBags *
        Assn.block (hTmp + 14 * kBags + 1) (kBags + 3) := by
        rw [← Assn.block_add, show 8 * kBags + kBags = 9 * kBags by wr_omega]
    _ = Assn.block hTmp (10 * kBags) * Assn.block (hTmp + 10 * kBags) (3 * kBags + 1) *
        Assn.block (hTmp + 13 * kBags + 1) kBags * Assn.block (hTmp + 14 * kBags + 1) (kBags + 3) := by
        rw [← Assn.block_add, show 9 * kBags + kBags = 10 * kBags by wr_omega]
    _ = Assn.block hTmp (13 * kBags + 1) * Assn.block (hTmp + 13 * kBags + 1) kBags *
        Assn.block (hTmp + 14 * kBags + 1) (kBags + 3) := by
        rw [← Assn.block_add, show 10 * kBags + (3 * kBags + 1) = 13 * kBags + 1 by wr_omega]
    _ = Assn.block hTmp (14 * kBags + 1) * Assn.block (hTmp + 14 * kBags + 1) (kBags + 3) := by
        rw [show hTmp + 13 * kBags + 1 = hTmp + (13 * kBags + 1) by wr_omega, ← Assn.block_add,
          show 13 * kBags + 1 + kBags = 14 * kBags + 1 by wr_omega]
    _ = Assn.block hTmp (15 * kBags + 4) := by
        rw [show hTmp + 14 * kBags + 1 = hTmp + (14 * kBags + 1) by wr_omega, ← Assn.block_add,
          show 14 * kBags + 1 + (kBags + 3) = 15 * kBags + 4 by wr_omega]
    _ ≤ Assn.block hTmp (15 * kBags + 4) * Assn.gc := Assn.le_mul_gc _

private theorem pack_tail_all (hOrd nT maxNodes kBags n k : ℕ) (hnT : nT < maxNodes) :
    Assn.block (hOrd + 10 * nT + 1) (nT + 3) *
      Assn.free (hOrd + 11 * nT + 4) (11 * maxNodes - 11 * nT) *
      Assn.block (hOrd + 11 * maxNodes + 4) (15 * kBags + 4) *
      Assn.block (hOrd + 11 * maxNodes + 4 + (15 * kBags + 4)) (3 * n + 2 * (k + 1)) ≤
      Assn.block (hOrd + 10 * nT + 1)
        (11 * maxNodes + 4 - (10 * nT + 1) + (15 * kBags + 4 + 3 * n + 2 * (k + 1))) * Assn.gc := by
  have hf : Assn.free (hOrd + 11 * nT + 4) (11 * maxNodes - 11 * nT) ≤
      Assn.block (hOrd + 11 * nT + 4) (11 * maxNodes - 11 * nT) := by
    simpa [Assn.free] using Assn.list_le_block (a := hOrd + 11 * nT + 4)
      (l := List.replicate (11 * maxNodes - 11 * nT) 0) (by simp)
  calc Assn.block (hOrd + 10 * nT + 1) (nT + 3) *
        Assn.free (hOrd + 11 * nT + 4) (11 * maxNodes - 11 * nT) *
        Assn.block (hOrd + 11 * maxNodes + 4) (15 * kBags + 4) *
        Assn.block (hOrd + 11 * maxNodes + 4 + (15 * kBags + 4)) (3 * n + 2 * (k + 1))
      ≤ Assn.block (hOrd + 10 * nT + 1) (nT + 3) *
        Assn.block (hOrd + 11 * nT + 4) (11 * maxNodes - 11 * nT) *
        Assn.block (hOrd + 11 * maxNodes + 4) (15 * kBags + 4) *
        Assn.block (hOrd + 11 * maxNodes + 4 + (15 * kBags + 4)) (3 * n + 2 * (k + 1)) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hf) le_rfl) le_rfl
    _ = Assn.block (hOrd + 10 * nT + 1) (11 * maxNodes + 4 - (10 * nT + 1)) *
        Assn.block (hOrd + 11 * maxNodes + 4) (15 * kBags + 4) *
        Assn.block (hOrd + 11 * maxNodes + 4 + (15 * kBags + 4)) (3 * n + 2 * (k + 1)) := by
        rw [show hOrd + 11 * nT + 4 = (hOrd + 10 * nT + 1) + (nT + 3) by wr_omega, ← Assn.block_add,
          show nT + 3 + (11 * maxNodes - 11 * nT) = 11 * maxNodes + 4 - (10 * nT + 1) by wr_omega]
    _ = Assn.block (hOrd + 10 * nT + 1) (11 * maxNodes + 4 - (10 * nT + 1) + (15 * kBags + 4)) *
        Assn.block (hOrd + 11 * maxNodes + 4 + (15 * kBags + 4)) (3 * n + 2 * (k + 1)) := by
        rw [show hOrd + 11 * maxNodes + 4 = (hOrd + 10 * nT + 1) + (11 * maxNodes + 4 - (10 * nT + 1)) by wr_omega,
          ← Assn.block_add]
    _ = Assn.block (hOrd + 10 * nT + 1)
          (11 * maxNodes + 4 - (10 * nT + 1) + (15 * kBags + 4 + 3 * n + 2 * (k + 1))) := by
        rw [show hOrd + 11 * maxNodes + 4 + (15 * kBags + 4) =
              (hOrd + 10 * nT + 1) + (11 * maxNodes + 4 - (10 * nT + 1) + (15 * kBags + 4)) by wr_omega,
          ← Assn.block_add,
          show 11 * maxNodes + 4 - (10 * nT + 1) + (15 * kBags + 4) + (3 * n + 2 * (k + 1)) =
            11 * maxNodes + 4 - (10 * nT + 1) + (15 * kBags + 4 + 3 * n + 2 * (k + 1)) by wr_omega]
    _ ≤ _ * Assn.gc := Assn.le_mul_gc _

private theorem pack_color_tmp (visAddr n k : ℕ) (vL bL cL : List ℕ)
    (hv : vL.length = n) (hb : bL.length = n) (hc : cL.length = n) :
    Assn.list visAddr vL * Assn.list (visAddr + n) bL * Assn.list (visAddr + 2 * n) cL *
      Assn.block (visAddr + 3 * n) (k + 1) * Assn.block (visAddr + 3 * n + (k + 1)) (k + 1) ≤
      Assn.block visAddr (3 * n + 2 * (k + 1)) * Assn.gc := by
  calc Assn.list visAddr vL * Assn.list (visAddr + n) bL * Assn.list (visAddr + 2 * n) cL *
        Assn.block (visAddr + 3 * n) (k + 1) * Assn.block (visAddr + 3 * n + (k + 1)) (k + 1)
      ≤ Assn.block visAddr n * Assn.block (visAddr + n) n * Assn.block (visAddr + 2 * n) n *
        Assn.block (visAddr + 3 * n) (k + 1) * Assn.block (visAddr + 3 * n + (k + 1)) (k + 1) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (Assn.list_le_block hv) (Assn.list_le_block hb))
          (Assn.list_le_block hc)) le_rfl) le_rfl
    _ = Assn.block visAddr (2 * n) * Assn.block (visAddr + 2 * n) n *
        Assn.block (visAddr + 3 * n) (k + 1) * Assn.block (visAddr + 3 * n + (k + 1)) (k + 1) := by
        rw [← Assn.block_add, show n + n = 2 * n by wr_omega]
    _ = Assn.block visAddr (3 * n) * Assn.block (visAddr + 3 * n) (k + 1) *
        Assn.block (visAddr + 3 * n + (k + 1)) (k + 1) := by
        rw [← Assn.block_add, show 2 * n + n = 3 * n by wr_omega]
    _ = Assn.block visAddr (3 * n + (k + 1)) * Assn.block (visAddr + 3 * n + (k + 1)) (k + 1) := by
        rw [← Assn.block_add]
    _ = Assn.block visAddr (3 * n + 2 * (k + 1)) := by
        rw [show visAddr + 3 * n + (k + 1) = visAddr + (3 * n + (k + 1)) by wr_omega,
          ← Assn.block_add, show 3 * n + (k + 1) + (k + 1) = 3 * n + 2 * (k + 1) by wr_omega]
    _ ≤ _ * Assn.gc := Assn.le_mul_gc _

private theorem split_buildTree_front (hp n m maxNodes : ℕ) :
    Assn.free hp (n + m + 14 * maxNodes + 4) ≤
      Assn.free hp n *
      Assn.free (hp + n) m *
      Assn.free (hp + n + m) maxNodes *
      Assn.list (hp + n + m + maxNodes) (List.replicate maxNodes 0) *
      Assn.list (hp + n + m + 2 * maxNodes) (List.replicate maxNodes 0) *
      Assn.free (hp + n + m + 3 * maxNodes) (11 * maxNodes + 4) * Assn.gc := by
  have h1 : n + m + 14 * maxNodes + 4 =
      n + (m + (maxNodes + (maxNodes + (maxNodes + (11 * maxNodes + 4))))) := by wr_omega
  rw [h1, Assn.free_add' hp n _, Assn.free_add' (hp + n) m _,
    Assn.free_add' (hp + n + m) maxNodes _,
    Assn.free_add' (hp + n + m + maxNodes) maxNodes _,
    Assn.free_add' (hp + n + m + maxNodes + maxNodes) maxNodes _]
  rw [show hp + n + m + maxNodes + maxNodes = hp + n + m + 2 * maxNodes by wr_omega,
    show hp + n + m + 2 * maxNodes + maxNodes = hp + n + m + 3 * maxNodes by wr_omega]
  simp only [← _root_.mul_assoc]
  exact Assn.le_mul_gc _

private theorem split_buildTree_color_tmp (base n k : ℕ) :
    Assn.free base (3 * n + 2 * (k + 1)) ≤
      Assn.free base n *
      Assn.free (base + n) n *
      Assn.free (base + 2 * n) n *
      Assn.free (base + 3 * n) (k + 1) *
      Assn.free (base + 3 * n + (k + 1)) (k + 1) * Assn.gc := by
  have h1 : 3 * n + 2 * (k + 1) = n + (n + (n + ((k + 1) + (k + 1)))) := by wr_omega
  rw [h1, Assn.free_add' base n _, Assn.free_add' (base + n) n _,
    Assn.free_add' (base + n + n) n _,
    Assn.free_add' (base + n + n + n) (k + 1) _]
  rw [show base + n + n = base + 2 * n by wr_omega,
    show base + 2 * n + n = base + 3 * n by wr_omega]
  simp only [← _root_.mul_assoc]
  exact Assn.le_mul_gc _

def buildTreeStage1ASpec (w lv le k : ℕ) : Spec (LabelledGraph × TreeDecomp) where
  pre := fun (L, D) args =>
    ⨆ vlAddr : ℕ, ⨆ teAddr : ℕ, ⨆ boAddr : ℕ, ⨆ beAddr : ℕ, ⨆ hp : ℕ,
      ⌜args = [k, lv, 3 ^ (k + 1) + 1, L.graph.n, L.graph.m, vlAddr, D.k, teAddr, boAddr, beAddr, hp] ∧
        L.IsValid lv le ∧ D.IsTreeDecomposition L.graph ∧ WidthAtMost D k ∧
        treeAlphabetSize k lv le < 2 ^ w⌝ *
        Assn.list vlAddr L.vLabel *
        Assn.list boAddr (bagOffsets D) *
        Assn.list beAddr D.bags.flatten *
        Assn.list teAddr (edgeCells D.treeEdges) *
        Assn.free hp (buildTreeMem k L.graph.n L.graph.m D.k)
  post := fun (L, D) args nxt =>
    let maxNodes := 2 * D.k + L.graph.n + L.graph.m
    ⨆ vlAddr : ℕ, ⨆ teAddr : ℕ, ⨆ boAddr : ℕ, ⨆ beAddr : ℕ, ⨆ hp : ℕ,
    ⨆ depthList : List ℕ, ⨆ parList : List ℕ, ⨆ ordList : List ℕ,
      let stC := colorAllBagsFold k lv D L.vLabel ordList (initColorState L.graph.n D.k maxNodes)
      ⌜args = [k, lv, 3 ^ (k + 1) + 1, L.graph.n, L.graph.m, vlAddr, D.k, teAddr, boAddr, beAddr, hp] ∧
        nxt = stC.nxt ∧
        IsRootTreeOutput L.graph D depthList parList ordList⌝ *
        Assn.list vlAddr L.vLabel *
        Assn.list boAddr (bagOffsets D) *
        Assn.list beAddr D.bags.flatten *
        Assn.list teAddr (edgeCells D.treeEdges) *
        buildTreeStage1AOutAssn k L D hp depthList parList ordList stC

structure BuildTreeStage1BInput where
  L : LabelledGraph
  D : TreeDecomp
  depthList : List ℕ
  parList : List ℕ
  ordList : List ℕ

def buildTreeStage1BSpec (w lv le k : ℕ) : Spec BuildTreeStage1BInput where
  pre := fun x args =>
    let maxNodes := 2 * x.D.k + x.L.graph.n + x.L.graph.m
    let stC := colorAllBagsFold k lv x.D x.L.vLabel x.ordList
      (initColorState x.L.graph.n x.D.k maxNodes)
    ⨆ eAddr : ℕ, ⨆ elAddr : ℕ, ⨆ hp : ℕ,
      ⌜args = [k + 1, le, 3 ^ (k + 1) + 1 + (k + 1) * lv, 3 ^ (k + 1),
          x.L.graph.n, x.L.graph.m, eAddr, elAddr, x.D.k, hp, stC.nxt] ∧
        x.L.IsValid lv le ∧ x.D.IsTreeDecomposition x.L.graph ∧ WidthAtMost x.D k ∧
        treeAlphabetSize k lv le < 2 ^ w ∧
        hp + buildTreeMem k x.L.graph.n x.L.graph.m x.D.k ≤ 2 ^ w ∧
        IsRootTreeOutput x.L.graph x.D x.depthList x.parList x.ordList⌝ *
        Assn.list eAddr (edgeCells x.L.graph.edges) *
        Assn.list elAddr x.L.eLabel *
        buildTreeStage1AOutAssn k x.L x.D hp x.depthList x.parList x.ordList stC
  post := fun x args nT =>
    let maxNodes := 2 * x.D.k + x.L.graph.n + x.L.graph.m
    ⨆ eAddr : ℕ, ⨆ elAddr : ℕ, ⨆ hp : ℕ,
    ⨆ vertNode : List ℕ, ⨆ edgeNode : List ℕ,
    ⨆ tLabel : List ℕ, ⨆ tLeft : List ℕ, ⨆ tRight : List ℕ,
      ⌜args = [k + 1, le, 3 ^ (k + 1) + 1 + (k + 1) * lv, 3 ^ (k + 1),
          x.L.graph.n, x.L.graph.m, eAddr, elAddr, x.D.k, hp,
          (colorAllBagsFold k lv x.D x.L.vLabel x.ordList
            (initColorState x.L.graph.n x.D.k maxNodes)).nxt] ∧
        0 < nT ∧ nT < maxNodes ∧
        vertNode.length = x.L.graph.n ∧ edgeNode.length = x.L.graph.m ∧
        tLabel.length = maxNodes ∧ tLeft.length = maxNodes ∧ tRight.length = maxNodes ∧
        ∃ (B : BagEncoding x.L x.D lv le k)
          (AT : IsArrayTreeOf (treeAlphabetSize k lv le) nT (tLabel.take nT)
            (fixSentinelList tLeft nT maxNodes nT) (fixSentinelList tRight nT maxNodes nT) B.tree),
          (∀ v : Fin x.L.graph.n, ∃ hv : vertNode.getD v.1 0 < nT,
            AT.pos ⟨vertNode.getD v.1 0, hv⟩ = B.vertPos v) ∧
          (∀ e : Fin x.L.graph.m, ∃ he : edgeNode.getD e.1 0 < nT,
            AT.pos ⟨edgeNode.getD e.1 0, he⟩ = B.edgePos e)⌝ *
        Assn.list eAddr (edgeCells x.L.graph.edges) *
        Assn.list elAddr x.L.eLabel *
        buildTreeStage1OutAssn k x.L x.D hp vertNode edgeNode tLabel tLeft tRight

set_option maxHeartbeats 800000 in
theorem buildTreeStage1A_meets {w lv le k : ℕ} {p : Program}
    {f rootP fillP colorP : ℕ}
    (hw : 4 < 2 ^ w)
    (hp_proc : p.procs[f]? = some (buildTreeStage1A rootP fillP colorP))
    (hroot : Meets w p rootP (rootTreeSpec.withCost fun x _ => 900 * x.2.k + 500))
    (hfill : Meets w p fillP (fillConstSpec.withCost fun x _ => 30 * x.1.length + 20))
    (hcolor : Meets w p colorP ((colorAllBagsSpec w lv le k).withCost fun x _ => colorAllBagsCost k x.D)) :
    Meets w p f ((buildTreeStage1ASpec w lv le k).withCost fun x _ => buildTreeStage1ACost k x.1 x.2) := by
  sep_enter ⟨L, D⟩ with hL hD hW htw
  have hkpos : 0 < D.k := pos_k_of_isTreeDecomposition hD
  have hmem_pos : 0 < buildTreeMem k L.graph.n L.graph.m D.k := by unfold buildTreeMem; wr_omega
  sep_words
  wr_set maxNodes := 2 * D.k + L.graph.n + L.graph.m
  have hhp_w : hp + (43 * D.k + 18 * L.graph.n + 15 * L.graph.m + 2 * k + 10) ≤ 2 ^ w := by
    unfold buildTreeMem at *; wr_omega
  have hmax_w : maxNodes < 2 ^ w := by wr_omega
  have hcost_z : ((900 * D.k + 500 : ℕ) : ℤ) + (30 * maxNodes + 20 : ℕ) + (30 * maxNodes + 20 : ℕ) +
      (colorAllBagsCost k D : ℕ) + 120 ≤ (buildTreeStage1ACost k L D : ℤ) := by
    have hcost_le :
        (900 * D.k + 500) + (30 * maxNodes + 20) + (30 * maxNodes + 20) + colorAllBagsCost k D + 120 ≤
          buildTreeStage1ACost k L D := by
      unfold buildTreeStage1ACost colorAllBagsCost bagQueryInputSize decompSize
      have h1 : (120 * (k + 1) + 300) * D.k ≤ (400 * k + 500) * D.k :=
        Nat.mul_le_mul_right D.k (by wr_omega)
      have h2 : (40 * (k + 1) + 300) * bagTotalSize D ≤ (400 * k + 500) * bagTotalSize D :=
        Nat.mul_le_mul_right (bagTotalSize D) (by wr_omega)
      have h3 : (400 * k + 1800) * (L.graph.n + L.graph.m + (D.k + bagTotalSize D) + 1) =
          (400 * k + 1800) * L.graph.n + (400 * k + 1800) * L.graph.m +
          (400 * k + 1800) * D.k + (400 * k + 1800) * bagTotalSize D + (400 * k + 1800) := by
        simp only [Nat.mul_add, Nat.mul_one]; wr_omega
      have h4 : (400 * k + 500) * D.k + 1300 * D.k = (400 * k + 1800) * D.k := by rw [← Nat.add_mul]
      have h5 : (400 * k + 500) * bagTotalSize D + 1300 * bagTotalSize D =
          (400 * k + 1800) * bagTotalSize D := by rw [← Nat.add_mul]
      have h6 : 1800 * L.graph.n ≤ (400 * k + 1800) * L.graph.n := Nat.mul_le_mul_right _ (by wr_omega)
      have h7 : 1800 * L.graph.m ≤ (400 * k + 1800) * L.graph.m := Nat.mul_le_mul_right _ (by wr_omega)
      wr_omega
    exact_mod_cast hcost_le
  have hrep_max_len : (List.replicate maxNodes 0).length = maxNodes := List.length_replicate
  sep_step -- maxNodes
  sep_step -- tlAddr
  sep_step -- lAddr
  sep_step -- rAddr
  sep_step -- hTmp
  let hOrdA := hp + L.graph.n + L.graph.m + 3 * maxNodes
  let hTmpA := hOrdA + 11 * maxNodes + 4
  sep_apply (show Assn.free hp (buildTreeMem k L.graph.n L.graph.m D.k) ≤
      Assn.free hp (L.graph.n + L.graph.m + 14 * maxNodes + 4) *
      Assn.free hTmpA (15 * D.k + 4) *
      Assn.free (hTmpA + 15 * D.k + 4) (3 * L.graph.n + 2 * (k + 1)) * Assn.gc by
    have hmem_eq : buildTreeMem k L.graph.n L.graph.m D.k =
        (L.graph.n + L.graph.m + 14 * maxNodes + 4) + ((15 * D.k + 4) + (3 * L.graph.n + 2 * (k + 1))) := by
      unfold buildTreeMem; wr_omega
    rw [hmem_eq, Assn.free_add' hp (L.graph.n + L.graph.m + 14 * maxNodes + 4) _,
      Assn.free_add' (hp + (L.graph.n + L.graph.m + 14 * maxNodes + 4)) (15 * D.k + 4) _]
    simp only [hOrdA, hTmpA,
      show hp + (L.graph.n + L.graph.m + 14 * maxNodes + 4) =
        hp + L.graph.n + L.graph.m + 3 * maxNodes + 11 * maxNodes + 4 by wr_omega,
      show hp + L.graph.n + L.graph.m + 3 * maxNodes + 11 * maxNodes + 4 + (15 * D.k + 4) =
        hp + L.graph.n + L.graph.m + 3 * maxNodes + 11 * maxNodes + 4 + 15 * D.k + 4 by wr_omega,
      ← _root_.mul_assoc]
    exact Assn.le_mul_gc _)
  sep_step from (L.graph, D) -- rootP
  obtain ⟨hB_root, hpar_eq, hord_eq⟩ := h_1
  sep_step -- ordAddr
  sep_step -- visAddr
  sep_step -- birAddr
  sep_step -- colAddr
  sep_step -- uAddr
  sep_step -- bsAddr
  sep_apply split_buildTree_front hp L.graph.n L.graph.m maxNodes
  sep_step from (List.replicate maxNodes 0, maxNodes) -- fillP lAddr
  sep_step from (List.replicate maxNodes 0, maxNodes) -- fillP rAddr
  sep_apply split_buildTree_color_tmp (hTmpA + 15 * D.k + 4) L.graph.n k
  let R : TreeRooting D := treeRootingOfBfs hD hB_root
  have hord_props : ordList.length = D.k ∧ ordList.Nodup ∧
      (∀ y ∈ ordList, y < D.k) ∧ (∀ t < D.k, t ∈ ordList) ∧
      (∀ (i j : ℕ) (hi : i < ordList.length) (hj : j < ordList.length)
        (h1 : ordList[i]'hi < D.k) (h2 : ordList[j]'hj < D.k),
        i ≤ j → R.depth ⟨ordList[i]'hi, h1⟩ ≤ R.depth ⟨ordList[j]'hj, h2⟩) := by
    have hdepth_lt : ∀ i < D.k, depthList.getD i 0 < D.k := fun i hi =>
      (bfsDist_eq_path_length hD hB_root ⟨i, hi⟩).1
    obtain ⟨hord_len, hord_nd, hord_lt, hord_mem, hord_mono_d⟩ := order_of_depthPairs_spec hdepth_lt
    rw [← hord_eq] at hord_len hord_nd hord_lt hord_mem hord_mono_d
    refine ⟨hord_len, hord_nd, hord_lt, hord_mem, fun i j hi hj h1 h2 hij => ?_⟩
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · simpa [R, treeRootingOfBfs] using hord_mono_d i j hi hj hlt
  obtain ⟨hord_len, hord_nd, hord_lt, hord_mem, hord_mono⟩ := hord_props
  sep_step from (⟨L, D, R, ordList, maxNodes⟩ : ColorAllBagsInput lv le k) -- colorP
  try subst nxt
  wr_set stC := colorAllBagsFold k lv D L.vLabel ordList (initColorState L.graph.n D.k maxNodes)
  sep_apply (show Assn.list hp stC.vertNode * Assn.free (hp + L.graph.n) L.graph.m *
      Assn.list (hp + L.graph.n + L.graph.m) stC.tLabel *
      Assn.list (hp + L.graph.n + L.graph.m + maxNodes) stC.tLeft *
      Assn.list (hp + L.graph.n + L.graph.m + 2 * maxNodes) (List.replicate maxNodes maxNodes) *
      Assn.free hOrdA (11 * maxNodes + 4) *
      Assn.block hTmpA (7 * D.k) * Assn.list (hTmpA + 7 * D.k) depthList *
      Assn.block (hTmpA + 8 * D.k) D.k * Assn.list (hTmpA + 9 * D.k) parList *
      Assn.block (hTmpA + 10 * D.k) (3 * D.k + 1) * Assn.list (hTmpA + 13 * D.k + 1) ordList *
      Assn.block (hTmpA + 14 * D.k + 1) (D.k + 3) *
      Assn.list (hTmpA + 15 * D.k + 4) stC.visited *
      Assn.list (hTmpA + 15 * D.k + 4 + L.graph.n) stC.birth *
      Assn.list (hTmpA + 15 * D.k + 4 + 2 * L.graph.n) stC.col *
      Assn.block (hTmpA + 15 * D.k + 4 + 3 * L.graph.n) (k + 1) *
      Assn.block (hTmpA + 15 * D.k + 4 + 3 * L.graph.n + (k + 1)) (k + 1) ≤
      buildTreeStage1AOutAssn k L D hp depthList parList ordList stC * Assn.gc from
    Assn.le_mul_gc _)
  sep_run

private def stage1AKeep (k : ℕ) (L : LabelledGraph) (D : TreeDecomp) (hp : ℕ)
    (ordList : List ℕ) (stC : ColorState) : Assn :=
  let maxNodes := 2 * D.k + L.graph.n + L.graph.m
  let hOrd := hp + L.graph.n + L.graph.m + 3 * maxNodes
  let hTmp := hOrd + 11 * maxNodes + 4
  Assn.list hp stC.vertNode *
  Assn.free hOrd (11 * maxNodes + 4) *
  Assn.block hTmp (7 * D.k) *
  Assn.block (hTmp + 8 * D.k) D.k *
  Assn.block (hTmp + 10 * D.k) (3 * D.k + 1) *
  Assn.list (hTmp + 13 * D.k + 1) ordList *
  Assn.block (hTmp + 14 * D.k + 1) (D.k + 3) *
  Assn.list (hTmp + 15 * D.k + 4) stC.visited *
  Assn.block (hTmp + 15 * D.k + 4 + 3 * L.graph.n) (k + 1) *
  Assn.block (hTmp + 15 * D.k + 4 + 3 * L.graph.n + (k + 1)) (k + 1)

set_option maxHeartbeats 1200000 in
theorem buildTreeStage1B_meets {w lv le k : ℕ} {p : Program}
    {f attachP combP : ℕ}
    (hw : 4 < 2 ^ w)
    (hp_proc : p.procs[f]? = some (buildTreeStage1B attachP combP))
    (hattach : Meets w p attachP ((attachEdgesSpec w (k + 1) le (3 ^ (k + 1) + 1 + (k + 1) * lv)).withCost fun x _ =>
      140 * x.edges.length + 30))
    (hcomb : Meets w p combP ((buildCombsSpec w (3 ^ (k + 1))).withCost fun x _ => 80 * x.kBags + 30)) :
    Meets w p f ((buildTreeStage1BSpec w lv le k).withCost fun x _ => buildTreeStage1BCost x.L x.D) := by
  sep_enter x with hL hD hW htw hhp_mem hRoot
  obtain ⟨hB_root, hpar_eq, hord_eq⟩ := hRoot
  wr_set L := x.L
  wr_set D := x.D
  wr_set maxNodes := 2 * D.k + L.graph.n + L.graph.m
  have hkpos : 0 < D.k := pos_k_of_isTreeDecomposition hD
  have hhp_w : hp + (43 * D.k + 18 * L.graph.n + 15 * L.graph.m + 2 * k + 10) ≤ 2 ^ w := by
    unfold buildTreeMem at hhp_mem; wr_omega
  have hmax_w : maxNodes < 2 ^ w := by wr_omega
  have hcost_z : ((140 * x.L.graph.edges.length + 30 : ℕ) : ℤ) + (80 * x.D.k + 30 : ℕ) + 120 ≤
      (buildTreeStage1BCost x.L x.D : ℤ) := by
    have hnat : (140 * x.L.graph.edges.length + 30) + (80 * x.D.k + 30) + 120 ≤
        buildTreeStage1BCost x.L x.D := by
      unfold buildTreeStage1BCost bagQueryInputSize decompSize
      change 140 * x.L.graph.m + 30 + (80 * x.D.k + 30) + 120 ≤ _; wr_omega
    exact_mod_cast hnat
  have hm_edges_eq : L.graph.edges.length = L.graph.m := rfl
  let hOrdA := hp + L.graph.n + L.graph.m + 3 * maxNodes
  let hTmpA := hOrdA + 11 * maxNodes + 4
  generalize hstC : colorAllBagsFold k lv x.D x.L.vLabel x.ordList
    (initColorState x.L.graph.n x.D.k (2 * x.D.k + x.L.graph.n + x.L.graph.m)) = stC
  sep_words
  sep_step -- maxNodes
  try subst maxNodes_1
  sep_step -- enAddr
  try subst enAddr
  sep_step -- tlAddr
  try subst tlAddr
  sep_step -- lAddr
  try subst lAddr
  sep_step -- rAddr
  try subst rAddr
  sep_step -- hTmp
  try subst hTmp
  sep_step -- depAddr
  try subst depAddr
  sep_step -- parAddr
  try subst parAddr
  sep_step -- birAddr
  try subst birAddr
  sep_step -- colAddr
  try subst colAddr
  sep_apply (show buildTreeStage1AOutAssn k L D hp x.depthList x.parList x.ordList stC ≤
      stage1AKeep k L D hp x.ordList stC *
      Assn.list (hp + L.graph.n) (List.replicate L.graph.m 0) *
      Assn.list (hp + L.graph.n + L.graph.m) stC.tLabel *
      Assn.list (hp + L.graph.n + L.graph.m + maxNodes) stC.tLeft *
      Assn.list (hp + L.graph.n + L.graph.m + 2 * maxNodes) (List.replicate maxNodes maxNodes) *
      Assn.list (hTmpA + 7 * D.k) x.depthList *
      Assn.list (hTmpA + 9 * D.k) x.parList *
      Assn.list (hTmpA + 15 * D.k + 4 + L.graph.n) stC.birth *
      Assn.list (hTmpA + 15 * D.k + 4 + 2 * L.graph.n) stC.col * Assn.gc by
    unfold buildTreeStage1AOutAssn stage1AKeep
    dsimp only [hOrdA, hTmpA, maxNodes, L, D]
    simp only [Assn.free]
    exact le_trans (le_of_eq (by ac_rfl)) (Assn.le_mul_gc _))
  have hstC_props : stC.vertNode.length = L.graph.n ∧ stC.visited.length = L.graph.n ∧
      stC.birth.length = L.graph.n ∧ stC.col.length = L.graph.n ∧
      stC.tLabel.length = maxNodes ∧ stC.tLeft.length = maxNodes ∧
      stC.nxt = D.k + L.graph.n ∧
      (∀ v < L.graph.n, stC.birth.getD v 0 < D.k) ∧
      (∀ v < L.graph.n, stC.col.getD v 0 < k + 1) ∧
      x.ordList.length = D.k ∧ x.depthList.length = D.k ∧ x.parList.length = D.k ∧
      (∀ t, 1 ≤ t → t < D.k → x.parList.getD t 0 < D.k ∧ D.k ≤ maxNodes) := by
    let R : TreeRooting D := treeRootingOfBfs hD hB_root
    have hdepth_lt : ∀ i < D.k, x.depthList.getD i 0 < D.k := fun i hi =>
      (bfsDist_eq_path_length hD hB_root ⟨i, hi⟩).1
    obtain ⟨hord_len, hord_nd, hord_lt, hord_mem, hord_mono_d⟩ := order_of_depthPairs_spec hdepth_lt
    rw [← hord_eq] at hord_len hord_nd hord_lt hord_mem hord_mono_d
    have hinvC : ColorInv L D lv le k maxNodes R x.ordList D.k stC := by
      rw [← hstC]
      have h := colorAllBagsFold_take_inv (R := R) hL hD hW (by wr_omega : D.k + L.graph.n ≤ maxNodes)
        hmax_w htw hord_len hord_nd hord_lt hord_mem
        (fun i j hi hj hij => by
          rcases Nat.eq_or_lt_of_le hij with rfl | hlt
          · exact le_rfl
          · simpa [R, treeRootingOfBfs] using hord_mono_d i j hi hj hlt) D.k le_rfl
      have htake : x.ordList.take D.k = x.ordList := by rw [← hord_len, List.take_length]
      rwa [htake] at h
    obtain ⟨hall_vis, hnxtC⟩ := colorInv_final_all_visited hD hord_len hord_mem hinvC
    refine ⟨hinvC.len_vertNode, hinvC.len_vis, hinvC.len_birth, hinvC.len_col,
      hinvC.len_tLabel, hinvC.len_tLeft, hnxtC,
      fun v hv => hinvC.birth_lt ⟨v, hv⟩ (hall_vis ⟨v, hv⟩),
      fun v hv => hinvC.col_lt ⟨v, hv⟩ (hall_vis ⟨v, hv⟩),
      hord_len, hB_root.1, by rw [hpar_eq]; exact (parentFold_spec hD hB_root).1, fun t ht1 ht2 => ?_⟩
    have hpar_R : x.parList.getD t 0 = (R.parent ⟨t, ht2⟩).1 := by
      simp only [R, treeRootingOfBfs, show t ≠ 0 by wr_omega, ↓reduceDIte, hpar_eq]
    rw [hpar_R]; exact ⟨(R.parent ⟨t, ht2⟩).2, by wr_omega⟩
  obtain ⟨hstC_vn, hstC_vis, hstC_bir, hstC_col, hstC_tl, hstC_l, hnxtC,
    hstC_blt, hstC_clt, hord_len, hdep_len, hpar_len, hpar_lt_comb⟩ := hstC_props
  -- Step 1: `attachEdges`
  let stE0 : EdgeAttachState :=
    { tLabel := stC.tLabel, tLeft := stC.tLeft, edgeNode := List.replicate L.graph.m 0, nxt := stC.nxt }
  let attIn : AttachEdgesInput :=
    { edges := L.graph.edges, eLabel := L.eLabel, birth := stC.birth,
      depth := x.depthList, col := stC.col, st := stE0 }
  have hcode_w : 3 ^ (k + 1) + 1 + (k + 1) * lv + (k + 1) * (k + 1) * le < 2 ^ w := by
    unfold treeAlphabetSize at htw; exact htw
  have hatt_eLen : attIn.eLabel.length = attIn.edges.length := hL.2.2.1
  have hatt_enLen : attIn.st.edgeNode.length = attIn.edges.length := List.length_replicate
  have hatt_colLen : attIn.col.length = attIn.birth.length := by change stC.col.length = stC.birth.length; wr_omega
  have hatt_tlLen : attIn.st.tLabel.length = attIn.st.tLeft.length := by change stC.tLabel.length = stC.tLeft.length; wr_omega
  have hatt_depLen : attIn.depth.length ≤ attIn.st.tLeft.length := by change x.depthList.length ≤ stC.tLeft.length; wr_omega
  have hatt_nxtLe : attIn.st.nxt + attIn.edges.length ≤ attIn.st.tLeft.length := by change stC.nxt + L.graph.m ≤ stC.tLeft.length; wr_omega
  have hatt_nxtW : attIn.st.nxt + attIn.edges.length < 2 ^ w := by change stC.nxt + L.graph.m < 2 ^ w; wr_omega
  have hatt_ends : ∀ e ∈ attIn.edges, e.1 < attIn.birth.length ∧ e.2 < attIn.birth.length := by
    intro e he; change e.1 < stC.birth.length ∧ e.2 < stC.birth.length; rw [hstC_bir]; exact hL.1 e he
  have hatt_bir : ∀ v < attIn.birth.length, attIn.birth.getD v 0 < attIn.depth.length := by
    intro v hv
    change v < stC.birth.length at hv; rw [hstC_bir] at hv
    change stC.birth.getD v 0 < x.depthList.length; rw [hdep_len]; exact hstC_blt v hv
  have hatt_col : ∀ v < attIn.col.length, attIn.col.getD v 0 < k + 1 := by
    intro v hv
    change v < stC.col.length at hv; rw [hstC_col] at hv
    change stC.col.getD v 0 < k + 1; exact hstC_clt v hv
  have hatt_el : ∀ el ∈ attIn.eLabel, el < le := hL.2.2.2.2
  sep_step from attIn -- attachP
  dsimp only [attIn] at *
  have hnxtE_eq : nxt = (attachEdgesFold (k + 1) le (3 ^ (k + 1) + 1 + (k + 1) * lv)
      L.graph.edges L.eLabel stC.birth x.depthList stC.col stE0 L.graph.edges.length).nxt := by assumption
  rw [hnxtE_eq]
  clear hnxtE_eq attIn hatt_eLen hatt_enLen hatt_colLen hatt_tlLen hatt_depLen hatt_nxtLe hatt_nxtW
    hatt_ends hatt_bir hatt_col hatt_el hcode_w
  generalize hstE : attachEdgesFold (k + 1) le (3 ^ (k + 1) + 1 + (k + 1) * lv)
    L.graph.edges L.eLabel stC.birth x.depthList stC.col stE0 L.graph.edges.length = stE
  have hstE_props : stE.tLabel.length = maxNodes ∧ stE.tLeft.length = maxNodes ∧
      stE.edgeNode.length = L.graph.m ∧ stE.nxt = D.k + L.graph.n + L.graph.m := by
    have hinvE : EdgeAttachInv L D lv le k maxNodes stC.birth x.depthList stC.col stE0 L.graph.m stE := by
      rw [← hstE]
      exact attachEdgesFold_inv hL (by simp [stE0, hnxtC, maxNodes]; wr_omega)
        (by simp [stE0, hnxtC]) hstC_tl hstC_l List.length_replicate hstC_blt L.graph.m le_rfl
    exact ⟨hinvE.len_tLabel, hinvE.len_tLeft, hinvE.len_edgeNode, by rw [hinvE.nxt_eq]; simp [stE0, hnxtC]⟩
  obtain ⟨hstE_tl, hstE_l, hstE_en, hnxtE⟩ := hstE_props
  -- Step 2: `buildCombs`
  let stF0 : CombState :=
    { tLabel := stE.tLabel, tLeft := stE.tLeft,
      tRight := List.replicate maxNodes maxNodes, nxt := stE.nxt }
  let combIn : BuildCombsInput := ⟨D.k, maxNodes, x.parList, stF0⟩
  have hglue_w : 3 ^ (k + 1) < 2 ^ w := by unfold treeAlphabetSize at htw; wr_omega
  have hcomb_tl : combIn.st.tLabel.length = maxNodes := hstE_tl
  have hcomb_l : combIn.st.tLeft.length = maxNodes := hstE_l
  have hcomb_r : combIn.st.tRight.length = maxNodes := List.length_replicate
  have hcomb_nxt : combIn.st.nxt + (D.k - 1) ≤ maxNodes := by change stE.nxt + (D.k - 1) ≤ maxNodes; wr_omega
  sep_step from combIn -- combP
  dsimp only [combIn] at *
  have hnT_eq : nT = (buildCombsFold (3 ^ (k + 1)) maxNodes x.parList stF0 (D.k - 1)).nxt := by assumption
  rw [hnT_eq]
  clear hnT_eq combIn hcomb_tl hcomb_l hcomb_r hcomb_nxt hglue_w
  generalize hstF : buildCombsFold (3 ^ (k + 1)) maxNodes x.parList stF0 (D.k - 1) = stF
  sep_apply (show stage1AKeep k L D hp x.ordList stC * Assn.list (hTmpA + 7 * D.k) x.depthList * Assn.list (hTmpA + 9 * D.k) x.parList *
      Assn.list (hTmpA + 15 * D.k + 4 + L.graph.n) stC.birth *
      Assn.list (hTmpA + 15 * D.k + 4 + 2 * L.graph.n) stC.col ≤
      Assn.list hp stC.vertNode * Assn.free hOrdA (11 * maxNodes + 4) *
      Assn.block hTmpA (15 * D.k + 4) *
      Assn.block (hTmpA + 15 * D.k + 4) (3 * L.graph.n + 2 * (k + 1)) * Assn.gc by
    have h1 := pack_root_tmp hTmpA D.k x.depthList x.parList x.ordList hdep_len hpar_len hord_len
    have h2 := pack_color_tmp (hTmpA + 15 * D.k + 4) L.graph.n k stC.visited stC.birth stC.col
      hstC_vis hstC_bir hstC_col
    unfold stage1AKeep
    dsimp only [hOrdA, hTmpA, maxNodes]
    have hrearr :
        (Assn.list hp stC.vertNode * Assn.free hOrdA (11 * maxNodes + 4) *
          Assn.block hTmpA (7 * D.k) * Assn.block (hTmpA + 8 * D.k) D.k *
          Assn.block (hTmpA + 10 * D.k) (3 * D.k + 1) * Assn.list (hTmpA + 13 * D.k + 1) x.ordList *
          Assn.block (hTmpA + 14 * D.k + 1) (D.k + 3) * Assn.list (hTmpA + 15 * D.k + 4) stC.visited *
          Assn.block (hTmpA + 15 * D.k + 4 + 3 * L.graph.n) (k + 1) *
          Assn.block (hTmpA + 15 * D.k + 4 + 3 * L.graph.n + (k + 1)) (k + 1)) *
        Assn.list (hTmpA + 7 * D.k) x.depthList * Assn.list (hTmpA + 9 * D.k) x.parList *
        Assn.list (hTmpA + 15 * D.k + 4 + L.graph.n) stC.birth *
        Assn.list (hTmpA + 15 * D.k + 4 + 2 * L.graph.n) stC.col =
        (Assn.list hp stC.vertNode * Assn.free hOrdA (11 * maxNodes + 4)) *
        (Assn.block hTmpA (7 * D.k) * Assn.list (hTmpA + 7 * D.k) x.depthList *
          Assn.block (hTmpA + 8 * D.k) D.k * Assn.list (hTmpA + 9 * D.k) x.parList *
          Assn.block (hTmpA + 10 * D.k) (3 * D.k + 1) * Assn.list (hTmpA + 13 * D.k + 1) x.ordList *
          Assn.block (hTmpA + 14 * D.k + 1) (D.k + 3)) *
        (Assn.list (hTmpA + 15 * D.k + 4) stC.visited *
          Assn.list (hTmpA + 15 * D.k + 4 + L.graph.n) stC.birth *
          Assn.list (hTmpA + 15 * D.k + 4 + 2 * L.graph.n) stC.col *
          Assn.block (hTmpA + 15 * D.k + 4 + 3 * L.graph.n) (k + 1) *
          Assn.block (hTmpA + 15 * D.k + 4 + 3 * L.graph.n + (k + 1)) (k + 1)) := by ac_rfl
    rw [hrearr]
    calc _ ≤ (Assn.list hp stC.vertNode * Assn.free hOrdA (11 * maxNodes + 4)) *
          (Assn.block hTmpA (15 * D.k + 4) * Assn.gc) *
          (Assn.block (hTmpA + 15 * D.k + 4) (3 * L.graph.n + 2 * (k + 1)) * Assn.gc) :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl h1) h2
      _ = Assn.list hp stC.vertNode * Assn.free hOrdA (11 * maxNodes + 4) *
          Assn.block hTmpA (15 * D.k + 4) *
          Assn.block (hTmpA + 15 * D.k + 4) (3 * L.graph.n + 2 * (k + 1)) * (Assn.gc * Assn.gc) := by ac_rfl
      _ = _ := by rw [Assn.gc_mul_gc])
  have hlen_stF_tl : stF.tLabel.length = maxNodes := by
    rw [← hstF]; exact (buildCombsFold_lengths ..).1.trans hstE_tl
  have hlen_stF_l : stF.tLeft.length = maxNodes := by
    rw [← hstF]; exact (buildCombsFold_lengths ..).2.1.trans hstE_l
  have hlen_stF_r : stF.tRight.length = maxNodes := by
    rw [← hstF]; exact (buildCombsFold_lengths ..).2.2.1.trans List.length_replicate
  have hpure := buildTreePure_spec (w := w) hL hD hW ⟨hB_root, hpar_eq, hord_eq⟩ hmax_w htw
  dsimp only at hpure
  have hstE' : attachEdgesFold (k + 1) le (3 ^ (k + 1) + 1 + (k + 1) * lv)
      L.graph.edges L.eLabel stC.birth x.depthList stC.col stE0 L.graph.m = stE := hstE
  rw [hstC, hstE', hstF] at hpure
  obtain ⟨hnT_pos, _, hnT_lt, B, AT, hvert_pos, hedge_pos⟩ := hpure
  sep_apply (show Assn.list hp stC.vertNode * Assn.list (hp + L.graph.n) stE.edgeNode *
      Assn.list (hp + L.graph.n + L.graph.m) stF.tLabel *
      Assn.list (hp + L.graph.n + L.graph.m + maxNodes) stF.tLeft *
      Assn.list (hp + L.graph.n + L.graph.m + 2 * maxNodes) stF.tRight *
      Assn.free hOrdA (11 * maxNodes + 4) *
      Assn.block hTmpA (15 * D.k + 4) *
      Assn.block (hTmpA + 15 * D.k + 4) (3 * L.graph.n + 2 * (k + 1)) ≤
      buildTreeStage1OutAssn k x.L x.D hp stC.vertNode stE.edgeNode stF.tLabel stF.tLeft stF.tRight * Assn.gc by
    unfold buildTreeStage1OutAssn
    simp only [L, D, maxNodes, hOrdA, hTmpA, show hp + x.L.graph.n + x.L.graph.m + 3 * (2 * x.D.k + x.L.graph.n + x.L.graph.m) +
      11 * (2 * x.D.k + x.L.graph.n + x.L.graph.m) + 4 + 15 * x.D.k + 4 =
      hp + x.L.graph.n + x.L.graph.m + 3 * (2 * x.D.k + x.L.graph.n + x.L.graph.m) +
      11 * (2 * x.D.k + x.L.graph.n + x.L.graph.m) + 4 + (15 * x.D.k + 4) by wr_omega]
    exact Assn.le_mul_gc _)
  dsimp only [L, D]
  sep_run
  exact ⟨B, AT, hvert_pos, hedge_pos⟩

theorem buildTreeStage1_meets {w lv le k : ℕ} {p : Program}
    {f stage1AP stage1BP : ℕ}
    (_hw : 4 < 2 ^ w)
    (hp_proc : p.procs[f]? = some (buildTreeStage1 stage1AP stage1BP))
    (h1A : Meets w p stage1AP ((buildTreeStage1ASpec w lv le k).withCost fun x _ => buildTreeStage1ACost k x.1 x.2))
    (h1B : Meets w p stage1BP ((buildTreeStage1BSpec w lv le k).withCost fun x _ => buildTreeStage1BCost x.L x.D)) :
    Meets w p f ((buildTreeStage1Spec w lv le k).withCost fun x _ => buildTreeStage1Cost k x.1 x.2) := by
  sep_enter ⟨L, D⟩ with hL hD hW htw
  have hkpos : 0 < D.k := pos_k_of_isTreeDecomposition hD
  have hmem_pos : 0 < buildTreeMem k L.graph.n L.graph.m D.k := by unfold buildTreeMem; wr_omega
  sep_apply (show bagQueryInputAssn eAddr vlAddr elAddr boAddr beAddr teAddr L D ≤
      Assn.list eAddr (edgeCells L.graph.edges) * Assn.list vlAddr L.vLabel *
      Assn.list elAddr L.eLabel * Assn.list boAddr (bagOffsets D) *
      Assn.list beAddr D.bags.flatten * Assn.list teAddr (edgeCells D.treeEdges) * Assn.gc from
    Assn.le_mul_gc _)
  sep_words
  have hhp_mem : hp + buildTreeMem k L.graph.n L.graph.m D.k ≤ 2 ^ w :=
    (by assumption : 0 < buildTreeMem k L.graph.n L.graph.m D.k → _) hmem_pos
  have hcost_z : (buildTreeStage1ACost k L D : ℤ) + (buildTreeStage1BCost L D : ℤ) + 80 ≤
      (buildTreeStage1Cost k L D : ℤ) := by
    have hnat : buildTreeStage1ACost k L D + buildTreeStage1BCost L D + 80 ≤ buildTreeStage1Cost k L D := by
      unfold buildTreeStage1Cost buildTreeStage1ACost buildTreeStage1BCost bagQueryInputSize decompSize
      have h1 : (400 * k + 1800) * (L.graph.n + L.graph.m + (D.k + bagTotalSize D) + 1) +
          500 * (L.graph.n + L.graph.m + (D.k + bagTotalSize D) + 1) =
          (400 * k + 2300) * (L.graph.n + L.graph.m + (D.k + bagTotalSize D) + 1) := by rw [← Nat.add_mul]
      have h2 : (400 * k + 2300) * (L.graph.n + L.graph.m + (D.k + bagTotalSize D) + 1) +
          200 * (L.graph.n + L.graph.m + (D.k + bagTotalSize D) + 1) =
          (400 * k + 2500) * (L.graph.n + L.graph.m + (D.k + bagTotalSize D) + 1) := by rw [← Nat.add_mul]
      wr_omega
    exact_mod_cast hnat
  have htw_expand : 3 ^ (k + 1) + 1 + (k + 1) * lv + (k + 1) * (k + 1) * le < 2 ^ w := htw
  have hk1_w : k + 1 < 2 ^ w := by
    have h1 : k + 1 ≤ 3 ^ (k + 1) := le_of_lt (Nat.lt_pow_self (by wr_omega))
    wr_omega
  sep_step -- baseVert := glueCode + 1
  sep_step -- kPlus1 := k + 1
  sep_step -- baseEdge := baseVert + kPlus1 * lv
  sep_step from (L, D) -- stage1AP
  try subst nxt
  sep_step from (⟨L, D, depthList, parList, ordList⟩ : BuildTreeStage1BInput) -- stage1BP
  sep_apply (show Assn.list eAddr (edgeCells L.graph.edges) * Assn.list vlAddr L.vLabel *
      Assn.list elAddr L.eLabel * Assn.list boAddr (bagOffsets D) *
      Assn.list beAddr D.bags.flatten * Assn.list teAddr (edgeCells D.treeEdges) ≤
      bagQueryInputAssn eAddr vlAddr elAddr boAddr beAddr teAddr L D * Assn.gc from
    Assn.le_mul_gc _)
  sep_run

set_option maxHeartbeats 800000 in
theorem buildTree_meets {w lv le k : ℕ} {p : Program}
    {f stage1P fixP ordP : ℕ}
    (hw : 4 < 2 ^ w)
    (hp_proc : p.procs[f]? = some (buildTree stage1P fixP ordP))
    (hstage1 : Meets w p stage1P ((buildTreeStage1Spec w lv le k).withCost fun x _ => buildTreeStage1Cost k x.1 x.2))
    (hfix : Meets w p fixP (fixSentinelSpec.withCost fun x _ => 40 * x.1.length + 20))
    (hord : Meets w p ordP (orderBinaryTreeSpec.withCost fun x _ => 800 * x.1 + 400)) :
    Meets w p f ((buildTreeSpec w lv le k).withCost fun x _ => buildTreeCost k x.1 x.2) := by
  sep_enter ⟨L, D⟩ with hL hD hW htw
  have hkpos : 0 < D.k := pos_k_of_isTreeDecomposition hD
  have hmem_pos : 0 < buildTreeMem k L.graph.n L.graph.m D.k := by unfold buildTreeMem; wr_omega
  sep_words
  wr_set maxNodes := 2 * D.k + L.graph.n + L.graph.m
  have hhp_w : hp + (43 * D.k + 18 * L.graph.n + 15 * L.graph.m + 2 * k + 10) ≤ 2 ^ w := by
    unfold buildTreeMem at *; wr_omega
  have hcost_stage1 : (buildTreeStage1Cost k L D : ℤ) + (900 * maxNodes + 600 : ℕ) ≤
      (buildTreeCost k L D : ℤ) := by
    have hnat : buildTreeStage1Cost k L D + (900 * maxNodes + 600) ≤ buildTreeCost k L D := by
      unfold buildTreeCost buildTreeStage1Cost bagQueryInputSize decompSize
      have h1 : (400 * k + 5000) * (L.graph.n + L.graph.m + (D.k + bagTotalSize D) + 1) =
          (400 * k + 2500) * (L.graph.n + L.graph.m + (D.k + bagTotalSize D) + 1) +
          2500 * (L.graph.n + L.graph.m + (D.k + bagTotalSize D) + 1) := by
        rw [← Nat.add_mul]
      wr_omega
    exact_mod_cast hnat
  sep_step -- maxNodes
  subst maxNodes_1
  sep_step -- lAddr
  subst lAddr
  sep_step -- rAddr
  subst rAddr
  sep_step -- hOrd
  subst hOrd
  sep_step from (L, D) -- stage1P
  have hnT_pos : 0 < nT := by assumption
  have hnT_lt : nT < maxNodes := by assumption
  have hvn_len : vertNode.length = L.graph.n := by assumption
  have hen_len : edgeNode.length = L.graph.m := by assumption
  have htl_len : tLabel.length = maxNodes := by assumption
  have hl_len : tLeft.length = maxNodes := by assumption
  have hr_len : tRight.length = maxNodes := by assumption
  have hstage1_ex :
      ∃ (B : BagEncoding L D lv le k)
        (AT : IsArrayTreeOf (treeAlphabetSize k lv le) nT (tLabel.take nT)
          (fixSentinelList tLeft nT maxNodes nT) (fixSentinelList tRight nT maxNodes nT) B.tree),
        (∀ v : Fin L.graph.n, ∃ h : vertNode.getD v.1 0 < nT,
          AT.pos ⟨vertNode.getD v.1 0, h⟩ = B.vertPos v) ∧
        (∀ e : Fin L.graph.m, ∃ h : edgeNode.getD e.1 0 < nT,
          AT.pos ⟨edgeNode.getD e.1 0, h⟩ = B.edgePos e) := by assumption
  let hOrdA := hp + L.graph.n + L.graph.m + 3 * maxNodes
  let hTmpA := hOrdA + 11 * maxNodes + 4
  sep_apply (show buildTreeStage1OutAssn k L D hp vertNode edgeNode tLabel tLeft tRight ≤
      Assn.list hp vertNode * Assn.list (hp + L.graph.n) edgeNode *
      Assn.list (hp + L.graph.n + L.graph.m) tLabel *
      Assn.list (hp + L.graph.n + L.graph.m + maxNodes) tLeft *
      Assn.list (hp + L.graph.n + L.graph.m + 2 * maxNodes) tRight *
      Assn.free hOrdA (11 * maxNodes + 4) *
      Assn.block hTmpA (15 * D.k + 4) *
      Assn.block (hTmpA + (15 * D.k + 4)) (3 * L.graph.n + 2 * (k + 1)) * Assn.gc from
    Assn.le_mul_gc _)
  sep_apply (show Assn.list (hp + L.graph.n + L.graph.m) tLabel ≤
      Assn.list (hp + L.graph.n + L.graph.m) (tLabel.take nT) *
      Assn.block (hp + L.graph.n + L.graph.m + nT) (maxNodes - nT) * Assn.gc by
    conv_lhs => rw [← List.take_append_drop nT tLabel]
    rw [Assn.list_append, List.length_take, Nat.min_eq_left (by wr_omega)]
    exact le_trans (Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block (by simp [htl_len]))) (Assn.le_mul_gc _))
  sep_apply (show Assn.list (hp + L.graph.n + L.graph.m + maxNodes) tLeft ≤
      Assn.list (hp + L.graph.n + L.graph.m + maxNodes) (tLeft.take nT) *
      Assn.block (hp + L.graph.n + L.graph.m + maxNodes + nT) (maxNodes - nT) * Assn.gc by
    conv_lhs => rw [← List.take_append_drop nT tLeft]
    rw [Assn.list_append, List.length_take, Nat.min_eq_left (by wr_omega)]
    exact le_trans (Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block (by simp [hl_len]))) (Assn.le_mul_gc _))
  sep_apply (show Assn.list (hp + L.graph.n + L.graph.m + 2 * maxNodes) tRight ≤
      Assn.list (hp + L.graph.n + L.graph.m + 2 * maxNodes) (tRight.take nT) *
      Assn.block (hp + L.graph.n + L.graph.m + 2 * maxNodes + nT) (maxNodes - nT) * Assn.gc by
    conv_lhs => rw [← List.take_append_drop nT tRight]
    rw [Assn.list_append, List.length_take, Nat.min_eq_left (by wr_omega)]
    exact le_trans (Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block (by simp [hr_len]))) (Assn.le_mul_gc _))
  have htake_l_len : (tLeft.take nT).length = nT := by rw [List.length_take, hl_len]; wr_omega
  have htake_r_len : (tRight.take nT).length = nT := by rw [List.length_take, hr_len]; wr_omega
  sep_step from (tLeft.take nT, maxNodes, nT) -- fixP #1
  sep_step from (tRight.take nT, maxNodes, nT) -- fixP #2
  sep_apply (show Assn.free hOrdA (11 * maxNodes + 4) ≤
      Assn.free hOrdA (11 * nT + 4) *
      Assn.free (hOrdA + 11 * nT + 4) (11 * maxNodes - 11 * nT) * Assn.gc by
    rw [show 11 * maxNodes + 4 = (11 * nT + 4) + (11 * maxNodes - 11 * nT) by wr_omega, Assn.free_add']
    exact Assn.le_mul_gc _)
  have hfix_l_len : (fixSentinelList tLeft nT maxNodes nT).length = nT := by
    simp [fixSentinelList]; wr_omega
  have hfix_r_len : (fixSentinelList tRight nT maxNodes nT).length = nT := by
    simp [fixSentinelList]; wr_omega
  have hord_pre : (emitTreeEdgesList nT (fixSentinelList tLeft nT maxNodes nT)
      (fixSentinelList tRight nT maxNodes nT) nT).length = nT - 1 ∧
      (∀ e ∈ emitTreeEdgesList nT (fixSentinelList tLeft nT maxNodes nT)
        (fixSentinelList tRight nT maxNodes nT) nT, e.1 < nT ∧ e.2 < nT) ∧
      (∀ tDepth, BfsDist nT (adjOf (emitTreeEdgesList nT
        (fixSentinelList tLeft nT maxNodes nT) (fixSentinelList tRight nT maxNodes nT) nT)) 0 tDepth →
        ∀ u < nT, tDepth.getD u 0 < nT) := by
    obtain ⟨B, AT, _, _⟩ := hstage1_ex
    obtain ⟨hE_len_t, hE_lt_t, hbfs_t⟩ := emitTreeEdges_and_bfs_spec AT
    exact ⟨hE_len_t, hE_lt_t, fun tDepth hBt u hu => by have := (hbfs_t tDepth hBt).1 ⟨u, hu⟩; dsimp only at this; wr_omega⟩
  obtain ⟨hE_len_t, hE_lt_t, hbfs_lt_t⟩ := hord_pre
  clear h h_1 h_2 h_3 h_4 h_5 h_6 h_7
  sep_step from (nT, fixSentinelList tLeft nT maxNodes nT, fixSentinelList tRight nT maxNodes nT) -- ordP
  sep_apply pack_tail_all hOrdA nT maxNodes D.k L.graph.n k hnT_lt
  have htail_len : 11 * maxNodes + 4 - (10 * nT + 1) + (15 * D.k + 4 + 3 * L.graph.n + 2 * (k + 1)) =
      buildTreeMem k L.graph.n L.graph.m D.k - (L.graph.n + L.graph.m + 3 * maxNodes + 10 * nT + 1) := by
    have hmn : maxNodes = 2 * D.k + L.graph.n + L.graph.m := rfl
    clear hL hD hW htw hstage1_ex hE_len_t hE_lt_t hbfs_lt_t hcost_stage1
    unfold buildTreeMem; wr_omega
  rw [htail_len]
  sep_apply (show Assn.list hp vertNode * Assn.list (hp + L.graph.n) edgeNode *
      Assn.list (hp + L.graph.n + L.graph.m) (tLabel.take nT) *
      Assn.block (hp + L.graph.n + L.graph.m + nT) (maxNodes - nT) *
      Assn.list (hp + L.graph.n + L.graph.m + maxNodes) (fixSentinelList tLeft nT maxNodes nT) *
      Assn.block (hp + L.graph.n + L.graph.m + maxNodes + nT) (maxNodes - nT) *
      Assn.list (hp + L.graph.n + L.graph.m + 2 * maxNodes) (fixSentinelList tRight nT maxNodes nT) *
      Assn.block (hp + L.graph.n + L.graph.m + 2 * maxNodes + nT) (maxNodes - nT) *
      Assn.block hOrdA (9 * nT + 1) *
      Assn.list (hOrdA + 9 * nT + 1) tOrder *
      Assn.block (hOrdA + 10 * nT + 1)
        (buildTreeMem k L.graph.n L.graph.m D.k - (L.graph.n + L.graph.m + 3 * maxNodes + 10 * nT + 1)) ≤
      buildTreeOutAssn k L D hp nT vertNode edgeNode (tLabel.take nT)
        (fixSentinelList tLeft nT maxNodes nT) (fixSentinelList tRight nT maxNodes nT) tOrder * Assn.gc from
    Assn.le_mul_gc _)
  have hB_t : BfsDist nT (adjOf (emitTreeEdgesList nT
      (fixSentinelList tLeft nT maxNodes nT) (fixSentinelList tRight nT maxNodes nT) nT)) 0 tDepth := by
    assumption
  have htOrd_eq : tOrder = targets nT (adjOf (depthPairs nT tDepth)) := by assumption
  obtain ⟨B, AT, hvert_pos, hedge_pos⟩ := hstage1_ex
  have htop_ord : IsTopOrder nT (fixSentinelList tLeft nT maxNodes nT)
      (fixSentinelList tRight nT maxNodes nT) tOrder := by
    rw [htOrd_eq]; exact ((emitTreeEdges_and_bfs_spec AT).2.2 tDepth hB_t).2
  sep_run
  exact ⟨B, AT, hvert_pos, hedge_pos⟩

end MinorDecomp.Mso
